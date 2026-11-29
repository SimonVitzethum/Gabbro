module

public import Core.Beobachtung.Fluss.Beschriftung.Sprung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Beobachtung

private theorem maskierteStelle (label : Nat → Etikett) (start slot : Nat)
    (xs : List (Option Dynamisch)) (publicSlot : oeffentlich (label (start + slot)) = true) :
    (maskiereLokal label start xs)[slot]? = xs[slot]? := by
  induction xs generalizing start slot with
  | nil => rfl
  | cons value tail ih =>
    cases slot with
    | zero =>
      have here : oeffentlich (label start) = true := by simpa only [Nat.add_zero] using publicSlot
      simp only [maskiereLokal, List.getElem?_cons_zero, if_pos here]
    | succ slot =>
      simp only [maskiereLokal, List.getElem?_cons_succ]
      apply ih
      have same : start + 1 + slot = start + (slot + 1) := by omega
      rw [same]
      exact publicSlot

theorem emitSicht (β : Beschriftung) (pc channel source : Nat)
    (publicSlot : oeffentlich (β.lokal pc source) = true)
    (temp : ∀ s, oeffentlich (β.temp (pc + 1) s) = true → oeffentlich (β.temp pc s) = true)
    (localsAtNext : ∀ i, oeffentlich (β.lokal (pc + 1) i) = true → oeffentlich (β.lokal pc i) = true) :
    (Befehl.emit channel source).SichtErhaltendBei β pc := by
  intro left right live atPc equal
  subst pc
  obtain ⟨rightPc, _, locals⟩ := sicht_oeffentliche_teile equal
  have pub : oeffentlich (β.lokal left.pc (0 + source)) = true := by
    simpa only [Nat.zero_add] using publicSlot
  have operand : left.lokale[source]? = right.lokale[source]? :=
    (maskierteStelle _ 0 source _ pub).symm.trans
      ((congrArg (fun xs : List (Option Dynamisch) => xs[source]?) locals).trans
        (maskierteStelle _ 0 source _ pub))
  cases observed : right.lokale[source]?.join.bind alsGanzzahl with
  | none =>
    simp only [Befehl.auswerten, operand, observed]
    change (left.sicht β).halt .ungueltigerWert = (right.sicht β).halt .ungueltigerWert
    rw [equal]
  | some value =>
    simp only [Befehl.auswerten, operand, observed, rightPc]
    have next := sicht_pcWechsel temp localsAtNext equal
    let entry := Ausgabe.wert channel value.zahl.wert
    change { ({ left with pc := left.pc + 1 } : Rahmen).sicht β with
        ausgaben := left.ausgaben ++ [entry] } =
      { ({ right with pc := left.pc + 1 } : Rahmen).sicht β with
        ausgaben := right.ausgaben ++ [entry] }
    have journal := congrArg Rahmen.ausgaben equal
    change left.ausgaben = right.ausgaben at journal
    rw [next, journal]

end Gabbro.Core.Ast.Semantik
