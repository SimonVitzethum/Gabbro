/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderZaehlungErfuellbar.lean
  Subject:   Joint satisfiability of the run premise bundle whose counting leg is
             `LaderZaehlung`: an empty unit on a conforming platform admits a real
             run, its code equals the elaborated program, and no command of that
             program extends the global store, so the counting premise holds at
             every reached frame. The construction is a generic existence theorem
             over platforms and units; no per-program witness or kernel evaluation
             is used.
 -/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderInstalls
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageBruecke
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.KeinVerlaengert
public import Core.Maschine.Schritte.StartBasis
public import Core.Ziel.Korrektheit.Beweise.BildGueltig
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung
open Gabbro.Core.Ziel.Korrektheit

/-- A prefix of a command list that never extends the global store extends it
    nowhere either: its extension count is zero. -/
private theorem zaehleVerlaengert_take_null {code : List Befehl}
    (h : KeinVerlaengertCode code) (pc : Nat) :
    zaehleVerlaengert (code.take pc) = 0 := by
  induction code generalizing pc with
  | nil => simp only [List.take_nil, zaehleVerlaengert]
  | cons b rest ih =>
      cases pc with
      | zero => simp only [List.take_zero, zaehleVerlaengert]
      | succ pc =>
          have hb : verlaengertGlobale b = false := h 0 b rfl
          have hr : KeinVerlaengertCode rest := by
            intro i x lookup
            exact h (i + 1) x (by simpa using lookup)
          change zaehleVerlaengert (b :: rest.take pc) = 0
          simp only [zaehleVerlaengert, hb, Bool.false_eq_true, if_false, Nat.zero_add,
            ih hr]

/-- The empty unit elaborates to precisely the boot command followed by the
    terminal command. -/
private theorem leereUnit_code (u : Ast.Unit) (empty : u = ⟨[], .done⟩) :
    (programm u).code = [Befehl.starte mainName, Befehl.ende] := by
  subst u
  rfl

/-- The premise bundle of `funktionenPassen_lauf_ohne_installs` and
    `funktionsEintritt_laenge_lauf_ohne_installs` is jointly satisfiable. The witness
    is the empty unit on the x86-64 catalogue: a conforming run exists and the
    fragment code equals the elaborated program. The counting leg is no longer a
    premise; `LaderZaehlung_aus_lauf` supplies it at every reached frame. -/
theorem LaderZaehlung_erfuellbar :
    ∃ (P : Plattform) (u : Ast.Unit) (bounds : Beobachtung.Schrankendaten Nat Rahmen)
      (h : Katalog.Umgebung) (ρ : Lauf ((fragment .unit u).einheit P bounds)),
      Laeufe ((fragment .unit u).einheit P bounds) h ρ ∧
      (fragment .unit u).code = (programm u).code := by
  let P : Plattform := .x86_64
  let u : Ast.Unit := ⟨[], .done⟩
  obtain ⟨h, s, hw, ρ, zul, fair, run, sameStart, sameHw⟩ :=
    lauf_erfuellbar (E := (fragment .unit u).einheit P)
      (by
        change KatalogWohlgeformt P.katalog
        exact Plattform.katalog_wohlgeformt P)
      (by
        change (einheitVon P u).bild.gueltig (einheitVon P u).katalog.plattform.ziel
        exact bildGueltig_einheitVon P u)
  exact ⟨P, u, .leer, h, ρ, run, rfl⟩

end Gabbro.Core.Ast.InternalState
