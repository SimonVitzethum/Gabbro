/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/BoundsUnit.lean
  Subject:   a concrete source unit whose elaborated code reaches a local read,
             the static facts that discharge its numeric check, and the
             all-cuts frame invariant needed for the fact-description obligation.
-/
module

public import Core.Ast.Aggregate.InternalState.StaticCheck
public import Core.Ziel.Korrektheit.NichtAkzeptierteEinheit
public import Core.Ziel.Korrektheit.Waechter.WaechterRahmen
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf
import Init.Omega
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Ziel.Korrektheit

/-- The witness local name. -/
def boundsName : Identifier :=
  keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

theorem boundsName_ordinary : ordinaryLocal boundsName :=
  (directName_of_singleton (name := boundsName) rfl).1

/-- A unit with two constants: the second reads the first through a local slot.
    Its only numeric instruction is a `.lesen`, whose operand depends on the
    frame's local count and is therefore present at every head. -/
def boundsUnit : Ast.Unit :=
  let written : WrittenType := .integer false 8 (some (0, 0))
  let valid : written.valid [] := by
    change 1 ≤ 8 ∧ 8 ≤ 64 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 255
    omega
  let scope : Scope := [⟨boundsName, .int 0 0, false, true, false⟩]
  let ref : Local scope (.int 0 0) := .here
  let value : Expr scope (.int 0 0) := .variable ref ⟨trivial, trivial⟩ boundsName_ordinary
  ⟨scope ++ [⟨boundsName, .int 0 0, false, true, false⟩],
    .step (.constant boundsName boundsName_ordinary written valid
      (.lit 0) (by trivial) ⟨le_rfl, le_rfl⟩)
    (.step (.constant boundsName boundsName_ordinary written valid
      value (by trivial) ⟨le_rfl, le_rfl⟩) .done)⟩

/-- The code the witness unit elaborates to. -/
abbrev boundsCode : List Befehl := (fragment Ast.Category.unit boundsUnit).code

theorem boundsUnit_code :
    boundsCode =
      [.literal 0 0, .bindeWert 0 (.int 0 0) true, .lesen 0 0,
        .bindeWert 0 (.int 0 0) true, .starte mainName, .ende] := by
  rfl

/-- The number of local bindings pushed before a position of the witness code. -/
def boundsBinds : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | _ => 2

/-- The number of locals in the fragment's boot scope. -/
def boundsBootCount : Nat := (fragment Ast.Category.unit boundsUnit).eingang.length

/-- The static facts: one index fact at the single numeric instruction. -/
def boundsFacts (pc : Nat) : Option (List NumericFact) :=
  if pc = 2 then
    some [.index (Interval.point 0) (Interval.point (boundsBootCount + 1))]
  else none

/-- The static check accepts the witness fragment. -/
theorem boundsCheck : checkNumericFragment (fragment Ast.Category.unit boundsUnit) boundsFacts = true := by
  unfold checkNumericFragment
  change checkNumericCode boundsCode boundsFacts requiresNumericFacts = true
  rw [boundsUnit_code]
  rfl

/-- The witness unit declares no context entries. -/
theorem boundsEintritte (c : Kontext) : (fragment Ast.Category.unit boundsUnit).eintritte c = none := by
  rfl

/-- The boot frame of every context carries the whole declared scope. -/
theorem boundsBootLokale (kern : Option Nat) (platform : Plattform) (regions : List Strecke) (c : Kontext) :
    ((startdaten (fragment Ast.Category.unit boundsUnit).eingang
      (fragment Ast.Category.unit boundsUnit).eintritte kern platform regions).lokal c).lokale.length =
      boundsBootCount := by
  change (List.map (fun binding => anfangswert binding.type)
    (fragment Ast.Category.unit boundsUnit).eingang).length = boundsBootCount
  rw [List.length_map]
  rfl

/-- The boot frame of every context starts at position zero. -/
theorem boundsBootPc (kern : Option Nat) (platform : Plattform) (regions : List Strecke) (c : Kontext) :
    ((startdaten (fragment Ast.Category.unit boundsUnit).eingang
      (fragment Ast.Category.unit boundsUnit).eintritte kern platform regions).lokal c).pc = 0 := by
  change (if c = eintritt then 0 else ((fragment Ast.Category.unit boundsUnit).eintritte c).getD 0) = 0
  by_cases h : c = eintritt
  · rw [if_pos h]
  · rw [if_neg h, boundsEintritte, Option.getD_none]

/-- No instruction of the witness code defines a function, so every frame stays free of entries. -/
theorem boundsFunktionen (platform : Plattform)
    (ρ : I.Lauf ((fragment Ast.Category.unit boundsUnit).einheit platform))
    (hρ : I.Laeufe ((fragment Ast.Category.unit boundsUnit).einheit platform) ρ) :
    ∀ t c, ((ρ.zeit.zustand t).lokal c).funktionen = [] := by
  intro t
  induction t with
  | zero =>
      intro c
      rw [hρ.2.2.2.1]
      rfl
  | succ t ih =>
      intro c
      cases ρ.zeit.takt t with
      | wartet label eq =>
          have heq := (ρ.zeit.wartet label).1
          rw [heq]
          exact ih c
      | schritt label step =>
          cases step with
          | kontext hkb hber hreg haus =>
              rename_i u plan spur c0 w
              obtain ⟨b, head, ideal⟩ := hreg
              have hmem : b ∈ boundsCode := by
                simpa only [boundsCode] using kopf_mem head
              have hbPriv : b.Privat := by
                rw [boundsUnit_code] at hmem
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
                all_goals
                  unfold Befehl.Privat Befehl.klasse
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
              obtain ⟨planEq, uEq⟩ :=
                (b.ideal_privat hbPriv c0 (ρ.zeit.zustand t) () [plan] u).1 ideal
              have hplanEq : plan = b.plan ((ρ.zeit.zustand t).lokal c0) 0 := by
                injection planEq with h
              obtain ⟨_, _, _, v, foi, _, heq⟩ := haus
              rw [hplanEq] at foi
              have hstill : (b.plan ((ρ.zeit.zustand t).lokal c0) 0).aktion.Still :=
                (b.privat_still_leer hbPriv ((ρ.zeit.zustand t).lokal c0)).1
              obtain ⟨_, _, lokalEq, _⟩ := foi.still_erhaelt hstill
              rw [heq, lokalEq]
              by_cases hc : c = c0
              · subst c
                rw [uEq]
                rw [boundsUnit_code] at hmem
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
                all_goals
                  simp only [Befehl.nach, Befehl.auswerten, Rahmen.schreibe, Rahmen.halt,
                    Rahmen.ruf, Function.update_self, ih c0, Funktion.finde, List.map_nil,
                    List.flatMap_nil, List.nodup_nil, not_true_eq_false, if_false, List.find?,
                    Id.run]
                  all_goals rfl
              · rw [uEq]
                simp only [Befehl.nach, Function.update_of_ne hc]
                exact ih c
          | antwort _ h =>
              obtain ⟨_, _, _, heqst⟩ := h
              rw [heqst]
              exact ih c
          | interrupt _ h =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, heqst⟩ := h
              rw [heqst]
              exact ih c
          | iommu dma => rw [dma.frame]; exact ih c
          | absturz h =>
              obtain ⟨_, hst⟩ := AbsturzSchritt.genau h
              rw [hst]
              rfl

/-- Every frame at every ideal cut has the local count determined by its position.
    All instructions of the witness are private; external and interrupt steps leave
    the local map unchanged and a crash resets it to the boot frame. -/
theorem boundsLokale (platform : Plattform)
    (ρ : I.Lauf ((fragment Ast.Category.unit boundsUnit).einheit platform))
    (hρ : I.Laeufe ((fragment Ast.Category.unit boundsUnit).einheit platform) ρ) :
    ∀ t c, ((ρ.zeit.zustand t).lokal c).lokale.length =
      boundsBootCount + boundsBinds ((ρ.zeit.zustand t).lokal c).pc := by
  intro t
  induction t with
  | zero =>
      intro c
      rw [hρ.2.2.2.1]
      change ((startdaten (fragment Ast.Category.unit boundsUnit).eingang
        (fragment Ast.Category.unit boundsUnit).eintritte (ρ.start.assignment 0) platform
        ρ.start.regions).lokal c).lokale.length =
        boundsBootCount +
          boundsBinds ((startdaten (fragment Ast.Category.unit boundsUnit).eingang
            (fragment Ast.Category.unit boundsUnit).eintritte (ρ.start.assignment 0) platform
            ρ.start.regions).lokal c).pc
      rw [boundsBootLokale, boundsBootPc, boundsBinds, Nat.add_zero]
  | succ t ih =>
      intro c
      cases htakt : ρ.zeit.takt t with
      | wartet label eq =>
          have heq := (ρ.zeit.wartet label).1
          rw [heq]
          exact ih c
      | schritt label step =>
          cases step with
          | kontext hkb hber hreg haus =>
              rename_i u plan spur c0 w
              obtain ⟨b, head, ideal⟩ := hreg
              have hmem : b ∈ boundsCode := by
                simpa only [boundsCode] using kopf_mem head
              have hbPriv : b.Privat := by
                rw [boundsUnit_code] at hmem
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
                all_goals
                  unfold Befehl.Privat Befehl.klasse
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
              obtain ⟨planEq, uEq⟩ :=
                (b.ideal_privat hbPriv c0 (ρ.zeit.zustand t) () [plan] u).1 ideal
              have hplanEq : plan = b.plan ((ρ.zeit.zustand t).lokal c0) 0 := by
                injection planEq with h
              obtain ⟨_, _, _, v, foi, _, heq⟩ := haus
              rw [hplanEq] at foi
              have hstill : (b.plan ((ρ.zeit.zustand t).lokal c0) 0).aktion.Still :=
                (b.privat_still_leer hbPriv ((ρ.zeit.zustand t).lokal c0)).1
              obtain ⟨_, _, lokalEq, _⟩ := foi.still_erhaelt hstill
              rw [heq]
              by_cases hc : c = c0
              · subst c
                rw [lokalEq, uEq]
                have hget : boundsCode[((ρ.zeit.zustand t).lokal c0).pc]? = some b := by
                  simpa only [boundsCode] using kopf_position head
                rw [boundsUnit_code] at hget
                have hlt : ((ρ.zeit.zustand t).lokal c0).pc < 6 :=
                  (List.getElem?_eq_some_iff.mp hget).1
                interval_cases hpc : ((ρ.zeit.zustand t).lokal c0).pc <;>
                  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hget
                all_goals
                  cases hget
                  simp only [Befehl.nach, Befehl.auswerten, Rahmen.schreibe,
                    Function.update_self, Rahmen.halt, if_false, List.length_cons,
                    boundsFunktionen platform ρ hρ t c0, Funktion.finde, List.map_nil,
                    List.flatMap_nil, List.nodup_nil, not_true_eq_false, if_false, List.find?,
                    Id.run]
                  try rw [ih c0]
                  all_goals simp only [boundsBinds, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
                  all_goals
                    first
                    | rw [hpc]; rfl
                    | change ((ρ.zeit.zustand t).lokal c0).lokale.length =
                        boundsBootCount + boundsBinds ((ρ.zeit.zustand t).lokal c0).pc
                      exact ih c0
              · rw [lokalEq, uEq]
                simp only [Befehl.nach, Function.update_of_ne hc]
                exact ih c
          | antwort _ h =>
              obtain ⟨_, _, _, heqst⟩ := h
              rw [heqst]
              exact ih c
          | interrupt _ h =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, heqst⟩ := h
              rw [heqst]
              exact ih c
          | iommu dma => rw [dma.frame]; exact ih c
          | absturz h =>
              obtain ⟨_, hst⟩ := AbsturzSchritt.genau h
              rw [hst]
              have hboot :
                  (((ρ.zeit.zustand t).wiederanlauf
                      ((fragment Ast.Category.unit boundsUnit).einheit platform).einrichtung.wiederanlauf
                      t (nachAbsturz (ρ.zeit.zustand t).persistenz)).lokal c) =
                    ((startdaten (fragment Ast.Category.unit boundsUnit).eingang
                      (fragment Ast.Category.unit boundsUnit).eintritte (some 0)).lokal c) := rfl
              rw [hboot]
              rw [boundsBootLokale, boundsBootPc, boundsBinds, Nat.add_zero]

end Gabbro.Core.Ast.InternalState
