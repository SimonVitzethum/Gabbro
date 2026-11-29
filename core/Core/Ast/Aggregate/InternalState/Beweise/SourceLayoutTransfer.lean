/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/SourceLayoutTransfer.lean
  Subject:   Static half of `SourceNumericSlotLayoutAussage`: a checked unit emits a typed
             source scope at every numeric slot instruction. The runtime length half is
             a separate run invariant and is not claimed here.
-/
module

public import Core.Ast.Aggregate.InternalState.SourceLayout
public import Core.Ast.Aggregate.InternalState.Beweise.SourceFactsTransfer
public import Core.Ast.Aggregate.InternalState.Beweise.BoundsErfuellbar
import Init.Omega
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Every numeric slot instruction needs a fact row. -/
theorem numericSlotRequiresFacts (b : Befehl) (slot : numericSlotInstruction b = true) :
    requiresNumericFacts b = true := by
  unfold numericSlotInstruction at slot
  unfold requiresNumericFacts numericOperandDecoder
  cases b <;> simp at slot ⊢

/-- A checked numeric slot has a fact row whose check passes. -/
theorem sourceSlotRowAtHead {p : Fragment} {facts : Nat → Option (List NumericFact)}
    (checked : checkNumericFragment p facts = true)
    {s : Zustand} {c : Kontext} {b : Befehl}
    (head : kopf p.code s c = some b) (slot : numericSlotInstruction b = true) :
    ∃ row, facts (s.lokal c).pc = some row ∧ row.all NumericFact.check = true :=
  rowAtCheckedHead checked head (numericSlotRequiresFacts b slot)

/-- The emitted row of a local slot instruction exists only when the source scope
    at that position exists. -/
theorem sourceSlotScopeFromRow (tree : Ast.Unit) {pc : Nat} {b : Befehl}
    (head : (fragment .unit tree).code[pc]? = some b)
    (slot : numericSlotInstruction b = true)
    {row : List NumericFact}
    (rowEq : sourceNumericFacts tree pc = some row) :
    ∃ scope, (fragment .unit tree).quellScopeAt pc = some scope := by
  unfold sourceNumericFacts at rowEq
  simp only [List.getElem?_toArray, head, Option.bind_eq_bind, Option.bind_some] at rowEq
  cases b <;> simp only [numericSlotInstruction, Bool.false_eq_true] at slot
  all_goals
    simp only at rowEq
    cases hscope : (fragment .unit tree).quellScopeAt pc with
    | none => simp only [hscope, Option.map_none, Option.bind_none] at rowEq; cases rowEq
    | some scope => exact ⟨scope, rfl⟩

/-- At every reached slot head of a checked unit a source scope is emitted. -/
theorem sourceSlotScopeExists (tree : Ast.Unit) (checked : checkSourceNumericFacts tree = true)
    (platform : Plattform) (run : I.Lauf ((fragment .unit tree).einheit platform))
    (hrun : I.Laeufe ((fragment .unit tree).einheit platform) run)
    (cut : I.Schnitt ((fragment .unit tree).einheit platform) run) (c : Kontext) (b : Befehl) :
    let s := run.zeit.zustand cut.val
    kopf (fragment .unit tree).code s c = some b → numericSlotInstruction b = true →
    ∃ scope, (fragment .unit tree).quellScopeAt (s.lokal c).pc = some scope := by
  intro s head slot
  obtain ⟨_, rowEq, _⟩ := sourceSlotRowAtHead
    (p := fragment .unit tree) (facts := sourceNumericFacts tree)
    ((Bool.and_eq_true_iff.mp checked).2) head slot
  exact sourceSlotScopeFromRow tree (kopf_position head) slot rowEq

/-- The dynamic half holds for every ideal cut of the witness unit: its only slot
    head is the local read at position two, whose emitted scope has one binding. -/
theorem boundsUnitSlotLayout (platform : Plattform)
    (run : I.Lauf ((fragment .unit boundsUnit).einheit platform))
    (hrun : I.Laeufe ((fragment .unit boundsUnit).einheit platform) run)
    (cut : I.Schnitt ((fragment .unit boundsUnit).einheit platform) run) (c : Kontext) (b : Befehl) :
    kopf boundsCode (run.zeit.zustand cut.val) c = some b → numericSlotInstruction b = true →
    ∃ scope, (fragment .unit boundsUnit).quellScopeAt
        ((run.zeit.zustand cut.val).lokal c).pc = some scope ∧
      ((run.zeit.zustand cut.val).lokal c).lokale.length = scope.length := by
  intro head slot
  have hmem : b ∈ boundsCode := by
    simpa only [boundsCode] using kopf_mem head
  rw [boundsUnit_code] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hget : boundsCode[((run.zeit.zustand cut.val).lokal c).pc]? = some b := by
    simpa only [boundsCode] using kopf_position head
  have pc : ((run.zeit.zustand cut.val).lokal c).pc = 2 := by
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [numericSlotInstruction] at slot
      first | contradiction | exact boundsLesenPc hget
  refine ⟨[⟨boundsName, .int 0 0, false, true, false⟩], ?_, ?_⟩
  · rw [pc]
    rfl
  · have hlen := boundsLokale platform run hrun cut.val c
    rw [pc, boundsBinds] at hlen
    change ((run.zeit.zustand cut.val).lokal c).lokale.length =
      [⟨boundsName, .int 0 0, false, true, false⟩].length
    rw [hlen]
    rfl

end Gabbro.Core.Ast.InternalState
