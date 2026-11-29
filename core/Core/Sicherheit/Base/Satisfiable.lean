module

public import Core.Sicherheit.Base.Unit

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast
open Gabbro.Core.Text

/-- Joint satisfiability of the premises of the base-calculus theorems: a unit with one function
    whose body contains a direct call, a bounded loop with a descent measure and a structured
    memory access. Every typed index is discharged constructively; no compiler run is used. -/

private def satName : Identifier :=
  ⟨['r'], ⟨'r', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by
      intro a h
      cases h⟩⟩

private theorem satOrdinary : ordinaryLocal satName := by
  change satName.val ≠ "true".toList ∧ satName.val ≠ "false".toList ∧
    satName.val ≠ "lenof".toList ∧ satName.val ≠ "Some".toList ∧ satName.val ≠ "None".toList
  constructor
  · intro h
    cases h
  · constructor
    · intro h
      cases h
    · constructor
      · intro h
        cases h
      · constructor
        · intro h
          cases h
        · intro h
          cases h

private theorem satDirect : directName satName := by
  change ordinaryLocal satName ∧ satName.val ∉
    ["let", "if", "return", "while", "for", "leave", "next", "match", "forever", "mem"].map String.toList
  constructor
  · exact satOrdinary
  · simp only [satName, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h | h | h | h | h | h) <;> cases h

private def satRegionBinding : Binding := ⟨satName, .ownedRegion, false, false, false⟩

private def satScope : Scope := [satRegionBinding]

private theorem satHereVisible : (Local.here : Local satScope .ownedRegion).nameVisible := by
  change True
  trivial

private def satStore : BMemory (some .bool) satScope satScope :=
  .store (Local.here : Local satScope .ownedRegion) satHereVisible satOrdinary
    (Expr.lit 0) (Expr.lit 0) Gabbro.Core.Ref.Order.na BAccessScope.ownedRegion

private def satMeasure : Measure satScope := ⟨0, 0, Expr.lit 0, by exact le_refl (0 : Int)⟩

private def satLoop : BCore (some .bool) satScope satScope :=
  .whileMeasure Expr.trueLit satMeasure (BBraced.braces BBlock.done)

private def satCall : BCore (some .bool) satScope satScope :=
  .callDirect ⟨satName, satDirect, []⟩

private def satBody : BBlock (some .bool) satScope satScope :=
  BBlock.step (BStmt.core satLoop)
    (BBlock.step (BStmt.core satCall)
      (BBlock.step (BStmt.memory satStore) BBlock.done))

private def satFunction : BFunction :=
  ⟨satName, [satRegionBinding], some .bool,
    (BBraced.braces satBody : BBraced (some .bool) [satRegionBinding].reverse)⟩

theorem BaseUnit_nonempty :
    ∃ unit : BaseUnit, ∃ fn : BFunction,
      fn ∈ unit.functions ∧ BFunction.hasCall fn = true ∧
      BFunction.hasMeasure fn = true ∧ BFunction.hasMemory fn = true := by
  refine ⟨{ functions := [satFunction], types := [], regionTables := [], entries := [], channels := [], rowChoices := [] }, satFunction, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
  · simp only [BFunction.hasCall, BBraced.has, BBlock.has, BStmt.hasCall, BCore.hasCall, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
      satFunction, satBody, satLoop, satCall]
  · simp only [BFunction.hasMeasure, BBraced.has, BBlock.has, BStmt.hasMeasure, BCore.hasMeasure, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
      satFunction, satBody, satLoop, satCall]
  · simp only [BFunction.hasMemory, BBraced.has, BBlock.has, BStmt.hasMemory, Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true,
      satFunction, satBody, satStore]

end Gabbro.Core.Base
