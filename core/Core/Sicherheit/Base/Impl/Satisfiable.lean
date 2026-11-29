module

public import Core.Sicherheit.Base.Impl.Proofs
public import Core.Sicherheit.Base.Satisfiable

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- A small checked name used by the witness. -/
private def witnessName : Identifier :=
  ⟨['v'], ⟨'v', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by
      intro a h
      cases h⟩⟩

private theorem witnessOrdinary : ordinaryLocal witnessName := by
  change witnessName.val ≠ "true".toList ∧ witnessName.val ≠ "false".toList ∧
    witnessName.val ≠ "lenof".toList ∧ witnessName.val ≠ "Some".toList ∧
    witnessName.val ≠ "None".toList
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

/-- The braced yes-branch of the witness branch. -/
private def yesBody : BBlock (some .bool) [] [] :=
  BBlock.step .empty BBlock.done

/-- The then/else of the witness branch. -/
private def witnessIte : BCore (some .bool) [] [] :=
  .ite Expr.trueLit (BBraced.braces yesBody) (BBraced.braces BBlock.done)

/-- The binding after the branch. -/
private def witnessLet : BCore (some .bool) [] [⟨witnessName, .int 0 0, false, false, false⟩] :=
  .letImmutable witnessName witnessOrdinary (Expr.lit 0)

/-- The body of the witness block: a branch followed by an immutable binding. -/
private def witnessBlock : BBlock (some .bool) [] [] :=
  BBlock.step (BStmt.core witnessIte)
    (BBlock.step (BStmt.core witnessLet) BBlock.done)

/-- The initial configuration. -/
private def witnessStart : BaseConfig :=
  mk leereUmgebung (restCont witnessBlock .nil) .running []

/-- The successor of a running configuration with a nonempty continuation. -/
private def stepNext (c : BaseConfig) : BaseConfig :=
  match c.rest with
  | .cons frame outer => stepFrameTotal c.env c.functions frame outer
  | .nil => c

/-- Six configurations: the initial one and five successive steps. -/
private def c0 : BaseConfig := witnessStart
private def c1 : BaseConfig := stepNext c0
private def c2 : BaseConfig := stepNext c1
private def c3 : BaseConfig := stepNext c2
private def c4 : BaseConfig := stepNext c3
private def c5 : BaseConfig := stepNext c4

private def witnessRun : List BaseConfig := [c0, c1, c2, c3, c4, c5]

private theorem step_c0 : BaseStep c0 c1 := by
  simp only [BaseStep, baseStep, c1, stepNext, c0, witnessStart]

private theorem step_c1 : BaseStep c1 c2 := by
  simp only [BaseStep, baseStep, c2, stepNext, c1, c0, witnessStart, stepFrameTotal]

private theorem step_c2 : BaseStep c2 c3 := by
  simp only [BaseStep, baseStep, c3, stepNext, c2, c1, c0, witnessStart, stepFrameTotal]

private theorem step_c3 : BaseStep c3 c4 := by
  simp only [BaseStep, baseStep, c4, stepNext, c3, c2, c1, c0, witnessStart, stepFrameTotal]

private theorem step_c4 : BaseStep c4 c5 := by
  simp only [BaseStep, baseStep, c5, stepNext, c4, c3, c2, c1, c0, witnessStart, stepFrameTotal]

/-- There is a checked core run of at least five steps, on a unit whose function also carries a
    call and a measured loop (reused from the base-calculus satisfiability witness). -/
theorem baseImplCore_satisfiable :
    ∃ unit : BaseUnit, ∃ fn : BFunction,
      fn ∈ unit.functions ∧ BFunction.hasCall fn = true ∧ BFunction.hasMeasure fn = true ∧
      ∃ run : List BaseConfig, run.length ≥ 5 ∧
        (∀ pair ∈ run.zip run.tail, BaseStep pair.1 pair.2) := by
  obtain ⟨unit, fn, inUnit, call, measure, memory⟩ := BaseUnit_nonempty
  refine ⟨unit, fn, inUnit, call, measure, witnessRun, ?_, ?_⟩
  · decide
  · intro pair membership
    simp only [witnessRun, List.mem_zip, List.mem_tail] at membership
    obtain ⟨n, bound, nth, successor⟩ := membership
    interval_cases n <;>
      first | exact step_c0 | exact step_c1 | exact step_c2 | exact step_c3 | exact step_c4

end Gabbro.Core.Base.Impl
