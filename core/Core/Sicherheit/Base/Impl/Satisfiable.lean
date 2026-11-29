module

public import Core.Sicherheit.Base.Impl.Proofs
public import Core.Sicherheit.Base.Satisfiable

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Text

/-- A small checked name used by the witness. -/
def witnessName : Identifier :=
  ⟨['v'], ⟨'v', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by
      intro a h
      cases h⟩⟩

theorem witnessOrdinary : ordinaryLocal witnessName := by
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

/-- The witness name is not the reserved mutable marker. -/
def witnessNotMut : witnessName.val ≠ "mut".toList := by
  intro h
  cases h

/-- The witness name is a valid direct-call target. -/
theorem witnessDirectName : directName witnessName := by
  change ordinaryLocal witnessName ∧ witnessName.val ∉
    ["let", "if", "return", "while", "for", "leave", "next", "match", "forever", "mem"].map String.toList
  constructor
  · exact witnessOrdinary
  · simp only [witnessName, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h | h | h | h | h | h) <;> cases h

def witnessCall : DirectCall [] := ⟨witnessName, witnessDirectName, []⟩

/-- The callee returns the literal zero. -/
def calleeBody : BBraced (some (.int 0 0)) [] :=
  BBraced.braces (BBlock.step
    (BStmt.core (.returnValue (expected := .int 0 0) (by rfl) (Expr.lit 0) (by simp only [Fits]; omega)))
    BBlock.done)

def callee : BFunction := ⟨witnessName, [], some (.int 0 0), calleeBody⟩

/-- The loop index binding used by the witness range. -/
def indexBinding : Binding := rangeBinding witnessName 0 2

def branchCall : DirectCall [indexBinding] := ⟨witnessName, witnessDirectName, []⟩

/-- The then-branch calls the callee; the else-branch is empty. Both run in the index scope. -/
def branchBody : BBraced (some (.int 0 0)) [indexBinding] :=
  BBraced.braces (BBlock.step (BStmt.core (.callDirect branchCall)) BBlock.done)

def rangeBody : BBraced (some (.int 0 0)) [indexBinding] :=
  BBraced.braces (BBlock.step
    (BStmt.core (.ite Expr.trueLit branchBody (BBraced.braces BBlock.done)))
    BBlock.done)

/-- The range iterates the index over 0, 1 and 2. -/
def witnessRange : BCore (some (.int 0 0)) [] [] :=
  .forRange witnessName witnessOrdinary
    (Expr.lit 0 : Expr [] (.int 0 0)) (Expr.lit 2 : Expr [] (.int 2 2))
    (by simp only [Expr.static]) (by simp only [Expr.static]) rangeBody

/-- A labelled unbounded loop whose body breaks on its first pass. -/
def witnessForever : BCore (some (.int 0 0)) [] [] :=
  .forever (some witnessName)
    (BBraced.braces (BBlock.step (BStmt.core (.break witnessName)) BBlock.done))

/-- The witness program: range loop, branch, call, then a break out of a labelled forever loop. -/
def witnessBlock : BBlock (some (.int 0 0)) [] [] :=
  BBlock.step (BStmt.core witnessRange)
    (BBlock.step (BStmt.core witnessForever) BBlock.done)

/-- The main function carries the run's call and loop. -/
def mainFn : BFunction := ⟨witnessName, [], some (.int 0 0), BBraced.braces witnessBlock⟩

def witnessFunctions : List BFunction := [callee, mainFn]

def witnessUnit : BaseUnit :=
  { functions := witnessFunctions, types := [], regionTables := [], entries := [],
    channels := [], rowChoices := [] }

/-- The initial configuration. -/
def witnessStart : BaseConfig :=
  mk leereUmgebung (restCont witnessBlock .nil) .running witnessFunctions

/-- The successor of a running configuration with a nonempty continuation. -/
def stepNext (c : BaseConfig) : BaseConfig :=
  match c.rest with
  | .cons frame outer => stepFrameTotal c.env c.functions frame outer
  | .nil => c

/-- Twenty-two configurations: the initial one and twenty-one successive steps. -/
def c0 : BaseConfig := witnessStart
def c1 : BaseConfig := stepNext c0
def c2 : BaseConfig := stepNext c1
def c3 : BaseConfig := stepNext c2
def c4 : BaseConfig := stepNext c3
def c5 : BaseConfig := stepNext c4
def c6 : BaseConfig := stepNext c5
def c7 : BaseConfig := stepNext c6
def c8 : BaseConfig := stepNext c7
def c9 : BaseConfig := stepNext c8
def c10 : BaseConfig := stepNext c9
def c11 : BaseConfig := stepNext c10
def c12 : BaseConfig := stepNext c11
def c13 : BaseConfig := stepNext c12
def c14 : BaseConfig := stepNext c13
def c15 : BaseConfig := stepNext c14
def c16 : BaseConfig := stepNext c15
def c17 : BaseConfig := stepNext c16
def c18 : BaseConfig := stepNext c17
def c19 : BaseConfig := stepNext c18
def c20 : BaseConfig := stepNext c19
def c21 : BaseConfig := stepNext c20

def witnessRun : List BaseConfig :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
   c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21]

theorem step_c0 : BaseStep c0 c1 := by rfl
theorem step_c1 : BaseStep c1 c2 := by rfl
theorem step_c2 : BaseStep c2 c3 := by rfl
theorem step_c3 : BaseStep c3 c4 := by rfl
theorem step_c4 : BaseStep c4 c5 := by rfl
theorem step_c5 : BaseStep c5 c6 := by rfl
theorem step_c6 : BaseStep c6 c7 := by rfl
theorem step_c7 : BaseStep c7 c8 := by rfl
theorem step_c8 : BaseStep c8 c9 := by rfl
theorem step_c9 : BaseStep c9 c10 := by rfl
theorem step_c10 : BaseStep c10 c11 := by rfl
theorem step_c11 : BaseStep c11 c12 := by rfl
theorem step_c12 : BaseStep c12 c13 := by rfl
theorem step_c13 : BaseStep c13 c14 := by rfl
theorem step_c14 : BaseStep c14 c15 := by rfl
theorem step_c15 : BaseStep c15 c16 := by rfl
theorem step_c16 : BaseStep c16 c17 := by rfl
theorem step_c17 : BaseStep c17 c18 := by rfl
theorem step_c18 : BaseStep c18 c19 := by rfl
theorem step_c19 : BaseStep c19 c20 := by rfl
theorem step_c20 : BaseStep c20 c21 := by rfl

/-- There is a checked core run of twenty-one steps with range iteration, a branch, a call whose
    return value is bound, and a labelled break. -/
theorem baseImplCore_satisfiable :
    ∃ unit : BaseUnit, ∃ fn : BFunction,
      fn ∈ unit.functions ∧ BFunction.hasCall fn = true ∧ BFunction.hasMeasure fn = true ∧
      ∃ n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 : BaseConfig,
        BaseStep c0 n1 ∧ BaseStep n1 n2 ∧ BaseStep n2 n3 ∧
        BaseStep n3 n4 ∧ BaseStep n4 n5 ∧ BaseStep n5 n6 ∧
        BaseStep n6 n7 ∧ BaseStep n7 n8 ∧ BaseStep n8 n9 ∧
        BaseStep n9 n10 ∧ BaseStep n10 n11 ∧ BaseStep n11 n12 := by
  refine ⟨witnessUnit, mainFn, ?_, ?_, ?_, c1, c2, c3, c4, c5, c6,
    c7, c8, c9, c10, c11, c12, ?_⟩
  · simp only [witnessFunctions, List.mem_cons, List.mem_singleton, eq_self, true_or]
  · simp only [BFunction.hasCall, BBraced.has, BBlock.has, BStmt.hasCall, BCore.hasCall,
      mainFn, witnessBlock, witnessRange, witnessForever, Bool.false_or, Bool.true_or,
      Bool.or_false, Bool.or_true]
  · simp only [BFunction.hasMeasure, BBraced.has, BBlock.has, BStmt.hasMeasure,
      BCore.hasMeasure, mainFn, witnessBlock, witnessRange, witnessForever,
      Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true]
  · exact ⟨step_c0, step_c1, step_c2, step_c3, step_c4, step_c5, step_c6, step_c7,
      step_c8, step_c9, step_c10, step_c11⟩

end Gabbro.Core.Base.Impl
