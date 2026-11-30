module

public import Core.Sicherheit.Base.Impl.Proofs
public import Core.Sicherheit.Base.Satisfiable
public import Core.Sicherheit.Base.Impl.Run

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

/-- Force the running status on a configuration; the witness steps never halt. -/
def forceRunning (c : BaseConfig) : BaseConfig := { c with status := .running }

/-- Fifteen configurations: the initial one and fourteen successive steps. -/
def c0 : BaseConfig := forceRunning witnessStart
def c1 : BaseConfig := forceRunning (stepNext c0)
def c2 : BaseConfig := forceRunning (stepNext c1)
def c3 : BaseConfig := forceRunning (stepNext c2)
def c4 : BaseConfig := forceRunning (stepNext c3)
def c5 : BaseConfig := forceRunning (stepNext c4)
def c6 : BaseConfig := forceRunning (stepNext c5)
def c7 : BaseConfig := forceRunning (stepNext c6)
def c8 : BaseConfig := forceRunning (stepNext c7)
def c9 : BaseConfig := forceRunning (stepNext c8)
def c10 : BaseConfig := forceRunning (stepNext c9)
def c11 : BaseConfig := forceRunning (stepNext c10)
def c12 : BaseConfig := forceRunning (stepNext c11)
def c13 : BaseConfig := forceRunning (stepNext c12)
def c14 : BaseConfig := forceRunning (stepNext c13)

def witnessRun : List BaseConfig :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]

theorem step_c0 : BaseStep c0 c1 := by rfl
theorem step_c1 : BaseStep c1 c2 := by rfl
theorem step_c2 : BaseStep c2 c3 := by rfl
theorem step_c3 : BaseStep c3 c4 := by
  have hrun : c3.status = .running := rfl
  cases hc : c3.rest with
  | nil =>
      simp only [BaseStep, baseStep, forceRunning, stepNext, hrun, hc]
  | cons frame outer =>
      simp only [BaseStep, baseStep, forceRunning, stepNext, hrun, hc]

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

/-- The concrete bounded interpreter run: fourteen fuel units return the final configuration.
    Each step is proved separately by reduction, never by reducing the whole chain at once. -/
theorem runSteps_fourteen : runSteps 14 c0 = some c14 := by
  apply runSteps_succ_of_step step_c0
  apply runSteps_succ_of_step step_c1
  apply runSteps_succ_of_step step_c2
  apply runSteps_succ_of_step step_c3
  apply runSteps_succ_of_step step_c4
  apply runSteps_succ_of_step step_c5
  apply runSteps_succ_of_step step_c6
  apply runSteps_succ_of_step step_c7
  apply runSteps_succ_of_step step_c8
  apply runSteps_succ_of_step step_c9
  apply runSteps_succ_of_step step_c10
  apply runSteps_succ_of_step step_c11
  apply runSteps_succ_of_step step_c12
  apply runSteps_succ_of_step step_c13
  rfl

/-- The same run as a counted chain of fourteen single steps, composed explicitly from the
    single-step lemmas. -/
theorem witnessSteps : BaseStepsOfLength 14 c0 c14 :=
  .tail step_c0 <| .tail step_c1 <| .tail step_c2 <| .tail step_c3 <|
  .tail step_c4 <| .tail step_c5 <| .tail step_c6 <| .tail step_c7 <|
  .tail step_c8 <| .tail step_c9 <| .tail step_c10 <| .tail step_c11 <|
  .tail step_c12 <| .tail step_c13 <| .refl

/-- The interpreter soundness lemma applied to the concrete run gives the same counted chain. -/
theorem witnessSteps_sound : BaseStepsOfLength 14 c0 c14 :=
  runSteps_sound_length 14 c0 c14 runSteps_fourteen

/-- There is a checked core run with range iteration, a branch, a call whose return value is bound,
    and a labelled break. The chain has fourteen steps, hence at least twelve; it is composed from
    the single-step lemmas and transported through the interpreter's soundness lemma. -/
theorem baseImplCore_satisfiable :
    ∃ unit : BaseUnit, ∃ fn : BFunction,
      fn ∈ unit.functions ∧ BFunction.hasCall fn = true ∧ BFunction.hasMeasure fn = true ∧
      ∃ m : Nat, 12 ≤ m ∧ BaseStepsOfLength m c0 c14 := by
  refine ⟨witnessUnit, mainFn, ?_, ?_, ?_, 14, ?_, witnessSteps⟩
  · simp only [witnessFunctions, List.mem_cons, List.mem_singleton, eq_self, true_or]
  · simp only [BFunction.hasCall, BBraced.has, BBlock.has, BStmt.hasCall, BCore.hasCall,
      mainFn, witnessBlock, witnessRange, witnessForever, Bool.false_or, Bool.true_or,
      Bool.or_false, Bool.or_true]
  · simp only [BFunction.hasMeasure, BBraced.has, BBlock.has, BStmt.hasMeasure,
      BCore.hasMeasure, mainFn, witnessBlock, witnessRange, witnessForever,
      Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true]
  · omega

end Gabbro.Core.Base.Impl
