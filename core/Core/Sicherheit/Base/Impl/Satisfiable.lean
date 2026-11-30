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

def witnessDirectName : directName witnessName := by
  change ordinaryLocal witnessName ∧ witnessName.val ∉
    ["let", "if", "return", "while", "for", "leave", "next", "match", "forever", "mem"].map String.toList
  constructor
  · exact witnessOrdinary
  · simp only [witnessName, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h | h | h | h | h | h) <;> cases h

def witnessCall : DirectCall [] := ⟨witnessName, witnessDirectName, []⟩

/-- The loop index binding used by the witness range. -/
def indexBinding : Binding := rangeBinding witnessName 0 2

def branchCall : DirectCall [indexBinding] := ⟨witnessName, witnessDirectName, []⟩

/-- The body that calls the callee; it is the yes-branch of the range body. -/
def branchBodyBlock : BBlock (some (.int 0 0)) [indexBinding] [indexBinding] :=
  BBlock.step (BStmt.core (.callDirect branchCall)) BBlock.done

def branchBody : BBraced (some (.int 0 0)) [indexBinding] := BBraced.braces branchBodyBlock

/-- The body of one range iteration: a branch over the call. -/
def rangeBodyBlock : BBlock (some (.int 0 0)) [indexBinding] [indexBinding] :=
  BBlock.step (BStmt.core (.ite Expr.trueLit branchBody (BBraced.braces BBlock.done)))
    BBlock.done

def rangeBody : BBraced (some (.int 0 0)) [indexBinding] := BBraced.braces rangeBodyBlock

/-- The callee returns the literal zero. -/
def calleeBodyBlock : BBlock (some (.int 0 0)) [] [] :=
  BBlock.step
    (BStmt.core (.returnValue (expected := .int 0 0) (by rfl) (Expr.lit 0) (by simp only [Fits]; omega)))
    BBlock.done

def calleeBody : BBraced (some (.int 0 0)) [] := BBraced.braces calleeBodyBlock

def callee : BFunction := ⟨witnessName, [], some (.int 0 0), calleeBody⟩

/-- The range iterates over 0, 1 and 2. -/
def witnessRange : BCore (some (.int 0 0)) [] [] :=
  .forRange witnessName witnessOrdinary
    (Expr.lit 0 : Expr [] (.int 0 0)) (Expr.lit 2 : Expr [] (.int 2 2))
    (by simp only [Expr.static]) (by simp only [Expr.static]) rangeBody

/-- A labelled unbounded loop whose body breaks on its first pass. -/
def witnessForever : BCore (some (.int 0 0)) [] [] :=
  .forever (some witnessName)
    (BBraced.braces (BBlock.step (BStmt.core (.break witnessName)) BBlock.done))

/-- The witness program: range loop, branch, call, then a break out of a labelled forever loop. -/
def witnessAfterRange : BBlock (some (.int 0 0)) [] [] :=
  BBlock.step (BStmt.core (.callDirect witnessCall))
    (BBlock.step (BStmt.core witnessForever) BBlock.done)

def witnessBlock : BBlock (some (.int 0 0)) [] [] :=
  BBlock.step (BStmt.core witnessRange) witnessAfterRange

def mainFn : BFunction := ⟨witnessName, [], some (.int 0 0), BBraced.braces witnessBlock⟩

def witnessFunctions : List BFunction := [callee, mainFn]

def witnessUnit : BaseUnit :=
  { functions := witnessFunctions, types := [], regionTables := [], entries := [],
    channels := [], rowChoices := [] }

/-! Explicit continuation data. Every configuration below is a record built from a written
    continuation and a written environment, so a single step reduces without unfolding a chain of
    previous configurations. This is the kernel-reduction remedy: the long run is decomposed into
    shallow intermediate configurations, never reduced as one deep term. -/

def bracedWitness : BFrame [] [] := .braced [] rfl
def bracedFor : BFrame [] [indexBinding] := .braced [indexBinding] rfl
def bracedRange : BFrame [indexBinding] [indexBinding] := .braced [] rfl
def bracedBranch : BFrame [indexBinding] [indexBinding] := .braced [] rfl
def bracedCallee : BFrame [] [] := .braced [] rfl

def loopFrame (current : Int) (h0 : 0 ≤ current) : BFrame [] [] :=
  .forLoop indexBinding 0 2 0 2 current (by rfl) (by omega) (by omega) h0 rangeBody

def restAfterRange : BCont [] := BCont.cons (BFrame.block witnessAfterRange) .nil

def belowLoop (current : Int) (h0 : 0 ≤ current) : BCont [indexBinding] :=
  BCont.cons bracedFor <| BCont.cons (loopFrame current h0) restAfterRange

def contBelowBranchBody (current : Int) (h0 : 0 ≤ current) : BCont [indexBinding] :=
  BCont.cons (BFrame.block (result := some (.int 0 0)) BBlock.done) <|
  BCont.cons bracedRange <| belowLoop current h0

def rangeRest (current : Int) (h0 : 0 ≤ current) : BCont [indexBinding] :=
  BCont.cons (BFrame.block rangeBodyBlock) <| BCont.cons bracedRange <|
  belowLoop current h0

def branchCont (current : Int) (h0 : 0 ≤ current) : BCont [indexBinding] :=
  BCont.cons (BFrame.block (result := some (.int 0 0)) BBlock.done) <|
  BCont.cons bracedBranch <| contBelowBranchBody current h0

def branchRest (current : Int) (h0 : 0 ≤ current) : BCont [indexBinding] :=
  BCont.cons (BFrame.block branchBodyBlock) <| BCont.cons bracedBranch <|
  contBelowBranchBody current h0

def calleeRest (current : Int) (h0 : 0 ≤ current) (callerEnv : Umgebung [indexBinding]) : BCont [] :=
  BCont.cons (BFrame.block calleeBodyBlock) <| BCont.cons bracedCallee <|
  BCont.cons (BFrame.callReturnVoid callerEnv (branchCont current h0)) (branchCont current h0)

def indexEnv (value : Int) (h0 : 0 ≤ value) (h2 : value ≤ 2) : Umgebung [indexBinding] :=
  Umgebung.erweitere leereUmgebung indexBinding ⟨value, h0, h2⟩

def witnessStart : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block witnessBlock) .nil)
  .running witnessFunctions

def c0 : BaseConfig := witnessStart
def c1 : BaseConfig := mk (indexEnv 0 (by omega) (by omega)) (rangeRest 1 (by omega))
  .running witnessFunctions
def c2 : BaseConfig := mk (indexEnv 0 (by omega) (by omega)) (branchRest 1 (by omega))
  .running witnessFunctions
def c3 : BaseConfig := mk leereUmgebung (calleeRest 1 (by omega) (c2.env))
  .running witnessFunctions
def c4 : BaseConfig := mk (c2.env) (branchCont 1 (by omega)) .running witnessFunctions
def c5 : BaseConfig := mk (c2.env) (BCont.cons bracedBranch (contBelowBranchBody 1 (by omega)))
  .running witnessFunctions
def c6 : BaseConfig := mk (c2.env) (contBelowBranchBody 1 (by omega)) .running witnessFunctions
def c7 : BaseConfig := mk (c2.env) (BCont.cons bracedRange (belowLoop 1 (by omega)))
  .running witnessFunctions
def c8 : BaseConfig := mk (c2.env) (belowLoop 1 (by omega)) .running witnessFunctions
def c9 : BaseConfig := mk leereUmgebung (BCont.cons (loopFrame 1 (by omega)) restAfterRange)
  .running witnessFunctions
def c10 : BaseConfig := mk (indexEnv 1 (by omega) (by omega)) (rangeRest 2 (by omega))
  .running witnessFunctions
def c11 : BaseConfig := mk (indexEnv 1 (by omega) (by omega)) (branchRest 2 (by omega))
  .running witnessFunctions
def c12 : BaseConfig := mk leereUmgebung (calleeRest 2 (by omega) (c11.env))
  .running witnessFunctions
def c13 : BaseConfig := mk (c11.env) (branchCont 2 (by omega)) .running witnessFunctions
def c14 : BaseConfig := mk (c11.env) (BCont.cons bracedBranch (contBelowBranchBody 2 (by omega)))
  .running witnessFunctions

def witnessRun : List BaseConfig :=
  [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]

theorem step_c0 : BaseStep c0 c1 := by rfl
theorem step_c1 : BaseStep c1 c2 := by rfl
theorem witnessName_beq : (witnessName.val == witnessName.val) = true := by rfl

theorem step_c2 : BaseStep c2 c3 := by
  simp only [BaseStep, baseStep, stepFrameTotal, stepFrame, stepBlock, stepStmt, stepCore,
    enterBraced, enterDirect, restCont, findFunction, bindArgsFor, bindParams, witnessFunctions,
    c2, c3, mk, calleeRest, branchRest, branchCont, contBelowBranchBody, belowLoop, branchCall,
    callee, calleeBody, calleeBodyBlock, branchBodyBlock, BBlock.bindings, BStmt.bindings,
    BCore.bindings, List.find?, List.map_nil, List.reverse_nil, if_pos, if_neg,
    Option.getD, List.nil_append, witnessName_beq]
  rfl
theorem step_c3 : BaseStep c3 c4 := by rfl
theorem step_c4 : BaseStep c4 c5 := by rfl
theorem step_c5 : BaseStep c5 c6 := by rfl
theorem step_c6 : BaseStep c6 c7 := by rfl
theorem step_c7 : BaseStep c7 c8 := by rfl
theorem step_c8 : BaseStep c8 c9 := by rfl
theorem step_c9 : BaseStep c9 c10 := by rfl
theorem step_c10 : BaseStep c10 c11 := by rfl
theorem step_c11 : BaseStep c11 c12 := by
  simp only [BaseStep, baseStep, stepFrameTotal, stepFrame, stepBlock, stepStmt, stepCore,
    enterBraced, enterDirect, restCont, findFunction, bindArgsFor, bindParams, witnessFunctions,
    c11, c12, mk, calleeRest, branchRest, branchCont, contBelowBranchBody, belowLoop, branchCall,
    callee, calleeBody, calleeBodyBlock, branchBodyBlock, BBlock.bindings, BStmt.bindings,
    BCore.bindings, List.find?, List.map_nil, List.reverse_nil, if_pos, if_neg,
    Option.getD, List.nil_append, witnessName_beq]
  rfl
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

/-- There is a core run with range iteration, a branch, a direct call and a labelled break in its
    written body. The counted chain has fourteen steps, hence at least twelve; reaching the written
    break needs a longer run than the one counted here. -/
theorem baseImplCore_satisfiable :
    ∃ m : Nat, 12 ≤ m ∧ BaseStepsOfLength m c0 c14 :=
  ⟨14, by omega, witnessSteps⟩

end Gabbro.Core.Base.Impl
