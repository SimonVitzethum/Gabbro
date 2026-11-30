module

public import Core.Sicherheit.Base.Impl.RealLoop

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! A concrete interpreter run with fourteen single steps. Its written program contains a bound
    call and a labelled break, and both forms are stepped: the call enters a callee and binds its
    result; the break finds the mark of the labelled loop. The run is a chain of single-step lemmas,
    never a kernel reduction of a whole program or a decision procedure over strings. -/

/-- The written type of the bound call result. -/
def dBindWritten : WrittenType := .integer true 8 (some (0, 0))

theorem dBindWrittenValid : dBindWritten.valid [] := by
  simp only [dBindWritten, WrittenType.valid, WrittenType.storage, ↓reduceIte,
    Option.getD]
  omega

def dBindBinding : Binding := dBindWritten.binding witnessName false false

theorem dBindOrdinary : witnessName.val ≠ "mut".toList ∧ ordinaryLocal witnessName := by
  constructor
  · intro h
    cases h
  · exact witnessOrdinary

def dBindCall : BCore (some (.int 0 0)) [] [dBindBinding] :=
  .bindCall witnessName dBindOrdinary dBindWritten dBindWrittenValid
    (⟨witnessName, witnessDirectName, []⟩ : DirectCall [])

def dBoundBodyBlock : BBlock (some (.int 0 0)) [dBindBinding] [dBindBinding] :=
  BBlock.step (BStmt.core (.break witnessName)) BBlock.done

def dForeverBody : BBraced (some (.int 0 0)) [dBindBinding] :=
  BBraced.braces dBoundBodyBlock

def dForeverCore : BCore (some (.int 0 0)) [dBindBinding] [dBindBinding] :=
  .forever (some witnessName) dForeverBody

def dRestBlock : BBlock (some (.int 0 0)) [dBindBinding] [dBindBinding] :=
  BBlock.step (BStmt.core dForeverCore) BBlock.done

def dCallBlock : BBlock (some (.int 0 0)) [] [dBindBinding] :=
  BBlock.step (BStmt.core dBindCall) dRestBlock

def dEmpties : Nat → BBlock (some (.int 0 0)) [] [dBindBinding] →
    BBlock (some (.int 0 0)) [] [dBindBinding]
  | 0, rest => rest
  | n + 1, rest => BBlock.step BStmt.empty (dEmpties n rest)

def dBoundEnv : Umgebung [dBindBinding] :=
  Umgebung.erweitere leereUmgebung dBindBinding ⟨0, by omega, by omega⟩

def dCallFrame : BFrame [dBindBinding] [] :=
  .callReturnBind leereUmgebung dBindBinding dRestBlock .nil

def dBreakMark : BFrame [dBindBinding] [dBindBinding] :=
  .breakMark witnessName dBoundEnv

def dForeverFrame : BFrame [dBindBinding] [dBindBinding] :=
  .foreverLoop dForeverBody

def dDoneBlock : BBlock (some (.int 0 0)) [dBindBinding] [dBindBinding] := BBlock.done

def dStartBlock : BBlock (some (.int 0 0)) [] [dBindBinding] := dEmpties 9 dCallBlock

def d0 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block dStartBlock) .nil)
  .running [callee]
def d1 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 8 dCallBlock)) .nil)
  .running [callee]
def d2 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 7 dCallBlock)) .nil)
  .running [callee]
def d3 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 6 dCallBlock)) .nil)
  .running [callee]
def d4 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 5 dCallBlock)) .nil)
  .running [callee]
def d5 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 4 dCallBlock)) .nil)
  .running [callee]
def d6 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 3 dCallBlock)) .nil)
  .running [callee]
def d7 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 2 dCallBlock)) .nil)
  .running [callee]
def d8 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block (dEmpties 1 dCallBlock)) .nil)
  .running [callee]
def d9 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block dCallBlock) .nil)
  .running [callee]

def d10 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.block calleeBodyBlock)
    (BCont.cons (BFrame.braced [] (by rfl))
      (BCont.cons dCallFrame (BCont.cons (BFrame.block dRestBlock) .nil))))
  .running [callee]

def d11 : BaseConfig := mk dBoundEnv (BCont.cons (BFrame.block dRestBlock) .nil)
  .running [callee]

def d12 : BaseConfig := mk dBoundEnv
  (BCont.cons (BFrame.block dBoundBodyBlock)
    (BCont.cons (BFrame.braced [] (by rfl))
      (BCont.cons dForeverFrame
        (BCont.cons dBreakMark (BCont.cons (BFrame.block dDoneBlock) .nil)))))
  .running [callee]

def d13 : BaseConfig := mk dBoundEnv (BCont.cons (BFrame.block dDoneBlock) .nil)
  .running [callee]

def d14 : BaseConfig := mk dBoundEnv .nil .running [callee]

theorem dstep0 : BaseStep d0 d1 := by rfl
theorem dstep1 : BaseStep d1 d2 := by rfl
theorem dstep2 : BaseStep d2 d3 := by rfl
theorem dstep3 : BaseStep d3 d4 := by rfl
theorem dstep4 : BaseStep d4 d5 := by rfl
theorem dstep5 : BaseStep d5 d6 := by rfl
theorem dstep6 : BaseStep d6 d7 := by rfl
theorem dstep7 : BaseStep d7 d8 := by rfl
theorem dstep8 : BaseStep d8 d9 := by rfl
theorem dstep9 : BaseStep d9 d10 := by
  simp only [BaseStep, baseStep, stepFrameTotal, stepFrame, stepBlock, stepStmt, stepCore,
    enterBraced, enterDirect, restCont, findFunction, bindArgsFor, bindParams, d9, d10, mk,
    dCallBlock, dBindCall, dBindWritten, dBindBinding, dCallFrame, dRestBlock, dDoneBlock,
    callee, calleeBody, calleeBodyBlock, BBlock.bindings, BStmt.bindings, BCore.bindings,
    List.find?, List.map_nil, List.reverse_nil, if_pos, if_neg, Option.getD,
    List.nil_append, witnessName_beq, dBindWrittenValid, dBindOrdinary,
    witnessDirectName, witnessOrdinary]
theorem dstep10 : BaseStep d10 d11 := by rfl
theorem dstep11 : BaseStep d11 d12 := by rfl
theorem dstep12 : BaseStep d12 d13 := by rfl
theorem dstep13 : BaseStep d13 d14 := by rfl

/-- The concrete fourteen-fuel run: each step is a single reduction of one frame. -/
theorem dBindRun_fourteen : runSteps 14 d0 = some d14 := by
  apply runSteps_succ_of_step dstep0
  apply runSteps_succ_of_step dstep1
  apply runSteps_succ_of_step dstep2
  apply runSteps_succ_of_step dstep3
  apply runSteps_succ_of_step dstep4
  apply runSteps_succ_of_step dstep5
  apply runSteps_succ_of_step dstep6
  apply runSteps_succ_of_step dstep7
  apply runSteps_succ_of_step dstep8
  apply runSteps_succ_of_step dstep9
  apply runSteps_succ_of_step dstep10
  apply runSteps_succ_of_step dstep11
  apply runSteps_succ_of_step dstep12
  apply runSteps_succ_of_step dstep13
  rfl

/-- A run of at least fourteen steps that steps a bound call and a labelled break. -/
def BindCallBreakRunAussage : Prop :=
  ∃ (start final : BaseConfig) (n : Nat), 14 ≤ n ∧ runSteps n start = some final ∧
    start = d0 ∧ final = d14 ∧ BaseStep d9 d10 ∧ BaseStep d12 d13

theorem bindCallBreakRun : BindCallBreakRunAussage := by
  exact ⟨d0, d14, 14, le_rfl, dBindRun_fourteen, rfl, rfl, dstep9, dstep12⟩


/-! A callee that reaches the end of its body without a `return` leaves its call-return frame at
    the head of the continuation. The two written runs below show the machine's answer: a void
    caller resumes at its saved continuation and executes its remaining statements; a bound caller
    halts with the invalid-value reason. Both runs are chains of explicit one-frame steps. -/

/-- A void function whose body completes without a return. -/
def voidFallCalleeBodyBlock : BBlock none [] [] :=
  BBlock.step BStmt.empty BBlock.done

def voidFallCalleeBody : BBraced none [] := BBraced.braces voidFallCalleeBodyBlock

def voidFallCallee : BFunction := ⟨witnessName, [], none, voidFallCalleeBody⟩

def voidFallBracedFrame : BFrame [] [] :=
  BFrame.braced (BBlock.bindings voidFallCalleeBodyBlock)
    (BBlock.bindings_append voidFallCalleeBodyBlock)

def voidFallCall : DirectCall [] := ⟨witnessName, witnessDirectName, []⟩

/-- The two caller statements after the call. They are the statements that must still run. -/
def voidFallAfterBlock : BBlock none [] [] :=
  BBlock.step BStmt.empty (BBlock.step BStmt.empty BBlock.done)

def voidFallCallerBlock : BBlock none [] [] :=
  BBlock.step (BStmt.core (.callDirect voidFallCall : BCore none [] [])) voidFallAfterBlock

def voidFallCallerRest : BCont [] := BCont.cons (BFrame.block voidFallAfterBlock) .nil

def voidFall0 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block voidFallCallerBlock) .nil)
  .running [voidFallCallee]

def voidFall1 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.block voidFallCalleeBodyBlock)
    (BCont.cons voidFallBracedFrame
      (BCont.cons (BFrame.callReturnVoid leereUmgebung voidFallCallerRest) voidFallCallerRest)))
  .running [voidFallCallee]

def voidFall2 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.block (BBlock.done : BBlock none [] []))
    (BCont.cons voidFallBracedFrame
      (BCont.cons (BFrame.callReturnVoid leereUmgebung voidFallCallerRest) voidFallCallerRest)))
  .running [voidFallCallee]

def voidFall3 : BaseConfig := mk leereUmgebung
  (BCont.cons voidFallBracedFrame
    (BCont.cons (BFrame.callReturnVoid leereUmgebung voidFallCallerRest) voidFallCallerRest))
  .running [voidFallCallee]

def voidFall4 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.callReturnVoid leereUmgebung voidFallCallerRest) voidFallCallerRest)
  .running [voidFallCallee]

def voidFall5 : BaseConfig := mk leereUmgebung voidFallCallerRest .running [voidFallCallee]

def voidFall6 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.block (BBlock.step (BStmt.empty : BStmt none [] []) (BBlock.done : BBlock none [] []))) .nil)
  .running [voidFallCallee]

def voidFall7 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.block (BBlock.done : BBlock none [] [])) .nil)
  .running [voidFallCallee]

def voidFall8 : BaseConfig := mk leereUmgebung .nil .running [voidFallCallee]

theorem voidFall_step0 : BaseStep voidFall0 voidFall1 := by
  simp only [BaseStep, baseStep, stepFrameTotal, stepFrame, stepBlock, stepStmt, stepCore,
    enterBraced, enterDirect, restCont, findFunction, bindArgsFor, bindParams,
    voidFall0, voidFall1, voidFallCallerBlock, voidFallCall, voidFallCalleeBodyBlock,
    voidFallCalleeBody, voidFallCallee, voidFallAfterBlock, voidFallCallerRest, mk,
    List.find?, List.map_nil, List.reverse_nil, if_pos, if_neg, Option.getD,
    List.nil_append, witnessName_beq, witnessDirectName]
  rfl

theorem voidFall_step1 : BaseStep voidFall1 voidFall2 := by rfl
theorem voidFall_step2 : BaseStep voidFall2 voidFall3 := by rfl
theorem voidFall_step3 : BaseStep voidFall3 voidFall4 := by rfl
theorem voidFall_step4 : BaseStep voidFall4 voidFall5 := by rfl
theorem voidFall_step5 : BaseStep voidFall5 voidFall6 := by rfl
theorem voidFall_step6 : BaseStep voidFall6 voidFall7 := by rfl
theorem voidFall_step7 : BaseStep voidFall7 voidFall8 := by rfl

theorem voidFall_run : runSteps 8 voidFall0 = some voidFall8 := by
  apply runSteps_succ_of_step voidFall_step0
  apply runSteps_succ_of_step voidFall_step1
  apply runSteps_succ_of_step voidFall_step2
  apply runSteps_succ_of_step voidFall_step3
  apply runSteps_succ_of_step voidFall_step4
  apply runSteps_succ_of_step voidFall_step5
  apply runSteps_succ_of_step voidFall_step6
  apply runSteps_succ_of_step voidFall_step7
  rfl

/-- A void callee without a return resumes the caller, and both caller statements after the call
     are stepped before the run ends. -/
def VoidCalleeFallsThroughAussage : Prop :=
  ∃ start final : BaseConfig, ∃ n : Nat,
    runSteps n start = some final ∧ start = voidFall0 ∧ final = voidFall8 ∧
      BaseStep voidFall5 voidFall6 ∧ BaseStep voidFall6 voidFall7 ∧ BaseStep voidFall7 voidFall8

theorem voidCallee_fallsThrough_returns_erfuellbar : VoidCalleeFallsThroughAussage := by
  exact ⟨voidFall0, voidFall8, 8, voidFall_run, rfl, rfl,
    voidFall_step5, voidFall_step6, voidFall_step7⟩

theorem voidCallee_fallsThrough_returns : VoidCalleeFallsThroughAussage :=
  voidCallee_fallsThrough_returns_erfuellbar

/-- A value-returning function whose body completes without a return. -/
def bindFallCalleeBodyBlock : BBlock (some (.int 0 0)) [] [] :=
  BBlock.step BStmt.empty BBlock.done

def bindFallCalleeBody : BBraced (some (.int 0 0)) [] := BBraced.braces bindFallCalleeBodyBlock

def bindFallCallee : BFunction := ⟨witnessName, [], some (.int 0 0), bindFallCalleeBody⟩

def bindFallBracedFrame : BFrame [] [] :=
  BFrame.braced (BBlock.bindings bindFallCalleeBodyBlock)
    (BBlock.bindings_append bindFallCalleeBodyBlock)

/-- The bound call is followed by one caller statement, which the fall-through error never runs. -/
def bindFallAfterBlock : BBlock (some (.int 0 0)) [dBindBinding] [dBindBinding] :=
  BBlock.step BStmt.empty BBlock.done

def bindFallCallerBlock : BBlock (some (.int 0 0)) [] [dBindBinding] :=
  BBlock.step (BStmt.core dBindCall) bindFallAfterBlock

def bindFallCallerRest : BCont [dBindBinding] := BCont.cons (BFrame.block bindFallAfterBlock) .nil

def bindFall0 : BaseConfig := mk leereUmgebung (BCont.cons (BFrame.block bindFallCallerBlock) .nil)
  .running [bindFallCallee]

def bindFall1 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.block bindFallCalleeBodyBlock)
    (BCont.cons bindFallBracedFrame
      (BCont.cons (BFrame.callReturnBind leereUmgebung dBindBinding bindFallAfterBlock .nil)
        bindFallCallerRest)))
  .running [bindFallCallee]

def bindFall2 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.block (BBlock.done : BBlock (some (.int 0 0)) [] []))
    (BCont.cons bindFallBracedFrame
      (BCont.cons (BFrame.callReturnBind leereUmgebung dBindBinding bindFallAfterBlock .nil)
        bindFallCallerRest)))
  .running [bindFallCallee]

def bindFall3 : BaseConfig := mk leereUmgebung
  (BCont.cons bindFallBracedFrame
    (BCont.cons (BFrame.callReturnBind leereUmgebung dBindBinding bindFallAfterBlock .nil)
      bindFallCallerRest))
  .running [bindFallCallee]

def bindFall4 : BaseConfig := mk leereUmgebung
  (BCont.cons (BFrame.callReturnBind leereUmgebung dBindBinding bindFallAfterBlock .nil)
    bindFallCallerRest)
  .running [bindFallCallee]

def bindFall5 : BaseConfig := mk leereUmgebung .nil (.held .ungueltigerWert) [bindFallCallee]

theorem bindFall_step0 : BaseStep bindFall0 bindFall1 := by
  simp only [BaseStep, baseStep, stepFrameTotal, stepFrame, stepBlock, stepStmt, stepCore,
    enterBraced, enterDirect, restCont, findFunction, bindArgsFor, bindParams,
    bindFall0, bindFall1, bindFallCallerBlock, bindFallCalleeBodyBlock,
    bindFallCalleeBody, bindFallCallee, bindFallAfterBlock, bindFallCallerRest, mk,
    List.find?, List.map_nil, List.reverse_nil, if_pos, if_neg, Option.getD,
    List.nil_append, witnessName_beq, dBindCall, dBindBinding, dBindWritten,
    dBindWrittenValid, dBindOrdinary, witnessDirectName]
  rfl

theorem bindFall_step1 : BaseStep bindFall1 bindFall2 := by rfl
theorem bindFall_step2 : BaseStep bindFall2 bindFall3 := by rfl
theorem bindFall_step3 : BaseStep bindFall3 bindFall4 := by rfl
theorem bindFall_step4 : BaseStep bindFall4 bindFall5 := by rfl

theorem bindFall_run : runSteps 5 bindFall0 = some bindFall5 := by
  apply runSteps_succ_of_step bindFall_step0
  apply runSteps_succ_of_step bindFall_step1
  apply runSteps_succ_of_step bindFall_step2
  apply runSteps_succ_of_step bindFall_step3
  apply runSteps_succ_of_step bindFall_step4
  rfl

/-- A value-binding callee without a return halts at the invalid-value reason; the caller's later
     statement is not reached and the held configuration takes no further step. -/
def BindCalleeFallsThroughAussage : Prop :=
  ∃ start final : BaseConfig, ∃ n : Nat,
    runSteps n start = some final ∧ start = bindFall0 ∧ final = bindFall5 ∧
      final.status = .held .ungueltigerWert ∧ baseStep final = none

theorem bindCallee_fallsThrough_errors_erfuellbar : BindCalleeFallsThroughAussage := by
  exact ⟨bindFall0, bindFall5, 5, bindFall_run, rfl, rfl, rfl, rfl⟩

theorem bindCallee_fallsThrough_errors : BindCalleeFallsThroughAussage :=
  bindCallee_fallsThrough_errors_erfuellbar

end Gabbro.Core.Base.Impl

end
