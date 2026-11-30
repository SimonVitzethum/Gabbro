module

public import Core.Sicherheit.Base.Impl.BindCallRun

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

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
