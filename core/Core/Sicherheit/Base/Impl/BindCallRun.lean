module

public import Core.Sicherheit.Base.Impl.CheckedWitness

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
    List.nil_append, witnessName_beq, witnessValBeq, dBindWrittenValid, dBindOrdinary,
    witnessDirectName, witnessOrdinary]
  rfl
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

end Gabbro.Core.Base.Impl

end
