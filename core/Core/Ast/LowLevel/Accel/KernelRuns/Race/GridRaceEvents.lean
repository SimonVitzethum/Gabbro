module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceStep

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem writes_nil_of_issue_none {instr : PerfCellInstruction}
    (h : perfOpIssue instr = none) :
    (match perfOpIssue instr with
     | some (_, dst) => [writeEv ⟨0, 0, 0⟩ .system dst 0]
     | none => ([] : List KernelMemEvent)) = [] := by
  rw [h]

theorem gridSingleStepAux_writeEvents_nil (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (id : KernelLaneId) (state : PerfState)
    (instr : PerfCellInstruction) (u : Bool) (tail : GridRest) (mem : Nat → Nat)
    (hwait : isWaitingHead ((.op instr, u)) = false)
    (hw : perfOpWrites instr = []) :
    ∀ st' rest' ostep evs mem',
      gridSingleStepAux dispatch spaceOf id state (((.op instr, u)) :: tail) mem =
        some (st', rest', ostep, evs, mem') →
      ∀ e ∈ evs, e.isWrite = false := by
  intro st' rest' ostep evs mem' hstep e he
  have hissue : perfOpIssue instr = none :=
    perfOpIssue_none_of_writes_nil instr hw
  have haux := gridSingleStepAux_restOp dispatch spaceOf id state instr u tail mem hwait
  rw [haux] at hstep
  cases hstep
  rcases List.mem_append.mp he with hr | hwMem
  · have hr' := List.mem_map.mp hr
    rcases hr' with ⟨buf, _, rfl⟩
    rfl
  · simp only [hissue] at hwMem
    cases hwMem

theorem gridSingleStep_writeEvents_nil (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane lane' : GridLane)
    (ostep : Option PerfStep) (evs : List KernelMemEvent) (mem mem' : Nat → Nat)
    (hstep : gridSingleStep dispatch spaceOf lane mem =
      some (lane', ostep, evs, mem'))
    (hrest : WriteFreeRest lane.rest) :
    ∀ e ∈ evs, e.isWrite = false := by
  cases hrl : lane.rest with
  | nil =>
      have hnone := gridSingleStep_none_of_nil dispatch spaceOf lane mem hrl
      rw [hnone] at hstep
      cases hstep
  | cons head tail =>
      rcases head with ⟨stmt, u⟩
      cases stmt with
      | branch cond thenB elseB =>
          cases hside : perfCondHolds cond lane.state with
          | true =>
              have hb := gridSingleStep_restBranch dispatch spaceOf lane mem
                cond thenB elseB u tail hside hrl
              rw [hb] at hstep
              cases hstep
              intro e he
              cases he
          | false =>
              have hb := gridSingleStep_restBranchFalse dispatch spaceOf lane mem
                cond thenB elseB u tail hside hrl
              rw [hb] at hstep
              cases hstep
              intro e he
              cases he
      | op instr =>
          have hwf : WriteFreeRest ((.op instr, u) :: tail) := by
            rw [← hrl]
            exact hrest
          have hw := writeFreeRest_head_op hwf
          by_cases hwait : isWaitingHead ((.op instr, u)) = true
          · have haux := gridSingleStepAux_waitingNone dispatch spaceOf lane.id
              lane.state instr u tail mem hwait
            have hnone : gridSingleStep dispatch spaceOf lane mem = none :=
              gridSingleStep_ofNoneAux dispatch spaceOf lane mem (by rw [hrl]; exact haux)
            rw [hnone] at hstep
            cases hstep
          · have hwait' : isWaitingHead ((.op instr, u)) = false := by
              cases hwv : isWaitingHead ((.op instr, u)) with
              | true => exact (hwait hwv).elim
              | false => rfl
            have haux := gridSingleStepAux_restOp dispatch spaceOf lane.id
              lane.state instr u tail mem hwait'
            unfold gridSingleStep at hstep
            rw [hrl, haux] at hstep
            cases hstep
            intro e he
            rcases List.mem_append.mp he with hr | hwMem
            · have hr' := List.mem_map.mp hr
              rcases hr' with ⟨buf, _, rfl⟩
              rfl
            · have hissue : perfOpIssue instr = none :=
                perfOpIssue_none_of_writes_nil instr hw
              simp only [hissue] at hwMem
              cases hwMem

end Gabbro.Core.Ast.LowLevel.AccelRuns
