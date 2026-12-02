module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceEvents

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

def GridWriteFree (g : GridState) : Prop :=
  ∀ lane ∈ g.lanes, WriteFreeRest lane.rest

theorem gridWriteFree_initLanes (body : PerfBody) (ids : List KernelLaneId)
    (mkState : KernelLaneId → PerfState) :
    perfBodyWrites body = [] →
    ∀ lane ∈ ids.map (fun id => (⟨id, mkState id, gridTagBody body⟩ : GridLane)),
      WriteFreeRest lane.rest := by
  intro hw lane hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨id, _, rfl⟩
  exact writeFreeRest_gridTagBody hw

theorem writeFreeRest_setLane (lanes : List GridLane) (i : Nat)
    (lane' : GridLane) :
    (∀ lane ∈ lanes, WriteFreeRest lane.rest) →
    WriteFreeRest lane'.rest →
    ∀ lane ∈ gridSetLane lanes i lane', WriteFreeRest lane.rest := by
  intro hall hnew lane hmem
  induction lanes generalizing i with
  | nil =>
      cases i <;> simp only [gridSetLane, List.not_mem_nil] at hmem
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [gridSetLane, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hnew
          · exact hall lane (List.mem_cons.mpr (Or.inr hmem))
      | succ n =>
          simp only [gridSetLane, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hall _ (List.mem_cons.mpr (Or.inl rfl))
          · exact ih n (fun l hl => hall l (List.mem_cons.mpr (Or.inr hl))) hmem



theorem gridSingleStep_writeFree (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane lane' : GridLane)
    (ostep : Option PerfStep) (evs : List KernelMemEvent) (mem mem' : Nat → Nat) :
    gridSingleStep dispatch spaceOf lane mem =
      some (lane', ostep, evs, mem') →
    WriteFreeRest lane.rest →
    WriteFreeRest lane'.rest := by
  intro hstep hwf
  cases hrl : lane.rest with
  | nil =>
      have hnone := gridSingleStep_none_of_nil dispatch spaceOf lane mem hrl
      rw [hnone] at hstep
      cases hstep
  | cons head tail =>
      rcases head with ⟨stmt, u⟩
      cases stmt with
      | branch cond thenB elseB =>
          have hwf' : WriteFreeRest ((.branch cond thenB elseB, u) :: tail) := by
            rw [← hrl]; exact hwf
          have hpair := writeFreeRest_branch_step hwf'
          cases hside : perfCondHolds cond lane.state with
          | true =>
              have hb := gridSingleStep_restBranch dispatch spaceOf lane mem
                cond thenB elseB u tail hside hrl
              rw [hb] at hstep
              cases hstep
              simpa using hpair.1
          | false =>
              have hb := gridSingleStep_restBranchFalse dispatch spaceOf lane mem
                cond thenB elseB u tail hside hrl
              rw [hb] at hstep
              cases hstep
              simpa using hpair.2
      | op instr =>
          have hwf' : WriteFreeRest ((.op instr, u) :: tail) := by
            rw [← hrl]; exact hwf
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
            exact writeFreeRest_tail_op hwf'

theorem gridGroupAdvance_writeFree (dispatch : AccelDispatchState) (grp : Nat)
    (lane : GridLane) :
    WriteFreeRest lane.rest → WriteFreeRest (gridGroupAdvance dispatch grp lane).rest := by
  intro hwf
  cases hbar : laneBarrierInstr lane with
  | none =>
      rw [gridGroupAdvance_none dispatch grp lane hbar]
      exact hwf
  | some instr =>
      rw [gridGroupAdvance_eq dispatch grp lane instr hbar]
      by_cases hcond : lane.id.group = grp ∧ isClusterBarrier instr = true
      · rw [if_pos hcond]
        obtain ⟨tail, hrest⟩ := laneBarrierInstr_cons lane instr hbar
        have hwf' : WriteFreeRest ((.op instr, true) :: tail) := by
          rw [← hrest]; exact hwf
        simp only [hrest]
        exact writeFreeRest_tail_op hwf'
      · rw [if_neg hcond]
        exact hwf

theorem gridDeviceAdvance_writeFree (dispatch : AccelDispatchState)
    (lane : GridLane) :
    WriteFreeRest lane.rest → WriteFreeRest (gridDeviceAdvance dispatch lane).rest := by
  intro hwf
  cases hbar : laneBarrierInstr lane with
  | none =>
      rw [gridDeviceAdvance_none dispatch lane hbar]
      exact hwf
  | some instr =>
      rw [gridDeviceAdvance_eq dispatch lane instr hbar]
      by_cases hcond : isGridBarrier instr = true
      · rw [if_pos hcond]
        obtain ⟨tail, hrest⟩ := laneBarrierInstr_cons lane instr hbar
        have hwf' : WriteFreeRest ((.op instr, true) :: tail) := by
          rw [← hrest]; exact hwf
        simp only [hrest]
        exact writeFreeRest_tail_op hwf'
      · rw [if_neg hcond]
        exact hwf

theorem gridWriteFree_setLane (g : GridState) (i : Nat) (lane' : GridLane) :
    GridWriteFree g → WriteFreeRest lane'.rest →
    GridWriteFree ⟨gridSetLane g.lanes i lane', g.mem⟩ := by
  intro hg hlane lane hmem
  exact writeFreeRest_setLane g.lanes i lane' hg hlane lane hmem

theorem gridWriteFree_map_group (dispatch : AccelDispatchState) (grp : Nat)
    (lanes : List GridLane) :
    (∀ lane ∈ lanes, WriteFreeRest lane.rest) →
    ∀ lane ∈ lanes.map (gridGroupAdvance dispatch grp), WriteFreeRest lane.rest := by
  intro hall lane hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨l, hl, rfl⟩
  exact gridGroupAdvance_writeFree dispatch grp l (hall l hl)

theorem gridWriteFree_map_device (dispatch : AccelDispatchState)
    (lanes : List GridLane) :
    (∀ lane ∈ lanes, WriteFreeRest lane.rest) →
    ∀ lane ∈ lanes.map (gridDeviceAdvance dispatch), WriteFreeRest lane.rest := by
  intro hall lane hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨l, hl, rfl⟩
  exact gridDeviceAdvance_writeFree dispatch l (hall l hl)

end Gabbro.Core.Ast.LowLevel.AccelRuns
