module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridConfluenceIds

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- A recorded branch step comes from a branch head. -/
theorem gridSingleStep_branch_rest (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (lane' : GridLane) (mem' : Nat → Nat) :
    gridSingleStep dispatch spaceOf lane mem =
      some (lane', none, [], mem') →
    ∃ (cond : BranchCondition) (thenB elseB : PerfBody) (u : Bool)
      (tail : GridRest),
      lane.rest = ((.branch cond thenB elseB, u) :: tail) := by
  intro h
  cases hrest : lane.rest with
  | nil =>
      have haux : gridSingleStepAux dispatch spaceOf lane.id lane.state
          lane.rest mem = none := by
        rw [hrest]
        rfl
      have hnone := gridSingleStep_ofNoneAux dispatch spaceOf lane mem haux
      rw [hnone] at h
      cases h
  | cons head tail =>
      rcases head with ⟨stmt, u⟩
      cases stmt with
      | branch cond thenB elseB => exact ⟨cond, thenB, elseB, u, tail, rfl⟩
      | op instr =>
          by_cases hwait : isWaitingHead ((.op instr, u)) = true
          · have haux : gridSingleStepAux dispatch spaceOf lane.id
                lane.state lane.rest mem = none := by
              rw [hrest]
              exact gridSingleStepAux_waitingNone dispatch spaceOf lane.id
                lane.state instr u tail mem hwait
            have hnone :=
              gridSingleStep_ofNoneAux dispatch spaceOf lane mem haux
            rw [hnone] at h
            cases h
          · have hwait' : isWaitingHead ((.op instr, u)) = false := by
              cases hwt : isWaitingHead ((.op instr, u)) with
              | true => exact (hwait hwt).elim
              | false => rfl
            have haux := gridSingleStepAux_restOp dispatch spaceOf lane.id
              lane.state instr u tail mem hwait'
            rw [← hrest] at haux
            have hs := gridSingleStep_ofAux dispatch spaceOf lane mem
              _ _ _ _ _ haux
            rw [hs] at h
            cases h

/-- The exact outcome of a taken branch step at any memory. -/
theorem gridSingleStep_branchTrue_outcome (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (cond : BranchCondition) (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest)
    (hrest : lane.rest = ((.branch cond thenB elseB, u) :: tail))
    (hside : perfCondHolds cond lane.state = true) :
    gridSingleStep dispatch spaceOf lane mem =
      some ({ id := lane.id, state := lane.state,
        rest := ((thenB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail) },
        none, [], mem) := by
  have haux := gridSingleStepAux_restBranch dispatch spaceOf lane.id
    lane.state cond thenB elseB u tail mem hside
  rw [← hrest] at haux
  have hs := gridSingleStep_ofAux dispatch spaceOf lane mem _ _ _ _ _ haux
  have hif : ((if perfCondHolds cond lane.state then thenB else elseB).map
      fun stmt => (stmt, (u && cond.uniform))) =
      thenB.map fun stmt => (stmt, (u && cond.uniform)) := by
    rw [if_pos hside]
  rw [hif] at hs
  exact hs

/-- The exact outcome of an untaken branch step at any memory. -/
theorem gridSingleStep_branchFalse_outcome (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (cond : BranchCondition) (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest)
    (hrest : lane.rest = ((.branch cond thenB elseB, u) :: tail))
    (hside : perfCondHolds cond lane.state = false) :
    gridSingleStep dispatch spaceOf lane mem =
      some ({ id := lane.id, state := lane.state,
        rest := ((elseB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail) },
        none, [], mem) := by
  have haux := gridSingleStepAux_restBranchFalse dispatch spaceOf
    lane.id lane.state cond thenB elseB u tail mem hside
  rw [← hrest] at haux
  have hs := gridSingleStep_ofAux dispatch spaceOf lane mem _ _ _ _ _ haux
  have hif : ((if perfCondHolds cond lane.state then thenB else elseB).map
      fun stmt => (stmt, (u && cond.uniform))) =
      elseB.map fun stmt => (stmt, (u && cond.uniform)) := by
    have hneg : ¬ (perfCondHolds cond lane.state = true) := fun heq => by
      rw [hside] at heq
      cases heq
    rw [if_neg hneg]
  rw [hif] at hs
  exact hs

/-- Read events only depend on the read buffers. -/
theorem gridReadsMap_eq (bufs : List Nat) (id : KernelLaneId)
    (spaceOf : Nat → AccelMemClass) (memA mem : Nat → Nat)
    (hagree : ∀ buf ∈ bufs, memA buf = mem buf) :
    (bufs.map fun buf => readEv id (spaceScope (spaceOf buf)) buf
      (memA buf)) =
    (bufs.map fun buf => readEv id (spaceScope (spaceOf buf)) buf
      (mem buf)) := by
  induction bufs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons]
      have hb : memA b = mem b :=
        hagree b (List.mem_cons.mpr (Or.inl rfl))
      rw [hb]
      have ihr := ih (fun buf hm =>
        hagree buf (List.mem_cons.mpr (Or.inr hm)))
      rw [ihr]

/-- Replaying an operation step at a memory that agrees on its reads keeps
    the lane outcome and replays the same events with the new memory. -/
theorem gridSingleStep_op_rerun (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane)
    (mem memNew : Nat → Nat)
    (instr : PerfCellInstruction) (u : Bool) (tail : GridRest)
    (hrest : lane.rest = ((.op instr, u) :: tail))
    (hwait : isWaitingHead ((.op instr, u)) = false)
    (hagree : ∀ buf ∈ perfOpReads instr, memNew buf = mem buf)
    (hwrite : gridWriteValue instr memNew = gridWriteValue instr mem) :
    gridSingleStep dispatch spaceOf lane memNew =
      some ({ id := lane.id, state := (perfExecOp dispatch lane.state instr u).1, rest := tail },
        some ⟨instr, u, lane.state,
          (perfExecOp dispatch lane.state instr u).2⟩,
        ((perfOpReads instr).map fun buf =>
          readEv lane.id (spaceScope (spaceOf buf)) buf (mem buf)) ++
          (match perfOpIssue instr with
          | some (_, dst) =>
              [writeEv lane.id (spaceScope (spaceOf dst)) dst
                (gridWriteValue instr mem)]
          | none => []),
        (match perfOpIssue instr with
        | some (_, dst) =>
            Function.update memNew dst (gridWriteValue instr mem)
        | none => memNew)) := by
  have haux := gridSingleStepAux_restOp dispatch spaceOf lane.id lane.state
    instr u tail memNew hwait
  rw [← hrest] at haux
  have hs := gridSingleStep_ofAux dispatch spaceOf lane memNew _ _ _ _ _
    haux
  have hmap := gridReadsMap_eq (perfOpReads instr) lane.id spaceOf memNew
    mem hagree
  rw [hmap] at hs
  simp only [hwrite] at hs
  exact hs

end Gabbro.Core.Ast.LowLevel.AccelRuns
