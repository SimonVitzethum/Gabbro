module

public import Core.Ast.LowLevel.Accel.KernelRuns.Grid

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- The side a uniform branch takes: uniform conditions are constant, so the
    value decides. Lane-dependent branches have no static side. -/
def sideOf : BranchCondition → PerfBody → PerfBody → PerfBody
  | .constant true, thenB, _ => thenB
  | .constant false, _, elseB => elseB
  | _, _, _ => []

theorem perfCondHolds_const (v : Bool) (s : PerfState) :
    perfCondHolds (.constant v) s = v := by
  rfl

/-- Every operation costs one, every branch its sides: a measure that drops
    on every remainder step, including into tagged sides. -/
def gridRestNat : GridRest → Nat
  | [] => 0
  | ((.op _, _) :: tail) => 1 + gridRestNat tail
  | ((.branch _ thenB elseB, _) :: tail) =>
      1 + perfBodySize thenB + perfBodySize elseB + gridRestNat tail

theorem gridRestNat_cons_op (instr : PerfCellInstruction) (u : Bool)
    (tail : GridRest) :
    gridRestNat (((.op instr, u)) :: tail) = 1 + gridRestNat tail := rfl

theorem gridRestNat_cons_branch (cond : BranchCondition) (thenB elseB : PerfBody)
    (u : Bool) (tail : GridRest) :
    gridRestNat (((.branch cond thenB elseB, u)) :: tail) =
      1 + perfBodySize thenB + perfBodySize elseB + gridRestNat tail := rfl

theorem perfOpCost_pos (instr : PerfCellInstruction) :
    0 < perfOpCost instr := by
  cases instr with
  | subgroup _ _ _ _ _ _ => simp only [perfOpCost]; omega
  | fma _ _ _ _ _ => simp only [perfOpCost]; omega
  | asyncCopy _ _ _ _ _ => simp only [perfOpCost]; omega
  | asyncWait _ _ => simp only [perfOpCost]; omega
  | cluster op _ _ _ =>
      cases op with
      | barrier => simp only [perfOpCost]; omega
      | rank => simp only [perfOpCost]; omega
      | shared => simp only [perfOpCost]; omega
  | gridBarrier _ => simp only [perfOpCost]; omega
  | wgmma _ _ _ _ _ _ _ => simp only [perfOpCost]; omega
  | warpSplit _ _ _ _ => simp only [perfOpCost]; omega

theorem gridRestNat_map (b : PerfBody) (u : Bool) :
    gridRestNat (gridTagRest b u) = perfBodySize b := by
  induction b with
  | nil =>
      have h1 : gridTagRest ([] : PerfBody) u = [] := rfl
      have h2 : gridRestNat ([] : GridRest) = 0 := rfl
      rw [h1, h2]
      simp only [perfBodySize]
  | cons head tail ih =>
      cases head with
      | op instr =>
          simp only [gridTagRest, gridRestNat, perfBodySize, ih]
      | branch cond thenB elseB =>
          simp only [gridTagRest, gridRestNat, perfBodySize, ih]

/-- The joint barrier instructions remaining in a rest: the exact future that
    every lane of an accepted body shares. Non-joint heads contribute nothing;
    a uniform branch contributes its taken side, a lane-dependent branch only
    its suffix, since accepted bodies keep such sides joint-free. -/
def restJoints : GridRest → List PerfCellInstruction
  | [] => []
  | ((.op instr, u) :: tail) =>
      if isJointInstr instr && u then instr :: restJoints tail
      else restJoints tail
  | ((.branch cond thenB elseB, u) :: tail) =>
      if cond.uniform then
        restJoints (gridTagRest (sideOf cond thenB elseB) u) ++
          restJoints tail
      else restJoints tail
termination_by rest => gridRestNat rest
decreasing_by
  all_goals (
    first
      | (simp only [gridRestNat_cons_op]; omega)
      | (simp only [gridRestNat_cons_branch]; omega)
      | (simp only [gridRestNat_cons_branch, gridRestNat_map]; cases cond with
          | constant v =>
              cases v <;> simp only [sideOf, perfBodySize] <;> omega
          | laneLess bound => simp only [sideOf, perfBodySize]; omega
          | laneEqual lane bound => simp only [sideOf, perfBodySize]; omega))

theorem restJoints_opJoint (instr : PerfCellInstruction) (tail : GridRest) :
    isJointInstr instr = true →
    restJoints ((.op instr, true) :: tail) = instr :: restJoints tail := by
  intro h
  simp only [restJoints, h, Bool.true_and, if_true]

theorem restJoints_opOther (instr : PerfCellInstruction) (u : Bool)
    (tail : GridRest) :
    (isJointInstr instr && u) = false →
    restJoints ((.op instr, u) :: tail) = restJoints tail := by
  intro h
  have hneg : ¬ (isJointInstr instr && u) = true := by
    rw [h]
    decide
  simp only [restJoints]
  rw [if_neg hneg]

theorem restJoints_branchTrue (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest) :
    restJoints (((.branch (BranchCondition.constant true) thenB elseB, u)) ::
        tail) =
      restJoints (gridTagRest thenB u) ++ restJoints tail := by
  have hcond : (BranchCondition.constant true).uniform = true := rfl
  have hside : sideOf (BranchCondition.constant true) thenB elseB = thenB := rfl
  simp only [restJoints]
  rw [if_pos hcond, hside]

theorem restJoints_branchFalse (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest) :
    restJoints (((.branch (BranchCondition.constant false) thenB elseB, u)) ::
        tail) =
      restJoints (gridTagRest elseB u) ++ restJoints tail := by
  have hcond : (BranchCondition.constant false).uniform = true := rfl
  have hside : sideOf (BranchCondition.constant false) thenB elseB = elseB :=
    rfl
  simp only [restJoints]
  rw [if_pos hcond, hside]

theorem restJoints_branchLess (bound : Nat) (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest) :
    restJoints (((.branch (BranchCondition.laneLess bound) thenB elseB, u)) ::
        tail) =
      restJoints tail := by
  have hneg : ¬ (BranchCondition.laneLess bound).uniform = true := by
    intro hc
    simp only [BranchCondition.uniform] at hc
    cases hc
  simp only [restJoints]
  rw [if_neg hneg]

theorem restJoints_branchEqual (lane bound : Nat) (thenB elseB : PerfBody)
    (u : Bool) (tail : GridRest) :
    restJoints (((.branch (BranchCondition.laneEqual lane bound) thenB elseB,
        u)) :: tail) =
      restJoints tail := by
  have hneg : ¬ (BranchCondition.laneEqual lane bound).uniform = true := by
    intro hc
    simp only [BranchCondition.uniform] at hc
    cases hc
  simp only [restJoints]
  rw [if_neg hneg]

theorem listAppendAssoc (a b c : List PerfCellInstruction) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons h t ih =>
      show (h :: ((t ++ b) ++ c)) = (h :: (t ++ (b ++ c)))
      rw [ih]

theorem restJoints_append (a b : GridRest) :
    restJoints (a ++ b) = restJoints a ++ restJoints b := by
  induction a with
  | nil =>
      have hnil : ([] : GridRest) ++ b = b := rfl
      rw [hnil]
      have hnil2 : restJoints ([] : GridRest) = [] := by
        simp only [restJoints]
      rw [hnil2]
      have happ : ([] : List PerfCellInstruction) ++ restJoints b =
          restJoints b := rfl
      rw [happ]
  | cons head tail ih =>
      have hcons : (head :: tail) ++ b = head :: (tail ++ b) := rfl
      rw [hcons]
      rcases head with ⟨stmt, u⟩
      cases stmt with
      | op instr =>
          simp only [restJoints]
          rw [ih]
          have happ : ∀ (x : PerfCellInstruction) (X Y : List PerfCellInstruction),
              (x :: X) ++ Y = x :: (X ++ Y) := fun _ _ _ => rfl
          by_cases hcond : (isJointInstr instr && u) = true
          · simp only [if_pos hcond, happ]
          · simp only [if_neg hcond]
      | branch cond thenB elseB =>
          simp only [restJoints]
          rw [ih]
          by_cases hcond : cond.uniform = true
          · simp only [if_pos hcond, listAppendAssoc]
          · simp only [if_neg hcond]

/-- Whether an instruction is a cluster barrier. -/
def isClusterBarrier : PerfCellInstruction → Bool
  | .cluster .barrier _ _ _ => true
  | _ => false

/-- Whether an instruction is a grid barrier. -/
def isGridBarrier : PerfCellInstruction → Bool
  | .gridBarrier _ => true
  | _ => false

theorem isClusterBarrier_joint (instr : PerfCellInstruction) :
    isClusterBarrier instr = true → isJointInstr instr = true := by
  intro h
  cases instr with
  | subgroup _ _ _ _ _ _ => simp only [isClusterBarrier] at h; cases h
  | fma _ _ _ _ _ => simp only [isClusterBarrier] at h; cases h
  | asyncCopy _ _ _ _ _ => simp only [isClusterBarrier] at h; cases h
  | asyncWait _ _ => simp only [isClusterBarrier] at h; cases h
  | cluster op _ _ _ =>
      cases op with
      | barrier => simp only [isJointInstr]
      | rank => simp only [isClusterBarrier] at h; cases h
      | shared => simp only [isClusterBarrier] at h; cases h
  | gridBarrier _ => simp only [isClusterBarrier] at h; cases h
  | wgmma _ _ _ _ _ _ _ => simp only [isClusterBarrier] at h; cases h
  | warpSplit _ _ _ _ => simp only [isClusterBarrier] at h; cases h

theorem isGridBarrier_joint (instr : PerfCellInstruction) :
    isGridBarrier instr = true → isJointInstr instr = true := by
  intro h
  cases instr with
  | subgroup _ _ _ _ _ _ => simp only [isGridBarrier] at h; cases h
  | fma _ _ _ _ _ => simp only [isGridBarrier] at h; cases h
  | asyncCopy _ _ _ _ _ => simp only [isGridBarrier] at h; cases h
  | asyncWait _ _ => simp only [isGridBarrier] at h; cases h
  | cluster _ _ _ _ => simp only [isGridBarrier] at h; cases h
  | gridBarrier _ => simp only [isJointInstr]
  | wgmma _ _ _ _ _ _ _ => simp only [isGridBarrier] at h; cases h
  | warpSplit _ _ _ _ => simp only [isGridBarrier] at h; cases h

/-- Advancing one lane past its cluster barrier head for a group release:
    the shared executor evaluates the barrier, the head is consumed. Any
    other head is left alone. -/
def gridGroupAdvance (dispatch : AccelDispatchState) (grp : Nat)
    (lane : GridLane) : GridLane :=
  match laneBarrierInstr lane with
  | some instr =>
      if lane.id.group = grp ∧ isClusterBarrier instr = true then
        { lane with
          state := (perfExecOp dispatch lane.state instr
            (laneUniform lane)).1
          rest := match lane.rest with
            | _ :: tail => tail
            | [] => [] }
      else lane
  | none => lane

theorem gridGroupAdvance_eq (dispatch : AccelDispatchState) (grp : Nat)
    (lane : GridLane) (instr : PerfCellInstruction)
    (hbar : laneBarrierInstr lane = some instr) :
    gridGroupAdvance dispatch grp lane =
      (if lane.id.group = grp ∧ isClusterBarrier instr = true then
        { lane with
          state := (perfExecOp dispatch lane.state instr
            (laneUniform lane)).1
          rest := match lane.rest with
            | _ :: tail => tail
            | [] => [] }
      else lane) := by
  unfold gridGroupAdvance
  rw [hbar]

theorem gridGroupAdvance_none (dispatch : AccelDispatchState) (grp : Nat)
    (lane : GridLane) (hbar : laneBarrierInstr lane = none) :
    gridGroupAdvance dispatch grp lane = lane := by
  unfold gridGroupAdvance
  rw [hbar]

/-- Advancing one lane past its grid barrier head for a device release. -/
def gridDeviceAdvance (dispatch : AccelDispatchState) (lane : GridLane) :
    GridLane :=
  match laneBarrierInstr lane with
  | some instr =>
      if isGridBarrier instr = true then
        { lane with
          state := (perfExecOp dispatch lane.state instr
            (laneUniform lane)).1
          rest := match lane.rest with
            | _ :: tail => tail
            | [] => [] }
      else lane
  | none => lane

theorem gridDeviceAdvance_eq (dispatch : AccelDispatchState)
    (lane : GridLane) (instr : PerfCellInstruction)
    (hbar : laneBarrierInstr lane = some instr) :
    gridDeviceAdvance dispatch lane =
      (if isGridBarrier instr = true then
        { lane with
          state := (perfExecOp dispatch lane.state instr
            (laneUniform lane)).1
          rest := match lane.rest with
            | _ :: tail => tail
            | [] => [] }
      else lane) := by
  unfold gridDeviceAdvance
  rw [hbar]

theorem gridDeviceAdvance_none (dispatch : AccelDispatchState)
    (lane : GridLane) (hbar : laneBarrierInstr lane = none) :
    gridDeviceAdvance dispatch lane = lane := by
  unfold gridDeviceAdvance
  rw [hbar]

/-- The marker events of a group release: one per waiting lane of the group. -/
def groupBarrierEvents : List GridLane → Nat → List KernelMemEvent
  | [], _ => []
  | lane :: tail, grp =>
      if lane.id.group = grp ∧ laneBarrierAux lane.rest ≠ none then
        barrierEv lane.id .group :: groupBarrierEvents tail grp
      else groupBarrierEvents tail grp

/-- The marker events of a device release: one per lane at a grid barrier. -/
def deviceBarrierEvents : List GridLane → List KernelMemEvent
  | [] => []
  | lane :: tail =>
      match laneBarrierAux lane.rest with
      | some (.gridBarrier _) =>
          barrierEv lane.id .system :: deviceBarrierEvents tail
      | _ => deviceBarrierEvents tail

theorem groupBarrierEvents_barrier (lanes : List GridLane) (grp : Nat)
    (ev : KernelMemEvent) :
    ev ∈ groupBarrierEvents lanes grp →
    ev.isBarrier = true ∧ ev.scope = .group := by
  induction lanes with
  | nil =>
      intro hmem
      change ev ∈ groupBarrierEvents [] grp at hmem
      cases hmem
  | cons head tail ih =>
      intro hmem
      change ev ∈ groupBarrierEvents (head :: tail) grp at hmem
      by_cases hcond : head.id.group = grp ∧ laneBarrierAux head.rest ≠ none
      · have hif : (if head.id.group = grp ∧ laneBarrierAux head.rest ≠ none
            then barrierEv head.id .group :: groupBarrierEvents tail grp
            else groupBarrierEvents tail grp) =
            barrierEv head.id .group :: groupBarrierEvents tail grp := by
          rw [if_pos hcond]
        change ev ∈ (if head.id.group = grp ∧ laneBarrierAux head.rest ≠ none
            then barrierEv head.id .group :: groupBarrierEvents tail grp
            else groupBarrierEvents tail grp) at hmem
        rw [hif] at hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ⟨rfl, rfl⟩
        · exact ih hmem
      · have hif : (if head.id.group = grp ∧ laneBarrierAux head.rest ≠ none
            then barrierEv head.id .group :: groupBarrierEvents tail grp
            else groupBarrierEvents tail grp) =
            groupBarrierEvents tail grp := by
          rw [if_neg hcond]
        change ev ∈ (if head.id.group = grp ∧ laneBarrierAux head.rest ≠ none
            then barrierEv head.id .group :: groupBarrierEvents tail grp
            else groupBarrierEvents tail grp) at hmem
        rw [hif] at hmem
        exact ih hmem

theorem deviceBarrierEvents_barrier (lanes : List GridLane)
    (ev : KernelMemEvent) :
    ev ∈ deviceBarrierEvents lanes →
    ev.isBarrier = true ∧ ev.scope = .system := by
  induction lanes with
  | nil =>
      intro hmem
      change ev ∈ deviceBarrierEvents [] at hmem
      cases hmem
  | cons head tail ih =>
      intro hmem
      have hunfold : deviceBarrierEvents (head :: tail) =
          match laneBarrierAux head.rest with
          | some (.gridBarrier _) =>
              barrierEv head.id .system :: deviceBarrierEvents tail
          | _ => deviceBarrierEvents tail := rfl
      rw [hunfold] at hmem
      cases hbar : laneBarrierAux head.rest with
      | none =>
          rw [hbar] at hmem
          exact ih hmem
      | some instr =>
          rw [hbar] at hmem
          cases instr with
          | gridBarrier _ =>
              change ev ∈ barrierEv head.id .system ::
                deviceBarrierEvents tail at hmem
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | hmem
              · exact ⟨rfl, rfl⟩
              · exact ih hmem
          | subgroup _ _ _ _ _ _ => exact ih hmem
          | fma _ _ _ _ _ => exact ih hmem
          | asyncCopy _ _ _ _ _ => exact ih hmem
          | asyncWait _ _ => exact ih hmem
          | cluster _ _ _ _ => exact ih hmem
          | wgmma _ _ _ _ _ _ _ => exact ih hmem
          | warpSplit _ _ _ _ => exact ih hmem

end Gabbro.Core.Ast.LowLevel.AccelRuns
