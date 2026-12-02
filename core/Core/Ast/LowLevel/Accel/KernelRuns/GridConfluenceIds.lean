module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridConfluence

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Lane identities are pairwise distinct in a well-formed grid: different
    indices hold lanes with different identities. -/
def gridIdsDistinct (lanes : List GridLane) : Prop :=
  ∀ i j : Nat, i ≠ j → ∀ a b : GridLane,
    gridGetLane lanes i = some a → gridGetLane lanes j = some b →
    a.id ≠ b.id

/-- Replacing a lane by one with the same identity keeps distinctness. -/
theorem gridIdsDistinct_set (lanes : List GridLane) (i : Nat)
    (old x : GridLane) :
    gridIdsDistinct lanes → gridGetLane lanes i = some old → x.id = old.id →
    gridIdsDistinct (gridSetLane lanes i x) := by
  intro hdist hget hid i' j' hne a b ha hb
  by_cases hi' : i' = i <;> by_cases hj' : j' = i
  · subst hi'
    subst hj'
    exact (hne rfl).elim
  · subst hj'
    have hlen := gridGetLane_some_length lanes i old hget
    have hbx : b = x := by
      have hsame := gridGetLane_setLane_same lanes i x hlen
      rw [hsame] at hb
      exact Option.some_inj.mp hb.symm
    subst hbx
    have ha' : gridGetLane lanes i' = some a := by
      have hother := gridGetLane_setLane_other lanes i i' x
        (fun heq => hi' heq.symm)
      rw [hother] at ha
      exact ha
    have hlt := hdist i' i hi' a old ha' hget
    rw [hid]
    exact hlt
  · subst hi'
    have hlen := gridGetLane_some_length lanes i old hget
    have hax : a = x := by
      have hsame := gridGetLane_setLane_same lanes i x hlen
      rw [hsame] at ha
      exact Option.some_inj.mp ha.symm
    subst hax
    have hb' : gridGetLane lanes j' = some b := by
      have hother := gridGetLane_setLane_other lanes i j' x
        (fun heq => hj' heq.symm)
      rw [hother] at hb
      exact hb
    have hne' : i ≠ j' := fun heq => hj' heq.symm
    have hlt := hdist i j' hne' old b hget hb'
    rw [hid]
    exact hlt
  · have ha' : gridGetLane lanes i' = some a := by
      have hother := gridGetLane_setLane_other lanes i i' x
        (fun heq => hi' heq.symm)
      rw [hother] at ha
      exact ha
    have hb' : gridGetLane lanes j' = some b := by
      have hother := gridGetLane_setLane_other lanes i j' x
        (fun heq => hj' heq.symm)
      rw [hother] at hb
      exact hb
    exact hdist i' j' hne a b ha' hb'

/-- A non-waiting operation head carries no joint instruction. -/
theorem gridOpHead_notJoint (instr : PerfCellInstruction) (u : Bool) :
    isWaitingHead ((.op instr, u)) = false →
    (isJointInstr instr && u) = false := by
  intro hwait
  cases instr with
  | subgroup a b c d e f =>
      cases u with
      | false => rfl
      | true => rfl
  | fma a b c d e =>
      cases u with
      | false => rfl
      | true => rfl
  | asyncCopy k s d t h =>
      cases u with
      | false => rfl
      | true => rfl
  | asyncWait t h =>
      cases u with
      | false => rfl
      | true => rfl
  | cluster op a b c =>
      cases op with
      | barrier =>
          cases u with
          | false => rfl
          | true =>
              have htrue : isWaitingHead
                  ((.op (.cluster .barrier a b c), true)) = true := rfl
              rw [htrue] at hwait
              cases hwait
      | rank =>
          cases u with
          | false => rfl
          | true => rfl
      | shared =>
          cases u with
          | false => rfl
          | true => rfl
  | gridBarrier h =>
      cases u with
      | false => rfl
      | true =>
          have htrue : isWaitingHead ((.op (.gridBarrier h), true)) = true :=
            rfl
          rw [htrue] at hwait
          cases hwait
  | wgmma f a b c t o h =>
      cases u with
      | false => rfl
      | true => rfl
  | warpSplit p c s h =>
      cases u with
      | false => rfl
      | true => rfl

/-- A single step with a recorded operation comes from an operation head
    that does not wait. -/
theorem gridSingleStep_some_op (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (lane' : GridLane) (step : PerfStep) (evs : List KernelMemEvent)
    (mem' : Nat → Nat) :
    gridSingleStep dispatch spaceOf lane mem =
      some (lane', some step, evs, mem') →
    ∃ (instr : PerfCellInstruction) (u : Bool) (tail : GridRest),
      lane.rest = ((.op instr, u) :: tail) ∧
      isWaitingHead ((.op instr, u)) = false := by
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
      | branch cond thenB elseB =>
          cases hside : perfCondHolds cond lane.state with
          | true =>
              have haux := gridSingleStepAux_restBranch dispatch spaceOf
                lane.id lane.state cond thenB elseB u tail mem hside
              rw [← hrest] at haux
              have hstep := gridSingleStep_ofAux dispatch spaceOf lane mem
                _ _ _ _ _ haux
              rw [hstep] at h
              cases h
          | false =>
              have haux := gridSingleStepAux_restBranchFalse dispatch spaceOf
                lane.id lane.state cond thenB elseB u tail mem hside
              rw [← hrest] at haux
              have hstep := gridSingleStep_ofAux dispatch spaceOf lane mem
                _ _ _ _ _ haux
              rw [hstep] at h
              cases h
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
          · refine ⟨instr, u, tail, rfl, ?_⟩
            cases hwt : isWaitingHead ((.op instr, u)) with
            | true => exact (hwait hwt).elim
            | false => rfl

/-- The exact shape of a recorded operation step. -/
theorem gridSingleStep_some_op_eq (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (lane' : GridLane) (step : PerfStep) (evs : List KernelMemEvent)
    (mem' : Nat → Nat) :
    gridSingleStep dispatch spaceOf lane mem =
      some (lane', some step, evs, mem') →
    ∃ (instr : PerfCellInstruction) (u : Bool) (tail : GridRest),
      lane.rest = ((.op instr, u) :: tail) ∧
      isWaitingHead ((.op instr, u)) = false ∧
      lane' = { lane with state := (perfExecOp dispatch lane.state instr u).1,
        rest := tail } ∧
      step = ⟨instr, u, lane.state,
        (perfExecOp dispatch lane.state instr u).2⟩ ∧
      evs = ((perfOpReads instr).map fun buf =>
        readEv lane.id (spaceScope (spaceOf buf)) buf (mem buf)) ++
        (match perfOpIssue instr with
        | some (_, dst) =>
            [writeEv lane.id (spaceScope (spaceOf dst)) dst
              (gridWriteValue instr mem)]
        | none => []) ∧
      mem' = (match perfOpIssue instr with
        | some (_, dst) =>
            Function.update mem dst (gridWriteValue instr mem)
        | none => mem) := by
  intro h
  obtain ⟨instr, u, tail, hrest, hwait⟩ :=
    gridSingleStep_some_op dispatch spaceOf lane mem lane' step evs mem' h
  have haux := gridSingleStepAux_restOp dispatch spaceOf lane.id lane.state
    instr u tail mem hwait
  rw [← hrest] at haux
  have hstep := gridSingleStep_ofAux dispatch spaceOf lane mem _ _ _ _ _
    haux
  rw [hstep] at h
  cases h
  exact ⟨instr, u, tail, hrest, hwait, rfl, rfl, rfl, rfl⟩

/-- Advancing a group past its barrier keeps every lane identity. -/
theorem gridGroupAdvance_id (dispatch : AccelDispatchState) (grp : Nat)
    (lane : GridLane) :
    (gridGroupAdvance dispatch grp lane).id = lane.id := by
  cases hbar : laneBarrierInstr lane with
  | none =>
      rw [gridGroupAdvance_none dispatch grp lane hbar]
  | some instr =>
      have heq := gridGroupAdvance_eq dispatch grp lane instr hbar
      rw [heq]
      by_cases hcond : lane.id.group = grp ∧
          isClusterBarrier instr = true
      · rw [if_pos hcond]
      · rw [if_neg hcond]

/-- Advancing the device past its barrier keeps every lane identity. -/
theorem gridDeviceAdvance_id (dispatch : AccelDispatchState)
    (lane : GridLane) :
    (gridDeviceAdvance dispatch lane).id = lane.id := by
  cases hbar : laneBarrierInstr lane with
  | none =>
      rw [gridDeviceAdvance_none dispatch lane hbar]
  | some instr =>
      have heq := gridDeviceAdvance_eq dispatch lane instr hbar
      rw [heq]
      by_cases hcond : isGridBarrier instr = true
      · rw [if_pos hcond]
      · rw [if_neg hcond]

/-- Mapping lanes with an identity-preserving function keeps distinctness. -/
theorem gridIdsDistinct_map (f : GridLane → GridLane) (lanes : List GridLane) :
    (∀ lane, (f lane).id = lane.id) → gridIdsDistinct lanes →
    gridIdsDistinct (lanes.map f) := by
  intro hfid hdist i j hne a b ha hb
  cases hAi : gridGetLane lanes i with
  | none =>
      rw [gridGetLane_map, hAi, Option.map_none] at ha
      cases ha
  | some a₀ =>
      cases hBj : gridGetLane lanes j with
      | none =>
          rw [gridGetLane_map, hBj, Option.map_none] at hb
          cases hb
      | some b₀ =>
          have ha0 : a = f a₀ := by
            have h1 : ((gridGetLane lanes i).map f) = some (f a₀) := by
              rw [hAi]
              rfl
            rw [gridGetLane_map, h1] at ha
            exact (Option.some_inj.mp ha).symm
          have hb0 : b = f b₀ := by
            have h1 : ((gridGetLane lanes j).map f) = some (f b₀) := by
              rw [hBj]
              rfl
            rw [gridGetLane_map, h1] at hb
            exact (Option.some_inj.mp hb).symm
          rw [ha0, hb0, hfid, hfid]
          exact hdist i j hne a₀ b₀ hAi hBj

/-- A group advance outside the group leaves the lane alone. -/
theorem gridGroupAdvance_outside (dispatch : AccelDispatchState)
    (grp : Nat) (lane : GridLane) (hout : lane.id.group ≠ grp) :
    gridGroupAdvance dispatch grp lane = lane := by
  cases hbar : laneBarrierInstr lane with
  | none => exact gridGroupAdvance_none dispatch grp lane hbar
  | some instr =>
      have heq := gridGroupAdvance_eq dispatch grp lane instr hbar
      rw [heq]
      have hcond : ¬ (lane.id.group = grp ∧
          isClusterBarrier instr = true) := fun hc => hout hc.1
      rw [if_neg hcond]

/-- A single step keeps the lane identity. -/
theorem gridSingleStep_id (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (lane' : GridLane) (ostep : Option PerfStep) (evs : List KernelMemEvent)
    (mem' : Nat → Nat) :
    gridSingleStep dispatch spaceOf lane mem = some (lane', ostep, evs, mem') →
    lane'.id = lane.id := by
  intro h
  cases hres : gridSingleStepAux dispatch spaceOf lane.id lane.state
      lane.rest mem with
  | none =>
      have hnone := gridSingleStep_ofNoneAux dispatch spaceOf lane mem hres
      rw [hnone] at h
      cases h
  | some res =>
      rcases res with ⟨s', r', o', e', m'⟩
      have hs := gridSingleStep_ofAux dispatch spaceOf lane mem s' r' o'
        e' m' hres
      rw [hs] at h
      cases h
      rfl

/-- The marker events of a group release ignore lanes outside the group. -/
theorem groupBarrierEvents_setLane_outside (lanes : List GridLane) (i : Nat)
    (grp : Nat) (old x : GridLane)
    (hget : gridGetLane lanes i = some old) (hold : old.id.group ≠ grp)
    (hx : x.id.group ≠ grp) :
    groupBarrierEvents (gridSetLane lanes i x) grp =
      groupBarrierEvents lanes grp := by
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero =>
          simp only [gridGetLane] at hget
          cases hget
      | succ n =>
          simp only [gridGetLane] at hget
          cases hget
  | cons head tail ih =>
      cases i with
      | zero =>
          have heq : head = old := by
            simp only [gridGetLane] at hget
            exact Option.some_inj.mp hget
          rw [← heq] at hold
          simp only [gridSetLane]
          have hxn : ¬ (x.id.group = grp ∧
              laneBarrierAux x.rest ≠ none) := fun hc => hx hc.1
          have hhn : ¬ (head.id.group = grp ∧
              laneBarrierAux head.rest ≠ none) := fun hc => hold hc.1
          simp only [groupBarrierEvents, if_neg hxn, if_neg hhn]
      | succ n =>
          simp only [gridGetLane] at hget
          simp only [gridSetLane, groupBarrierEvents]
          by_cases hhead : head.id.group = grp ∧
              laneBarrierAux head.rest ≠ none
          · rw [if_pos hhead, if_pos hhead, ih n hget]
          · rw [if_neg hhead, if_neg hhead, ih n hget]

/-- A grid step keeps distinct lane identities. -/
theorem gridStep_preserves_distinct (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g g' : GridState)
    (lbl : GridStepLabel) (evs : List KernelMemEvent) :
    gridIdsDistinct g.lanes →
    GridStep dispatch spaceOf g g' lbl evs → gridIdsDistinct g'.lanes := by
  intro hdist hstep
  cases hstep with
  | single hget hstep =>
      have hid := gridSingleStep_id _ _ _ _ _ _ _ _ hstep
      exact gridIdsDistinct_set _ _ _ _ hdist hget hid
  | branch hget hstep =>
      have hid := gridSingleStep_id _ _ _ _ _ _ _ _ hstep
      exact gridIdsDistinct_set _ _ _ _ hdist hget hid
  | groupBarrier hex hall heq =>
      rw [heq]
      exact gridIdsDistinct_map _ _ (gridGroupAdvance_id dispatch _) hdist
  | gridBarrier hex hall heq =>
      rw [heq]
      exact gridIdsDistinct_map _ _ (gridDeviceAdvance_id dispatch) hdist

end Gabbro.Core.Ast.LowLevel.AccelRuns
