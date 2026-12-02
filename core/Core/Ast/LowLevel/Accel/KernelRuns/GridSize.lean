module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridStep

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem gridSingleStepAux_waitingNone (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (id : KernelLaneId) (state : PerfState)
    (instr : PerfCellInstruction) (u : Bool) (tail : GridRest)
    (mem : Nat → Nat) :
    isWaitingHead ((.op instr, u)) = true →
    gridSingleStepAux dispatch spaceOf id state
      (((.op instr, u)) :: tail) mem = none := by
  intro hwait
  simp only [gridSingleStepAux, if_pos hwait]

theorem gridSingleStep_ofNoneAux (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat) :
    gridSingleStepAux dispatch spaceOf lane.id lane.state lane.rest mem = none →
    gridSingleStep dispatch spaceOf lane mem = none := by
  intro haux
  unfold gridSingleStep
  rw [haux]

theorem laneBarrierInstr_cons (lane : GridLane) (instr : PerfCellInstruction) :
    laneBarrierInstr lane = some instr →
    ∃ tail : GridRest, lane.rest = ((.op instr, true) :: tail) := by
  intro h
  change laneBarrierAux lane.rest = some instr at h
  cases hrest : lane.rest with
  | nil =>
      rw [hrest] at h
      have hnone : laneBarrierAux ([] : GridRest) = none := rfl
      rw [hnone] at h
      cases h
  | cons head tail =>
      rw [hrest] at h
      have hcons : laneBarrierAux (head :: tail) = laneBarrierHead head := rfl
      rw [hcons] at h
      rcases head with ⟨stmt, u⟩
      cases stmt with
      | branch c t e =>
          have hnone : laneBarrierHead ((.branch c t e, u)) = none := rfl
          rw [hnone] at h
          cases h
      | op opInstr =>
          cases u with
          | false =>
              have hnone : laneBarrierHead ((.op opInstr, false)) = none := rfl
              rw [hnone] at h
              cases h
          | true =>
              cases opInstr with
              | cluster op a b c =>
                  cases op with
                  | barrier =>
                      have hsome : laneBarrierHead
                          ((.op (.cluster .barrier a b c), true)) =
                          some (.cluster .barrier a b c) := rfl
                      rw [hsome] at h
                      cases h
                      exact ⟨tail, rfl⟩
                  | rank =>
                      have hnone : laneBarrierHead
                          ((.op (.cluster .rank a b c), true)) = none := rfl
                      rw [hnone] at h
                      cases h
                  | shared =>
                      have hnone : laneBarrierHead
                          ((.op (.cluster .shared a b c), true)) = none := rfl
                      rw [hnone] at h
                      cases h
              | gridBarrier hh =>
                  have hsome : laneBarrierHead ((.op (.gridBarrier hh), true)) =
                      some (.gridBarrier hh) := rfl
                  rw [hsome] at h
                  cases h
                  exact ⟨tail, rfl⟩
              | subgroup a b c d e f =>
                  have hnone : laneBarrierHead
                      ((.op (.subgroup a b c d e f), true)) = none := rfl
                  rw [hnone] at h
                  cases h
              | fma a b c d e =>
                  have hnone : laneBarrierHead ((.op (.fma a b c d e), true)) =
                      none := rfl
                  rw [hnone] at h
                  cases h
              | asyncCopy k s d t hh =>
                  have hnone : laneBarrierHead
                      ((.op (.asyncCopy k s d t hh), true)) = none := rfl
                  rw [hnone] at h
                  cases h
              | asyncWait t hh =>
                  have hnone : laneBarrierHead
                      ((.op (.asyncWait t hh), true)) = none := rfl
                  rw [hnone] at h
                  cases h
              | wgmma f a b c t o hh =>
                  have hnone : laneBarrierHead
                      ((.op (.wgmma f a b c t o hh), true)) = none := rfl
                  rw [hnone] at h
                  cases h
              | warpSplit p c s hh =>
                  have hnone : laneBarrierHead
                      ((.op (.warpSplit p c s hh), true)) = none := rfl
                  rw [hnone] at h
                  cases h

theorem gridGroupAdvance_short (dispatch : AccelDispatchState) (grp : Nat)
    (lane : GridLane) :
    (∃ instr, laneBarrierInstr lane = some instr ∧
      lane.id.group = grp ∧ isClusterBarrier instr = true) →
    ∃ tail : GridRest,
      (gridGroupAdvance dispatch grp lane).rest = tail ∧
      gridRestSize tail + 1 = gridRestSize lane.rest := by
  intro h
  obtain ⟨instr, hbar, hgrp, hclus⟩ := h
  obtain ⟨tail, hrest⟩ := laneBarrierInstr_cons lane instr hbar
  refine ⟨tail, ?_, ?_⟩
  · have hcond : lane.id.group = grp ∧ isClusterBarrier instr = true :=
      ⟨hgrp, hclus⟩
    rw [gridGroupAdvance_eq dispatch grp lane instr hbar, if_pos hcond, hrest]
  · have hcost := perfOpCost_pos instr
    simp only [gridRestSize, gridUntag, hrest, perfBodySize]
    omega

theorem gridDeviceAdvance_short (dispatch : AccelDispatchState)
    (lane : GridLane) :
    (∃ instr, laneBarrierInstr lane = some instr ∧
      isGridBarrier instr = true) →
    ∃ tail : GridRest,
      (gridDeviceAdvance dispatch lane).rest = tail ∧
      gridRestSize tail + 1 = gridRestSize lane.rest := by
  intro h
  obtain ⟨instr, hbar, hgrid⟩ := h
  obtain ⟨tail, hrest⟩ := laneBarrierInstr_cons lane instr hbar
  refine ⟨tail, ?_, ?_⟩
  · have hcond : isGridBarrier instr = true := hgrid
    rw [gridDeviceAdvance_eq dispatch lane instr hbar, if_pos hcond, hrest]
  · have hcost := perfOpCost_pos instr
    simp only [gridRestSize, gridUntag, hrest, perfBodySize]
    omega

theorem gridAdvance_group_le (dispatch : AccelDispatchState) (grp : Nat)
    (lane : GridLane) :
    gridRestSize (gridGroupAdvance dispatch grp lane).rest ≤
      gridRestSize lane.rest := by
  by_cases hpar : ∃ instr, laneBarrierInstr lane = some instr ∧
      lane.id.group = grp ∧ isClusterBarrier instr = true
  · obtain ⟨tail, htail, hsize⟩ := gridGroupAdvance_short dispatch grp lane hpar
    rw [htail]
    omega
  · have hsame : gridGroupAdvance dispatch grp lane = lane := by
      cases hbar : laneBarrierInstr lane with
      | none => exact gridGroupAdvance_none dispatch grp lane hbar
      | some instr =>
          have hcond : ¬ (lane.id.group = grp ∧
              isClusterBarrier instr = true) := by
            intro hc
            exact hpar ⟨instr, hbar, hc.1, hc.2⟩
          rw [gridGroupAdvance_eq dispatch grp lane instr hbar, if_neg hcond]
    rw [hsame]

theorem gridAdvance_device_le (dispatch : AccelDispatchState)
    (lane : GridLane) :
    gridRestSize (gridDeviceAdvance dispatch lane).rest ≤
      gridRestSize lane.rest := by
  by_cases hpar : ∃ instr, laneBarrierInstr lane = some instr ∧
      isGridBarrier instr = true
  · obtain ⟨tail, htail, hsize⟩ := gridDeviceAdvance_short dispatch lane hpar
    rw [htail]
    omega
  · have hsame : gridDeviceAdvance dispatch lane = lane := by
      cases hbar : laneBarrierInstr lane with
      | none => exact gridDeviceAdvance_none dispatch lane hbar
      | some instr =>
          have hcond : ¬ isGridBarrier instr = true := by
            intro hc
            exact hpar ⟨instr, hbar, hc⟩
          rw [gridDeviceAdvance_eq dispatch lane instr hbar, if_neg hcond]
    rw [hsame]

theorem gridSingleStep_sizeLt (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (lane' : GridLane) (ostep : Option PerfStep) (evs : List KernelMemEvent)
    (mem' : Nat → Nat) :
    gridSingleStep dispatch spaceOf lane mem = some (lane', ostep, evs, mem') →
    gridRestSize lane'.rest < gridRestSize lane.rest := by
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
      have hrest' : lane.rest = ((stmt, u) :: tail) := hrest
      cases stmt with
      | op instr =>
          by_cases hwait : isWaitingHead ((.op instr, u)) = true
          · have haux : gridSingleStepAux dispatch spaceOf lane.id lane.state
                lane.rest mem = none := by
              rw [hrest']
              simp only [gridSingleStepAux, if_pos hwait]
            have hnone :=
              gridSingleStep_ofNoneAux dispatch spaceOf lane mem haux
            rw [hnone] at h
            cases h
          · have hwait' : isWaitingHead ((.op instr, u)) = false := by
              cases hwt : isWaitingHead ((.op instr, u)) with
              | true => exact (hwait hwt).elim
              | false => rfl
            obtain ⟨state', step, evs', mem'', hstep⟩ :=
              gridSingleStep_restOp dispatch spaceOf lane mem instr u tail
                hrest' hwait'
            rw [hstep] at h
            cases h
            have hcost := perfOpCost_pos instr
            show gridRestSize tail <
              gridRestSize (((.op instr, u)) :: tail)
            simp only [gridRestSize, gridUntag, perfBodySize]
            omega
      | branch cond thenB elseB =>
          cases hside : perfCondHolds cond lane.state with
          | true =>
              have hstep := gridSingleStep_restBranch dispatch spaceOf lane mem
                cond thenB elseB u tail hside hrest'
              rw [hstep] at h
              cases h
              show gridRestSize
                  ((thenB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail) <
                gridRestSize (((.branch cond thenB elseB, u)) :: tail)
              simp only [gridRestSize, gridUntag_append, gridUntag_map_tag,
                perfBodySize_append, gridUntag, perfBodySize]
              omega
          | false =>
              have hstep := gridSingleStep_restBranchFalse dispatch spaceOf
                lane mem cond thenB elseB u tail hside hrest'
              rw [hstep] at h
              cases h
              show gridRestSize
                  ((elseB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail) <
                gridRestSize (((.branch cond thenB elseB, u)) :: tail)
              simp only [gridRestSize, gridUntag_append, gridUntag_map_tag,
                perfBodySize_append, gridUntag, perfBodySize]
              omega

theorem gridRestSum_setLt (lanes : List GridLane) (i : Nat) (lane' old : GridLane) :
    gridGetLane lanes i = some old → gridRestSize lane'.rest < gridRestSize old.rest →
    gridRestSum (gridSetLane lanes i lane') < gridRestSum lanes := by
  intro hget hlt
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
          simp only [gridGetLane] at hget
          cases hget
          simp only [gridSetLane, gridRestSum]
          omega
      | succ n =>
          simp only [gridGetLane] at hget
          simp only [gridSetLane, gridRestSum]
          have htail := ih n hget
          omega

theorem gridRestSum_map_le (lanes : List GridLane) (f : GridLane → GridLane) :
    (∀ lane ∈ lanes, gridRestSize (f lane).rest ≤ gridRestSize lane.rest) →
    gridRestSum (lanes.map f) ≤ gridRestSum lanes := by
  intro hall
  revert hall
  induction lanes with
  | nil =>
      intro hall
      have hnilmap : ([] : List GridLane).map f = [] := rfl
      rw [hnilmap]
  | cons head tail ih =>
      intro hall
      have hmap : (head :: tail).map f = f head :: (tail.map f) := rfl
      rw [hmap]
      simp only [gridRestSum]
      have hhead : gridRestSize (f head).rest ≤ gridRestSize head.rest :=
        hall head (List.mem_cons.mpr (Or.inl rfl))
      have htail : gridRestSum (tail.map f) ≤ gridRestSum tail :=
        ih (fun lane hm =>
          hall lane (List.mem_cons.mpr (Or.inr hm)))
      omega

theorem gridRestSum_mapLt (lanes : List GridLane) (f : GridLane → GridLane) :
    (∃ lane ∈ lanes, gridRestSize (f lane).rest < gridRestSize lane.rest) →
    (∀ lane ∈ lanes, gridRestSize (f lane).rest ≤ gridRestSize lane.rest) →
    gridRestSum (lanes.map f) < gridRestSum lanes := by
  intro hex hall
  revert hall
  revert hex
  induction lanes with
  | nil =>
      intro hex hall
      obtain ⟨lane, hmem, _⟩ := hex
      exact (List.not_mem_nil hmem).elim
  | cons head tail ih =>
      intro hex hall
      have hmap : (head :: tail).map f = f head :: (tail.map f) := rfl
      rw [hmap]
      simp only [gridRestSum]
      have hhead : gridRestSize (f head).rest ≤ gridRestSize head.rest :=
        hall head (List.mem_cons.mpr (Or.inl rfl))
      rcases hex with ⟨lane, hmem, hlt⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have htail_le : gridRestSum (tail.map f) ≤ gridRestSum tail :=
          gridRestSum_map_le tail f (fun lane hm =>
            hall lane (List.mem_cons.mpr (Or.inr hm)))
        omega
      · have hex' : ∃ lane ∈ tail,
            gridRestSize (f lane).rest < gridRestSize lane.rest :=
          ⟨lane, hmem, hlt⟩
        have hall' : ∀ lane ∈ tail,
            gridRestSize (f lane).rest ≤ gridRestSize lane.rest := by
          intro lane hm
          exact hall lane (List.mem_cons.mpr (Or.inr hm))
        have htail := ih hex' hall'
        omega

theorem gridStep_single_measure {dispatch : AccelDispatchState}
    (spaceOf : Nat → AccelMemClass) {lanes : List GridLane} {i : Nat}
    {lane lane' : GridLane} {mem mem' : Nat → Nat} {ostep : Option PerfStep}
    {evs : List KernelMemEvent}
    (hget : gridGetLane lanes i = some lane)
    (hstep : gridSingleStep dispatch spaceOf lane mem =
      some (lane', ostep, evs, mem')) :
    gridMeasure ⟨gridSetLane lanes i lane', mem'⟩ <
      gridMeasure ⟨lanes, mem⟩ := by
  have hlt := gridSingleStep_sizeLt dispatch spaceOf lane mem lane' ostep evs
    mem' hstep
  have hsum := gridRestSum_setLt lanes i lane' lane hget hlt
  simp only [gridMeasure]
  exact hsum

theorem gridStep_groupBarrier_measure {dispatch : AccelDispatchState}
    (spaceOf : Nat → AccelMemClass) {g : GridState} {grp : Nat}
    {lanes' : List GridLane}
    (hex : ∃ lane ∈ g.lanes, lane.id.group = grp ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true)
    (hall : ∀ lane ∈ g.lanes, lane.id.group = grp →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true))
    (heq : lanes' = g.lanes.map (gridGroupAdvance dispatch grp)) :
    gridMeasure ⟨lanes', g.mem⟩ < gridMeasure g := by
  obtain ⟨lane₀, hmem₀, hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩ := hex
  have hlt₀ : gridRestSize ((gridGroupAdvance dispatch grp) lane₀).rest <
      gridRestSize lane₀.rest := by
    obtain ⟨tail, htail, hsize⟩ :=
      gridGroupAdvance_short dispatch grp lane₀
        ⟨instr₀, hbar₀, hgrp₀, hclus₀⟩
    rw [htail]
    omega
  have hle : ∀ lane ∈ g.lanes,
      gridRestSize ((gridGroupAdvance dispatch grp) lane).rest ≤
        gridRestSize lane.rest := by
    intro lane hm
    exact gridAdvance_group_le dispatch grp lane
  have hsum := gridRestSum_mapLt g.lanes (gridGroupAdvance dispatch grp)
    ⟨lane₀, hmem₀, hlt₀⟩ hle
  rw [heq]
  simp only [gridMeasure]
  exact hsum

theorem gridStep_gridBarrier_measure {dispatch : AccelDispatchState}
    (spaceOf : Nat → AccelMemClass) {g : GridState} {lanes' : List GridLane}
    (hex : ∃ lane ∈ g.lanes, lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isGridBarrier instr = true)
    (hall : ∀ lane ∈ g.lanes,
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isGridBarrier instr = true))
    (heq : lanes' = g.lanes.map (gridDeviceAdvance dispatch)) :
    gridMeasure ⟨lanes', g.mem⟩ < gridMeasure g := by
  obtain ⟨lane₀, hmem₀, hne₀, instr₀, hbar₀, hgrid₀⟩ := hex
  have hlt₀ : gridRestSize ((gridDeviceAdvance dispatch) lane₀).rest <
      gridRestSize lane₀.rest := by
    obtain ⟨tail, htail, hsize⟩ :=
      gridDeviceAdvance_short dispatch lane₀ ⟨instr₀, hbar₀, hgrid₀⟩
    rw [htail]
    omega
  have hle : ∀ lane ∈ g.lanes,
      gridRestSize ((gridDeviceAdvance dispatch) lane).rest ≤
        gridRestSize lane.rest := by
    intro lane hm
    exact gridAdvance_device_le dispatch lane
  have hsum := gridRestSum_mapLt g.lanes (gridDeviceAdvance dispatch)
    ⟨lane₀, hmem₀, hlt₀⟩ hle
  rw [heq]
  simp only [gridMeasure]
  exact hsum

theorem gridStep_measure (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g g' : GridState)
    (lbl : GridStepLabel) (evs : List KernelMemEvent) :
    GridStep dispatch spaceOf g g' lbl evs → gridMeasure g' < gridMeasure g := by
  intro h
  cases h with
  | single hget hstep => exact gridStep_single_measure spaceOf hget hstep
  | branch hget hstep => exact gridStep_single_measure spaceOf hget hstep
  | groupBarrier hex hall heq =>
      exact gridStep_groupBarrier_measure spaceOf hex hall heq
  | gridBarrier hex hall heq =>
      exact gridStep_gridBarrier_measure spaceOf hex hall heq

end Gabbro.Core.Ast.LowLevel.AccelRuns
