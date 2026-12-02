module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamond

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Two single steps on the same lane agree. -/
theorem gridStep_det_single (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i : Nat)
    (laneA laneB laneA' laneB' : GridLane)
    (stepA stepB : PerfStep) (evsA evsB : List KernelMemEvent)
    (memA memB : Nat → Nat)
    (hgetA : gridGetLane lanes i = some laneA)
    (hgetB : gridGetLane lanes i = some laneB)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', some stepA, evsA, memA))
    (hstepB : gridSingleStep dispatch spaceOf laneB mem =
      some (laneB', some stepB, evsB, memB)) :
    laneA' = laneB' ∧ stepA = stepB ∧ evsA = evsB ∧ memA = memB := by
  have hLane : laneA = laneB := by
    cases hgetA.symm.trans hgetB
    rfl
  rw [hLane] at hstepA
  have heq := hstepA.symm.trans hstepB
  cases heq
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Two branch steps on the same lane agree. -/
theorem gridStep_det_branch (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i : Nat)
    (laneA laneB laneA' laneB' : GridLane)
    (evsA evsB : List KernelMemEvent) (memA memB : Nat → Nat)
    (hgetA : gridGetLane lanes i = some laneA)
    (hgetB : gridGetLane lanes i = some laneB)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', none, evsA, memA))
    (hstepB : gridSingleStep dispatch spaceOf laneB mem =
      some (laneB', none, evsB, memB)) :
    laneA' = laneB' ∧ evsA = evsB ∧ memA = memB := by
  have hLane : laneA = laneB := by
    cases hgetA.symm.trans hgetB
    rfl
  rw [hLane] at hstepA
  have heq := hstepA.symm.trans hstepB
  cases heq
  exact ⟨rfl, rfl, rfl⟩

/-- Two group releases of one group agree. -/
theorem gridStep_det_groupBarrier (dispatch : AccelDispatchState)
    (lanes : List GridLane) (mem : Nat → Nat)
    (grp : Nat) (lanesA lanesB : List GridLane) :
    lanesA = lanes.map (gridGroupAdvance dispatch grp) →
    lanesB = lanes.map (gridGroupAdvance dispatch grp) →
    lanesA = lanesB ∧
      groupBarrierEvents lanes grp = groupBarrierEvents lanes grp := by
  intro heqA heqB
  have heq : lanesA = lanesB := by rw [heqA, heqB]
  exact ⟨heq, rfl⟩

/-- Two device releases agree. -/
theorem gridStep_det_gridBarrier (dispatch : AccelDispatchState)
    (lanes : List GridLane) (mem : Nat → Nat)
    (lanesA lanesB : List GridLane) :
    lanesA = lanes.map (gridDeviceAdvance dispatch) →
    lanesB = lanes.map (gridDeviceAdvance dispatch) →
    lanesA = lanesB ∧
      deviceBarrierEvents lanes = deviceBarrierEvents lanes := by
  intro heqA heqB
  have heq : lanesA = lanesB := by rw [heqA, heqB]
  exact ⟨heq, rfl⟩

/-- A waiting head blocks every single step. -/
theorem gridWaitingHead_blocks (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (instr : PerfCellInstruction) (tail : GridRest)
    (hrest : lane.rest = ((.op instr, true) :: tail))
    (hbar : laneBarrierHead ((.op instr, true)) = some instr) :
    gridSingleStep dispatch spaceOf lane mem = none := by
  have hwait : isWaitingHead ((.op instr, true)) = true := by
    simp only [isWaitingHead, hbar, Option.isSome_some]
  have haux : gridSingleStepAux dispatch spaceOf lane.id lane.state
      lane.rest mem = none := by
    rw [hrest]
    exact gridSingleStepAux_waitingNone dispatch spaceOf lane.id
      lane.state instr true tail mem hwait
  exact gridSingleStep_ofNoneAux dispatch spaceOf lane mem haux

/-- A single step and a grid barrier never fire together. -/
theorem gridStep_single_gridBarrier_impossible
    (dispatch : AccelDispatchState) (spaceOf : Nat → AccelMemClass)
    (lanes : List GridLane) (mem : Nat → Nat) (i : Nat)
    (lane : GridLane) (lane' : GridLane) (step : PerfStep)
    (evs : List KernelMemEvent) (mem' : Nat → Nat)
    (hget : gridGetLane lanes i = some lane)
    (hstep : gridSingleStep dispatch spaceOf lane mem =
      some (lane', some step, evs, mem'))
    (hall : ∀ lane ∈ lanes,
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isGridBarrier instr = true)) :
    False := by
  have hmem := gridGetLane_mem lanes i lane hget
  obtain ⟨instr, u, tail, hrest, hwait⟩ :=
    gridSingleStep_some_op dispatch spaceOf lane mem lane' step evs mem'
      hstep
  rcases hall lane hmem with hnil | ⟨instrG, hbarG, hgrid⟩
  · rw [hrest] at hnil
    cases hnil
  · have haux : laneBarrierAux lane.rest = some instrG := hbarG
    rw [hrest] at haux
    have hhead : laneBarrierHead ((.op instr, u)) = some instrG := haux
    have hwaitT : isWaitingHead ((.op instr, u)) = true := by
      simp only [isWaitingHead, hhead, Option.isSome_some]
    rw [hwaitT] at hwait
    cases hwait

/-- A branch step and a grid barrier never fire together. -/
theorem gridStep_branch_gridBarrier_impossible
    (dispatch : AccelDispatchState) (spaceOf : Nat → AccelMemClass)
    (lanes : List GridLane) (mem : Nat → Nat) (i : Nat)
    (lane : GridLane) (lane' : GridLane) (evs : List KernelMemEvent)
    (mem' : Nat → Nat)
    (hget : gridGetLane lanes i = some lane)
    (hstep : gridSingleStep dispatch spaceOf lane mem =
      some (lane', none, evs, mem'))
    (hall : ∀ lane ∈ lanes,
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isGridBarrier instr = true)) :
    False := by
  have hmem := gridGetLane_mem lanes i lane hget
  obtain ⟨cond, thenB, elseB, u, tail, hrest⟩ :=
    gridSingleStep_branch_rest dispatch spaceOf lane mem lane' evs mem' hstep
  rcases hall lane hmem with hnil | ⟨instrG, hbarG, hgrid⟩
  · rw [hrest] at hnil
    cases hnil
  · have haux0 : laneBarrierAux lane.rest = some instrG := hbarG
    rw [hrest] at haux0
    have haux : laneBarrierHead ((.branch cond thenB elseB, u)) =
        some instrG :=
      haux0
    have hnone : laneBarrierHead
        ((.branch cond thenB elseB, u)) = none := rfl
    rw [hnone] at haux
    cases haux

/-- A single step inside the released group contradicts the release. -/
theorem gridStep_single_groupBarrier_impossible
    (dispatch : AccelDispatchState) (spaceOf : Nat → AccelMemClass)
    (lanes : List GridLane) (mem : Nat → Nat) (i grp : Nat)
    (lane : GridLane) (lane' : GridLane) (step : PerfStep)
    (evs : List KernelMemEvent) (mem' : Nat → Nat)
    (hget : gridGetLane lanes i = some lane)
    (hstep : gridSingleStep dispatch spaceOf lane mem =
      some (lane', some step, evs, mem'))
    (hgrp : lane.id.group = grp)
    (hall : ∀ lane ∈ lanes, lane.id.group = grp →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true)) :
    False := by
  have hmem := gridGetLane_mem lanes i lane hget
  obtain ⟨instr, u, tail, hrest, hwait⟩ :=
    gridSingleStep_some_op dispatch spaceOf lane mem lane' step evs mem'
      hstep
  rcases hall lane hmem hgrp with hnil | ⟨instrC, hbarC, hclus⟩
  · rw [hrest] at hnil
    cases hnil
  · have haux : laneBarrierAux lane.rest = some instrC := hbarC
    rw [hrest] at haux
    have hhead : laneBarrierHead ((.op instr, u)) = some instrC := haux
    have hwaitT : isWaitingHead ((.op instr, u)) = true := by
      simp only [isWaitingHead, hhead, Option.isSome_some]
    rw [hwaitT] at hwait
    cases hwait

/-- A branch step inside the released group contradicts the release. -/
theorem gridStep_branch_groupBarrier_impossible
    (dispatch : AccelDispatchState) (spaceOf : Nat → AccelMemClass)
    (lanes : List GridLane) (mem : Nat → Nat) (i grp : Nat)
    (lane : GridLane) (lane' : GridLane) (evs : List KernelMemEvent)
    (mem' : Nat → Nat)
    (hget : gridGetLane lanes i = some lane)
    (hstep : gridSingleStep dispatch spaceOf lane mem =
      some (lane', none, evs, mem'))
    (hgrp : lane.id.group = grp)
    (hall : ∀ lane ∈ lanes, lane.id.group = grp →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true)) :
    False := by
  have hmem := gridGetLane_mem lanes i lane hget
  obtain ⟨cond, thenB, elseB, u, tail, hrest⟩ :=
    gridSingleStep_branch_rest dispatch spaceOf lane mem lane' evs mem' hstep
  rcases hall lane hmem hgrp with hnil | ⟨instrC, hbarC, hclus⟩
  · rw [hrest] at hnil
    cases hnil
  · have haux0 : laneBarrierAux lane.rest = some instrC := hbarC
    rw [hrest] at haux0
    have haux : laneBarrierHead ((.branch cond thenB elseB, u)) =
        some instrC :=
      haux0
    have hnone : laneBarrierHead
        ((.branch cond thenB elseB, u)) = none := rfl
    rw [hnone] at haux
    cases haux

/-- A group release and a device release never fire together. -/
theorem gridStep_groupBarrier_gridBarrier_impossible
    (lanes : List GridLane) (grp : Nat)
    (hex : ∃ lane ∈ lanes, lane.id.group = grp ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true)
    (hall : ∀ lane ∈ lanes,
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isGridBarrier instr = true)) :
    False := by
  obtain ⟨lane, hmem, hgrp, hne, instrC, hbarC, hclus⟩ := hex
  rcases hall lane hmem with hnil | ⟨instrG, hbarG, hgrid⟩
  · exact hne hnil
  · have heq : instrC = instrG := Option.some_inj.mp (hbarC.symm.trans hbarG)
    cases instrC with
    | subgroup a b c d e f =>
        have hfalse : isClusterBarrier (.subgroup a b c d e f) = false := rfl
        rw [hfalse] at hclus
        cases hclus
    | fma a b c d e =>
        have hfalse : isClusterBarrier (.fma a b c d e) = false := rfl
        rw [hfalse] at hclus
        cases hclus
    | asyncCopy k s d t h =>
        have hfalse : isClusterBarrier (.asyncCopy k s d t h) = false := rfl
        rw [hfalse] at hclus
        cases hclus
    | asyncWait t h =>
        have hfalse : isClusterBarrier (.asyncWait t h) = false := rfl
        rw [hfalse] at hclus
        cases hclus
    | cluster op a b c =>
        cases op with
        | barrier =>
            subst heq
            have hfalse : isGridBarrier (.cluster .barrier a b c) = false :=
              rfl
            rw [hfalse] at hgrid
            cases hgrid
        | rank =>
            have hfalse : isClusterBarrier (.cluster .rank a b c) = false :=
              rfl
            rw [hfalse] at hclus
            cases hclus
        | shared =>
            have hfalse : isClusterBarrier (.cluster .shared a b c) = false :=
              rfl
            rw [hfalse] at hclus
            cases hclus
    | gridBarrier h =>
        have hfalse : isClusterBarrier (.gridBarrier h) = false := rfl
        rw [hfalse] at hclus
        cases hclus
    | wgmma f a b c t o h =>
        have hfalse : isClusterBarrier (.wgmma f a b c t o h) = false := rfl
        rw [hfalse] at hclus
        cases hclus
    | warpSplit p c s h =>
        have hfalse : isClusterBarrier (.warpSplit p c s h) = false := rfl
        rw [hfalse] at hclus
        cases hclus


end Gabbro.Core.Ast.LowLevel.AccelRuns
