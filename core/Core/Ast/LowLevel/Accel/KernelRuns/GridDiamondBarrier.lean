module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondBranch

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- A member of a written list is the new lane or an old member. -/
theorem gridSetLane_mem (lanes : List GridLane) (i : Nat) (x : GridLane)
    (a : GridLane) :
    a ∈ gridSetLane lanes i x → a = x ∨ a ∈ lanes := by
  intro h
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero =>
          simp only [gridSetLane] at h
          cases h
      | succ n =>
          simp only [gridSetLane] at h
          cases h
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [gridSetLane] at h
          simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons.mpr (Or.inr h))
      | succ n =>
          simp only [gridSetLane] at h
          simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · rcases ih n h with rfl | hm
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mpr (Or.inr hm))

/-- A member of the old list different from the replaced lane survives. -/
theorem gridSetLane_mem_of_ne (lanes : List GridLane) (i : Nat)
    (old x : GridLane) {a : GridLane}
    (hget : gridGetLane lanes i = some old)
    (hmem : a ∈ lanes) (hne : a ≠ old) :
    a ∈ gridSetLane lanes i x := by
  induction lanes generalizing i with
  | nil =>
      cases hmem
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [gridGetLane] at hget
          cases hget
          simp only [gridSetLane, List.mem_cons] at hmem ⊢
          rcases hmem with rfl | hmem
          · exact (hne rfl).elim
          · exact Or.inr hmem
      | succ n =>
          simp only [gridGetLane] at hget
          simp only [gridSetLane, List.mem_cons] at hmem ⊢
          rcases hmem with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (ih n hget hmem)

/-- The marker events of a group release ignore lanes of other groups,
    even after those advanced past their own barrier. -/
theorem groupBarrierEvents_map_adv (lanes : List GridLane)
    (grp₁ grp₂ : Nat) (hne : grp₁ ≠ grp₂)
    (dispatch : AccelDispatchState) :
    groupBarrierEvents (lanes.map (gridGroupAdvance dispatch grp₂)) grp₁ =
      groupBarrierEvents lanes grp₁ := by
  induction lanes with
  | nil => rfl
  | cons head tail ih =>
      have hid : (gridGroupAdvance dispatch grp₂ head).id = head.id :=
        gridGroupAdvance_id dispatch grp₂ head
      have hgid : (gridGroupAdvance dispatch grp₂ head).id.group =
          head.id.group := by
        rw [hid]
      have hmap : (head :: tail).map (gridGroupAdvance dispatch grp₂) =
          gridGroupAdvance dispatch grp₂ head ::
            tail.map (gridGroupAdvance dispatch grp₂) := rfl
      rw [hmap]
      by_cases hgrp : head.id.group = grp₁
      · have hout : head.id.group ≠ grp₂ := fun heq => hne (hgrp.symm.trans heq)
        have hadv : gridGroupAdvance dispatch grp₂ head = head :=
          gridGroupAdvance_outside dispatch grp₂ head hout
        rw [hadv]
        by_cases hb : laneBarrierAux head.rest ≠ none
        · have hcond : head.id.group = grp₁ ∧
              laneBarrierAux head.rest ≠ none := ⟨hgrp, hb⟩
          simp only [groupBarrierEvents, if_pos hcond, ih]
        · have hneg : ¬ (head.id.group = grp₁ ∧
              laneBarrierAux head.rest ≠ none) := fun hc => hb hc.2
          simp only [groupBarrierEvents, if_neg hneg, ih]
      · have hcondL : ¬ ((gridGroupAdvance dispatch grp₂ head).id.group =
          grp₁ ∧
          laneBarrierAux (gridGroupAdvance dispatch grp₂ head).rest ≠
            none) := by
          intro hc
          rw [hgid] at hc
          exact hgrp hc.1
        have hcondR : ¬ (head.id.group = grp₁ ∧
            laneBarrierAux head.rest ≠ none) := fun hc => hgrp hc.1
        simp only [groupBarrierEvents, if_neg hcondL, if_neg hcondR, ih]

/-- Group advances for different groups commute lane by lane. -/
theorem gridGroupAdvance_comm_lane (dispatch : AccelDispatchState)
    (grp₁ grp₂ : Nat) (hne : grp₁ ≠ grp₂) (lane : GridLane) :
    gridGroupAdvance dispatch grp₁ (gridGroupAdvance dispatch grp₂ lane) =
      gridGroupAdvance dispatch grp₂
        (gridGroupAdvance dispatch grp₁ lane) := by
  by_cases h1 : lane.id.group = grp₁
  · have hout2 : lane.id.group ≠ grp₂ :=
      fun heq => hne (h1.symm.trans heq)
    have e2 : gridGroupAdvance dispatch grp₂ lane = lane :=
      gridGroupAdvance_outside dispatch grp₂ lane hout2
    rw [e2]
    have hid1 : (gridGroupAdvance dispatch grp₁ lane).id.group =
        lane.id.group := by
      rw [gridGroupAdvance_id]
    have e1 : gridGroupAdvance dispatch grp₂
        (gridGroupAdvance dispatch grp₁ lane) =
        gridGroupAdvance dispatch grp₁ lane := by
      refine gridGroupAdvance_outside dispatch grp₂ _ ?_
      rw [hid1]
      exact hout2
    rw [e1]
  · by_cases h2 : lane.id.group = grp₂
    · have e1 : gridGroupAdvance dispatch grp₁ lane = lane :=
        gridGroupAdvance_outside dispatch grp₁ lane h1
      rw [e1]
      have hid2 : (gridGroupAdvance dispatch grp₂ lane).id.group =
          lane.id.group := by
        rw [gridGroupAdvance_id]
      have e2 : gridGroupAdvance dispatch grp₁
          (gridGroupAdvance dispatch grp₂ lane) =
          gridGroupAdvance dispatch grp₂ lane := by
        refine gridGroupAdvance_outside dispatch grp₁ _ ?_
        rw [hid2]
        exact h1
      rw [e2]
    · have e1 : gridGroupAdvance dispatch grp₁ lane = lane :=
        gridGroupAdvance_outside dispatch grp₁ lane h1
      have e2 : gridGroupAdvance dispatch grp₂ lane = lane :=
        gridGroupAdvance_outside dispatch grp₂ lane h2
      simp only [e1, e2]

/-- Group advances for different groups commute over the lane list. -/
theorem gridGroupAdvance_map_comm (lanes : List GridLane)
    (dispatch : AccelDispatchState) (grp₁ grp₂ : Nat)
    (hne : grp₁ ≠ grp₂) :
    (lanes.map (gridGroupAdvance dispatch grp₂)).map
        (gridGroupAdvance dispatch grp₁) =
      (lanes.map (gridGroupAdvance dispatch grp₁)).map
        (gridGroupAdvance dispatch grp₂) := by
  induction lanes with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons]
      rw [gridGroupAdvance_comm_lane dispatch grp₁ grp₂ hne head, ih]

/-- A single step outside the released group commutes with the release:
    the barrier markers are unchanged and the lane updates commute. -/
theorem gridDiamond_single_groupBarrier (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i grp : Nat)
    (laneA laneA' : GridLane) (stepA : PerfStep)
    (evsA : List KernelMemEvent) (memA : Nat → Nat)
    (hgetA : gridGetLane lanes i = some laneA)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', some stepA, evsA, memA))
    (hout : laneA.id.group ≠ grp)
    (hex : ∃ lane ∈ lanes, lane.id.group = grp ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true)
    (hall : ∀ lane ∈ lanes, lane.id.group = grp →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true)) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', memA⟩ mid
        (.groupBarrier grp) (groupBarrierEvents lanes grp) ∧
      GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp), mem⟩ mid
        (.single i stepA) evsA := by
  have hidA : laneA'.id = laneA.id :=
    gridSingleStep_id dispatch spaceOf laneA mem laneA' (some stepA) evsA
      memA hstepA
  have houtA : laneA'.id.group ≠ grp := by
    rw [hidA]
    exact hout
  have hadvA : gridGroupAdvance dispatch grp laneA' = laneA' :=
    gridGroupAdvance_outside dispatch grp laneA' houtA
  have hadvAl : gridGroupAdvance dispatch grp laneA = laneA :=
    gridGroupAdvance_outside dispatch grp laneA hout
  have hmark : groupBarrierEvents (gridSetLane lanes i laneA') grp =
      groupBarrierEvents lanes grp :=
    groupBarrierEvents_setLane_outside lanes i grp laneA laneA' hgetA hout
      houtA
  obtain ⟨lane₀, hmem₀, hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩ := hex
  have hne₀A : lane₀ ≠ laneA := by
    intro heq₀
    rw [heq₀] at hgrp₀
    exact hout hgrp₀
  have hmem₀' : lane₀ ∈ gridSetLane lanes i laneA' :=
    gridSetLane_mem_of_ne lanes i laneA laneA' hgetA hmem₀
      (fun heq => hne₀A heq)
  have hex' : ∃ lane ∈ gridSetLane lanes i laneA', lane.id.group = grp ∧
      lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true :=
    ⟨lane₀, hmem₀', hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩
  have hall' : ∀ lane ∈ gridSetLane lanes i laneA', lane.id.group = grp →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true) := by
    intro lane hm hgrp
    rcases gridSetLane_mem lanes i laneA' lane hm with hLane | hmOld
    · rw [hLane] at hgrp
      exact (houtA hgrp).elim
    · exact hall lane hmOld hgrp
  refine ⟨⟨(gridSetLane lanes i laneA').map
      (gridGroupAdvance dispatch grp), memA⟩, ?_, ?_⟩
  · have hs1 : GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', memA⟩
        ⟨(gridSetLane lanes i laneA').map (gridGroupAdvance dispatch grp),
          memA⟩
        (.groupBarrier grp) (groupBarrierEvents (gridSetLane lanes i laneA') grp) :=
      GridStep.groupBarrier hex' hall' rfl
    rw [hmark] at hs1
    exact hs1
  · have hgetA' : gridGetLane (lanes.map (gridGroupAdvance dispatch grp)) i =
        some laneA := by
      rw [gridGetLane_map, hgetA, Option.map_some, hadvAl]
    have s2 : GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp), mem⟩
        ⟨gridSetLane (lanes.map (gridGroupAdvance dispatch grp)) i laneA',
          memA⟩
        (.single i stepA) evsA :=
      GridStep.single hgetA' hstepA
    have hadvA' : laneA' = gridGroupAdvance dispatch grp laneA' :=
      hadvA.symm
    rw [hadvA'] at s2
    rw [gridSetLane_map] at s2
    exact s2

/-- A branch step outside the released group commutes with the release. -/
theorem gridDiamond_branch_groupBarrier (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i grp : Nat)
    (laneA laneA' : GridLane)
    (hgetA : gridGetLane lanes i = some laneA)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', none, [], mem))
    (hout : laneA.id.group ≠ grp)
    (hex : ∃ lane ∈ lanes, lane.id.group = grp ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true)
    (hall : ∀ lane ∈ lanes, lane.id.group = grp →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true)) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', mem⟩ mid
        (.groupBarrier grp) (groupBarrierEvents lanes grp) ∧
      GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp), mem⟩ mid
        (.branchStep i) [] := by
  have hidA : laneA'.id = laneA.id :=
    gridSingleStep_id dispatch spaceOf laneA mem laneA' none [] mem hstepA
  have houtA : laneA'.id.group ≠ grp := by
    rw [hidA]
    exact hout
  have hadvAl : gridGroupAdvance dispatch grp laneA = laneA :=
    gridGroupAdvance_outside dispatch grp laneA hout
  have hmark : groupBarrierEvents (gridSetLane lanes i laneA') grp =
      groupBarrierEvents lanes grp :=
    groupBarrierEvents_setLane_outside lanes i grp laneA laneA' hgetA hout
      houtA
  obtain ⟨lane₀, hmem₀, hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩ := hex
  have hne₀A : lane₀ ≠ laneA := by
    intro heq₀
    rw [heq₀] at hgrp₀
    exact hout hgrp₀
  have hmem₀' : lane₀ ∈ gridSetLane lanes i laneA' :=
    gridSetLane_mem_of_ne lanes i laneA laneA' hgetA hmem₀
      (fun heq => hne₀A heq)
  have hex' : ∃ lane ∈ gridSetLane lanes i laneA', lane.id.group = grp ∧
      lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true :=
    ⟨lane₀, hmem₀', hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩
  have hall' : ∀ lane ∈ gridSetLane lanes i laneA', lane.id.group = grp →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true) := by
    intro lane hm hgrp
    rcases gridSetLane_mem lanes i laneA' lane hm with hLane | hmOld
    · rw [hLane] at hgrp
      exact (houtA hgrp).elim
    · exact hall lane hmOld hgrp
  refine ⟨⟨(gridSetLane lanes i laneA').map
      (gridGroupAdvance dispatch grp), mem⟩, ?_, ?_⟩
  · have hs1 : GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', mem⟩
        ⟨(gridSetLane lanes i laneA').map (gridGroupAdvance dispatch grp),
          mem⟩
        (.groupBarrier grp) (groupBarrierEvents (gridSetLane lanes i laneA') grp) :=
      GridStep.groupBarrier hex' hall' rfl
    rw [hmark] at hs1
    exact hs1
  · have hgetA' : gridGetLane (lanes.map (gridGroupAdvance dispatch grp)) i =
        some laneA := by
      rw [gridGetLane_map, hgetA, Option.map_some, hadvAl]
    have s2 : GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp), mem⟩
        ⟨gridSetLane (lanes.map (gridGroupAdvance dispatch grp)) i laneA',
          mem⟩
        (.branchStep i) [] :=
      GridStep.branch hgetA' hstepA
    have hadvA' : laneA' = gridGroupAdvance dispatch grp laneA' :=
      (gridGroupAdvance_outside dispatch grp laneA' houtA).symm
    rw [hadvA'] at s2
    rw [gridSetLane_map] at s2
    exact s2

/-- Two group releases of different groups commute. -/
theorem gridDiamond_groupBarrier_groupBarrier (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (grp₁ grp₂ : Nat) (hne : grp₁ ≠ grp₂)
    (hex₁ : ∃ lane ∈ lanes, lane.id.group = grp₁ ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true)
    (hall₁ : ∀ lane ∈ lanes, lane.id.group = grp₁ →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true))
    (hex₂ : ∃ lane ∈ lanes, lane.id.group = grp₂ ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true)
    (hall₂ : ∀ lane ∈ lanes, lane.id.group = grp₂ →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true)) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp₁), mem⟩ mid
        (.groupBarrier grp₂) (groupBarrierEvents lanes grp₂) ∧
      GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp₂), mem⟩ mid
        (.groupBarrier grp₁) (groupBarrierEvents lanes grp₁) := by
  have hgrp₁₂ : grp₁ ≠ grp₂ := hne
  have hgrp₂₁ : grp₂ ≠ grp₁ := fun heq => hne heq.symm
  have hex₁' : ∃ lane ∈ lanes.map (gridGroupAdvance dispatch grp₂),
      lane.id.group = grp₁ ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true := by
    obtain ⟨lane₀, hmem₀, hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩ := hex₁
    have hout : lane₀.id.group ≠ grp₂ := fun heq => hne (hgrp₀.symm.trans heq)
    have hadv : gridGroupAdvance dispatch grp₂ lane₀ = lane₀ :=
      gridGroupAdvance_outside dispatch grp₂ lane₀ hout
    have hmem : gridGroupAdvance dispatch grp₂ lane₀ ∈
        lanes.map (gridGroupAdvance dispatch grp₂) :=
      List.mem_map.mpr ⟨lane₀, hmem₀, rfl⟩
    rw [hadv] at hmem
    exact ⟨lane₀, hmem, hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩
  have hex₂' : ∃ lane ∈ lanes.map (gridGroupAdvance dispatch grp₁),
      lane.id.group = grp₂ ∧ lane.rest ≠ [] ∧
      ∃ instr, laneBarrierInstr lane = some instr ∧
        isClusterBarrier instr = true := by
    obtain ⟨lane₀, hmem₀, hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩ := hex₂
    have hout : lane₀.id.group ≠ grp₁ := fun heq => hne (heq.symm.trans hgrp₀)
    have hadv : gridGroupAdvance dispatch grp₁ lane₀ = lane₀ :=
      gridGroupAdvance_outside dispatch grp₁ lane₀ hout
    have hmem : gridGroupAdvance dispatch grp₁ lane₀ ∈
        lanes.map (gridGroupAdvance dispatch grp₁) :=
      List.mem_map.mpr ⟨lane₀, hmem₀, rfl⟩
    rw [hadv] at hmem
    exact ⟨lane₀, hmem, hgrp₀, hne₀, instr₀, hbar₀, hclus₀⟩
  have hall₁' : ∀ lane ∈ lanes.map (gridGroupAdvance dispatch grp₂),
      lane.id.group = grp₁ →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true) := by
    intro lane hm hgrp
    obtain ⟨l₀, hm₀, rfl⟩ := List.mem_map.mp hm
    have hgrp₀ : l₀.id.group = grp₁ := by
      have hid := gridGroupAdvance_id dispatch grp₂ l₀
      rw [hid] at hgrp
      exact hgrp
    have hout : l₀.id.group ≠ grp₂ :=
      fun heq => hne (hgrp₀.symm.trans heq)
    have hadv : gridGroupAdvance dispatch grp₂ l₀ = l₀ :=
      gridGroupAdvance_outside dispatch grp₂ l₀ hout
    rw [hadv]
    rcases hall₁ l₀ hm₀ hgrp₀ with hnil | hex
    · exact Or.inl hnil
    · obtain ⟨instr, hbar, hclus⟩ := hex
      exact Or.inr ⟨instr, hbar, hclus⟩
  have hall₂' : ∀ lane ∈ lanes.map (gridGroupAdvance dispatch grp₁),
      lane.id.group = grp₂ →
      lane.rest = [] ∨
        (∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true) := by
    intro lane hm hgrp
    obtain ⟨l₀, hm₀, rfl⟩ := List.mem_map.mp hm
    have hgrp₀ : l₀.id.group = grp₂ := by
      have hid := gridGroupAdvance_id dispatch grp₁ l₀
      rw [hid] at hgrp
      exact hgrp
    have hout : l₀.id.group ≠ grp₁ :=
      fun heq => hne (heq.symm.trans hgrp₀)
    have hadv : gridGroupAdvance dispatch grp₁ l₀ = l₀ :=
      gridGroupAdvance_outside dispatch grp₁ l₀ hout
    rw [hadv]
    rcases hall₂ l₀ hm₀ hgrp₀ with hnil | hex
    · exact Or.inl hnil
    · obtain ⟨instr, hbar, hclus⟩ := hex
      exact Or.inr ⟨instr, hbar, hclus⟩
  have hmark₂ : groupBarrierEvents
      (lanes.map (gridGroupAdvance dispatch grp₁)) grp₂ =
      groupBarrierEvents lanes grp₂ :=
    groupBarrierEvents_map_adv lanes grp₂ grp₁ hgrp₂₁ dispatch
  have hmark₁ : groupBarrierEvents
      (lanes.map (gridGroupAdvance dispatch grp₂)) grp₁ =
      groupBarrierEvents lanes grp₁ :=
    groupBarrierEvents_map_adv lanes grp₁ grp₂ hgrp₁₂ dispatch
  refine ⟨⟨((lanes.map (gridGroupAdvance dispatch grp₁)).map
      (gridGroupAdvance dispatch grp₂)), mem⟩, ?_, ?_⟩
  · have hs1 : GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp₁), mem⟩
        ⟨(lanes.map (gridGroupAdvance dispatch grp₁)).map
          (gridGroupAdvance dispatch grp₂), mem⟩
        (.groupBarrier grp₂)
        (groupBarrierEvents (lanes.map (gridGroupAdvance dispatch grp₁))
          grp₂) :=
      GridStep.groupBarrier hex₂' hall₂' rfl
    rw [hmark₂] at hs1
    exact hs1
  · have hs2 : GridStep dispatch spaceOf
        ⟨lanes.map (gridGroupAdvance dispatch grp₂), mem⟩
        ⟨(lanes.map (gridGroupAdvance dispatch grp₂)).map
          (gridGroupAdvance dispatch grp₁), mem⟩
        (.groupBarrier grp₁)
        (groupBarrierEvents (lanes.map (gridGroupAdvance dispatch grp₂))
          grp₁) :=
      GridStep.groupBarrier hex₁' hall₁' rfl
    rw [hmark₁] at hs2
    have hcomm := gridGroupAdvance_map_comm lanes dispatch grp₁ grp₂ hne
    rw [hcomm] at hs2
    exact hs2

end Gabbro.Core.Ast.LowLevel.AccelRuns
