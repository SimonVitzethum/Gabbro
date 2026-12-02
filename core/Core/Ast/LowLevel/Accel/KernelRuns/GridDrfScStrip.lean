module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondBarrier

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Race freedom is monotone in the event list. -/
theorem gridEventsRaceFree_of_subset (l₁ l₂ : List KernelMemEvent)
    (hsub : ∀ e ∈ l₁, e ∈ l₂) (hfree : gridEventsRaceFree l₂) :
    gridEventsRaceFree l₁ := by
  intro e₁ hm₁ e₂ hm₂
  exact hfree e₁ (hsub e₁ hm₁) e₂ (hsub e₂ hm₂)

/-- Two event lists under one race-free universe join. -/
theorem gridEventsRaceFree_append_of_subset (l₁ l₂ U : List KernelMemEvent)
    (hfree : gridEventsRaceFree U)
    (hsub₁ : ∀ e ∈ l₁, e ∈ U) (hsub₂ : ∀ e ∈ l₂, e ∈ U) :
    gridEventsRaceFree (l₁ ++ l₂) := by
  intro e₁ hm₁ e₂ hm₂
  have hmem₁ : e₁ ∈ U := by
    rcases List.mem_append.mp hm₁ with h | h
    · exact hsub₁ e₁ h
    · exact hsub₂ e₁ h
  have hmem₂ : e₂ ∈ U := by
    rcases List.mem_append.mp hm₂ with h | h
    · exact hsub₁ e₂ h
    · exact hsub₂ e₂ h
  exact hfree e₁ hmem₁ e₂ hmem₂

/-- Clean universe for the induction step: dropping the head event block of
    the run preserves race freedom. -/
theorem gridStrip_clean {A : List KernelMemEvent} {lbl₂ : GridStepLabel}
    {evs₂ : List KernelMemEvent}
    {rest : List (GridStepLabel × List KernelMemEvent)}
    (hclean : gridEventsRaceFree
      (A ++ gridRunEvents ((lbl₂, evs₂) :: rest))) :
    gridEventsRaceFree (A ++ gridRunEvents rest) := by
  refine gridEventsRaceFree_append_of_subset _ _ _ hclean
    (fun e hm => List.mem_append.mpr (Or.inl hm)) ?_
  intro e hm
  show e ∈ A ++ (evs₂ ++ gridRunEvents rest)
  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm)))

/-- The commuted run stays inside the original event set. -/
theorem gridStrip_rSub {A : List KernelMemEvent} {lbl₂ : GridStepLabel}
    {evs₂ : List KernelMemEvent}
    {r' rest : List (GridStepLabel × List KernelMemEvent)}
    (hsub : ∀ e ∈ gridRunEvents r', e ∈ A ++ gridRunEvents rest) :
    ∀ e ∈ gridRunEvents ((lbl₂, evs₂) :: r'),
      e ∈ A ++ gridRunEvents ((lbl₂, evs₂) :: rest) := by
  intro e hm
  have hmL : e ∈ evs₂ ++ gridRunEvents r' := hm
  show e ∈ A ++ (evs₂ ++ gridRunEvents rest)
  rcases List.mem_append.mp hmL with h | h
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))
  · have hm' : e ∈ A ++ gridRunEvents rest := hsub e h
    rcases List.mem_append.mp hm' with hA | hT
    · exact List.mem_append.mpr (Or.inl hA)
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hT)))

/-- The closing steps stay inside the original event set. -/
theorem gridStrip_sSub {A : List KernelMemEvent} {lbl₂ : GridStepLabel}
    {evs₂ : List KernelMemEvent}
    {s' rest : List (GridStepLabel × List KernelMemEvent)}
    (hsub : ∀ e ∈ gridRunEvents s', e ∈ A ++ gridRunEvents rest) :
    ∀ e ∈ gridRunEvents s',
      e ∈ A ++ gridRunEvents ((lbl₂, evs₂) :: rest) := by
  intro e hm
  have hm' : e ∈ A ++ gridRunEvents rest := hsub e hm
  show e ∈ A ++ (evs₂ ++ gridRunEvents rest)
  rcases List.mem_append.mp hm' with hA | hT
  · exact List.mem_append.mpr (Or.inl hA)
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hT)))

/-- A branch step preserves memory. -/
theorem gridSingleStep_branch_mem (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (lane' : GridLane) (mem' : Nat → Nat)
    (h : gridSingleStep dispatch spaceOf lane mem =
      some (lane', none, [], mem')) : mem' = mem := by
  obtain ⟨cond, thenB, elseB, u, tail, hrest⟩ :=
    gridSingleStep_branch_rest dispatch spaceOf lane mem lane' [] mem' h
  cases hside : perfCondHolds cond lane.state with
  | true =>
      have h0 := gridSingleStep_branchTrue_outcome dispatch spaceOf
        lane mem cond thenB elseB u tail hrest hside
      rw [h0] at h
      cases h
      rfl
  | false =>
      have h0 := gridSingleStep_branchFalse_outcome dispatch spaceOf
        lane mem cond thenB elseB u tail hrest hside
      rw [h0] at h
      cases h
      rfl

/-- A single step commutes past a whole run when their joint events are
    race-free: the strip lemma. Both the commuted run and the closing step
    stay inside the original event set. -/
theorem gridStrip (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g m₁ fin : GridState)
    (lbl : GridStepLabel) (evs : List KernelMemEvent)
    (r : List (GridStepLabel × List KernelMemEvent))
    (s : GridStep dispatch spaceOf g m₁ lbl evs)
    (R : GridRun dispatch spaceOf g fin r)
    (hdist : gridIdsDistinct g.lanes)
    (hclean : gridEventsRaceFree (evs ++ gridRunEvents r)) :
    ∃ (fin' : GridState) (r' s' : List (GridStepLabel × List KernelMemEvent)),
      GridRun dispatch spaceOf m₁ fin' r' ∧
      GridRun dispatch spaceOf fin fin' s' ∧
      (∀ e ∈ gridRunEvents r', e ∈ evs ++ gridRunEvents r) ∧
      (∀ e ∈ gridRunEvents s', e ∈ evs ++ gridRunEvents r) := by
  induction R generalizing m₁ lbl evs with
  | done g =>
      refine ⟨m₁, [], [(lbl, evs)], GridRun.done _, ?_, ?_, ?_⟩
      · exact GridRun.step s (GridRun.done _)
      · intro e hm
        simp only [gridRunEvents] at hm
        cases hm
      · intro e hm
        simp only [gridRunEvents, List.append_nil] at hm ⊢
        exact hm
  | @step g mid fin lbl₂ evs₂ rest h₂ htail ih =>
      have hdistMid : gridIdsDistinct mid.lanes :=
        gridStep_preserves_distinct dispatch spaceOf g mid lbl₂ evs₂ hdist
          h₂
      cases s with
      | single =>
          rename_i iA laneA laneA' stepA memA hgetA hstepA
          cases h₂ with
          | single =>
              rename_i iB laneB laneB' stepB memB hgetB hstepB
              by_cases heq : iA = iB
              · subst heq
                have hLane : laneA = laneB := by
                  cases hgetA.symm.trans hgetB
                  rfl
                rw [hLane] at hstepA
                have heqS := hstepA.symm.trans hstepB
                cases heqS
                refine ⟨fin, _, [], htail, GridRun.done fin, ?_, ?_⟩
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  exact List.mem_append.mpr
                    (Or.inr (List.mem_append.mpr (Or.inr hm)))
                · intro e hm
                  simp only [gridRunEvents] at hm
                  cases hm
              · have hid : laneA.id ≠ laneB.id :=
                  hdist iA iB heq laneA laneB hgetA hgetB
                have hcleanD : ∀ eA ∈ evs, ∀ eB ∈ evs₂,
                    ¬ gridConflict eA eB := by
                  intro eA hA eB hB
                  apply hclean eA _ eB _
                  · exact List.mem_append.mpr (Or.inl hA)
                  · simp only [gridRunEvents]
                    exact List.mem_append.mpr
                      (Or.inr (List.mem_append.mpr (Or.inl hB)))
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_op_op dispatch spaceOf g.lanes g.mem iA iB
                    heq laneA laneB laneA' laneB' stepA stepB evs evs₂
                    memA memB hgetA hgetB hstepA hstepB hid hcleanD
                have hsubT : ∀ e ∈ gridRunEvents rest,
                    e ∈ evs ++ gridRunEvents
                      ((.single iB stepB, evs₂) :: rest) := by
                  intro e hm
                  simp only [gridRunEvents]
                  exact List.mem_append.mpr
                    (Or.inr (List.mem_append.mpr (Or.inr hm)))
                have hcleanIH : gridEventsRaceFree
                    (evs ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (evs ++ gridRunEvents
                      ((.single iB stepB, evs₂) :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm)) hsubT
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepA' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepB' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | branch =>
              rename_i iB laneB laneB' memB hgetB hstepB
              by_cases heq : iA = iB
              · subst heq
                have hLane : laneA = laneB := by
                  cases hgetA.symm.trans hgetB
                  rfl
                obtain ⟨instrA, uA, tailA, hrestA, hwaitA⟩ :=
                  gridSingleStep_some_op dispatch spaceOf laneA g.mem
                    laneA' stepA evs memA hstepA
                obtain ⟨condB, thenB, elseB, uB, tailB, hrestB⟩ :=
                  gridSingleStep_branch_rest dispatch spaceOf laneB
                    g.mem laneB' [] memB hstepB
                rw [hLane] at hrestA
                rw [hrestA] at hrestB
                cases hrestB
              · have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_single_branch dispatch spaceOf g.lanes
                    g.mem iA iB heq laneA laneB laneA' laneB' stepA evs
                    [] memA memB hgetA hgetB hstepA hstepB
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepA' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepB' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | groupBarrier =>
              rename_i grp lanes' hex hall heq
              by_cases hgrp : laneA.id.group = grp
              · exact (gridStep_single_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iA grp laneA laneA' stepA evs
                  memA hgetA hstepA hgrp hall).elim
              · have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_single_groupBarrier dispatch spaceOf
                    g.lanes g.mem iA grp laneA laneA' stepA evs memA
                    hgetA hstepA hgrp hex hall
                subst heq
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepA' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepB' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | gridBarrier =>
              rename_i lanes' hex hall heq
              exact (gridStep_single_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iA laneA laneA' stepA evs memA
                hgetA hstepA hall).elim
      | branch =>
          rename_i iA laneA laneA' memA hgetA hstepA
          cases h₂ with
          | single =>
              rename_i iB laneB laneB' stepB memB hgetB hstepB
              by_cases heq : iA = iB
              · subst heq
                have hLane : laneA = laneB := by
                  cases hgetA.symm.trans hgetB
                  rfl
                obtain ⟨condA, thenA, elseA, uA, tailA, hrestA⟩ :=
                  gridSingleStep_branch_rest dispatch spaceOf laneA g.mem
                    laneA' [] memA hstepA
                obtain ⟨instrB, uB, tailB, hrestB, hwaitB⟩ :=
                  gridSingleStep_some_op dispatch spaceOf laneB g.mem
                    laneB' stepB evs₂ memB hstepB
                rw [hLane] at hrestA
                rw [hrestA] at hrestB
                cases hrestB
              · have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_single dispatch spaceOf g.lanes
                    g.mem iA iB heq laneA laneB laneA' laneB' stepB
                    [] evs₂ memA memB hgetA hgetB hstepA hstepB
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepA' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepB' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | branch =>
              rename_i iB laneB laneB' memB hgetB hstepB
              by_cases heq : iA = iB
              · subst heq
                have hLane : laneA = laneB := by
                  cases hgetA.symm.trans hgetB
                  rfl
                rw [hLane] at hstepA
                have heqS := hstepA.symm.trans hstepB
                cases heqS
                refine ⟨fin, _, [], htail, GridRun.done fin, ?_, ?_⟩
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  exact List.mem_append.mpr
                    (Or.inr (List.mem_append.mpr (Or.inr hm)))
                · intro e hm
                  simp only [gridRunEvents] at hm
                  cases hm
              · have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_branch dispatch spaceOf g.lanes
                    g.mem iA iB heq laneA laneB laneA' laneB' [] []
                    memA memB hgetA hgetB hstepA hstepB
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepA' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepB' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | groupBarrier =>
              rename_i grp lanes' hex hall heq
              by_cases hgrp : laneA.id.group = grp
              · exact (gridStep_branch_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iA grp laneA laneA' [] memA
                  hgetA hstepA hgrp hall).elim
              · have hmemA : memA = g.mem :=
                  gridSingleStep_branch_mem dispatch spaceOf laneA g.mem
                    laneA' memA hstepA
                subst hmemA
                have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_groupBarrier dispatch spaceOf
                    g.lanes g.mem iA grp laneA laneA' hgetA hstepA
                    hgrp hex hall
                subst heq
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepA' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepB' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | gridBarrier =>
              rename_i lanes' hex hall heq
              exact (gridStep_branch_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iA laneA laneA' [] memA hgetA
                hstepA hall).elim
      | groupBarrier =>
          rename_i grp lanes' hex hall heq
          cases h₂ with
          | single =>
              rename_i iB laneB laneB' stepB memB hgetB hstepB
              by_cases hgrp : laneB.id.group = grp
              · exact (gridStep_single_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iB grp laneB laneB' stepB evs₂
                  memB hgetB hstepB hgrp hall).elim
              · have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_single_groupBarrier dispatch spaceOf
                    g.lanes g.mem iB grp laneB laneB' stepB evs₂ memB
                    hgetB hstepB hgrp hex hall
                subst heq
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepB' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepA' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | branch =>
              rename_i iB laneB laneB' memB hgetB hstepB
              by_cases hgrp : laneB.id.group = grp
              · exact (gridStep_branch_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iB grp laneB laneB' evs₂ memB
                  hgetB hstepB hgrp hall).elim
              · have hmemB : memB = g.mem :=
                  gridSingleStep_branch_mem dispatch spaceOf laneB g.mem
                    laneB' memB hstepB
                subst hmemB
                have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_groupBarrier dispatch spaceOf
                    g.lanes g.mem iB grp laneB laneB' hgetB hstepB
                    hgrp hex hall
                subst heq
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepB' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepA' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | groupBarrier =>
              rename_i grp₂ lanes₂ hex₂ hall₂ heq₂
              by_cases heq' : grp = grp₂
              · subst heq'
                have hdet := gridStep_det_groupBarrier dispatch g.lanes
                  g.mem grp lanes' lanes₂ heq heq₂
                rw [hdet.1.symm] at htail
                refine ⟨fin, _, [], htail, GridRun.done fin, ?_, ?_⟩
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  exact List.mem_append.mpr
                    (Or.inr (List.mem_append.mpr (Or.inr hm)))
                · intro e hm
                  simp only [gridRunEvents] at hm
                  cases hm
              · have hcleanIH := gridStrip_clean hclean
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_groupBarrier_groupBarrier dispatch spaceOf
                    g.lanes g.mem grp grp₂ heq' hex hall hex₂ hall₂
                subst heq₂
                subst heq
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ hstepA' hdistMid hcleanIH
                exact ⟨fin', _, _, GridRun.step hstepB' hR', hS',
                  gridStrip_rSub hsubR', gridStrip_sSub hsubS'⟩
          | gridBarrier =>
              rename_i lanes₂ hex₂ hall₂ heq₂
              exact (gridStep_groupBarrier_gridBarrier_impossible g.lanes
                grp hex hall₂).elim
      | gridBarrier =>
          rename_i lanes' hex hall heq
          cases h₂ with
          | single =>
              rename_i iB laneB laneB' stepB memB hgetB hstepB
              exact (gridStep_single_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iB laneB laneB' stepB evs₂ memB
                hgetB hstepB hall).elim
          | branch =>
              rename_i iB laneB laneB' memB hgetB hstepB
              exact (gridStep_branch_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iB laneB laneB' evs₂ memB hgetB
                hstepB hall).elim
          | groupBarrier =>
              rename_i grp₂ lanes₂ hex₂ hall₂ heq₂
              exact (gridStep_groupBarrier_gridBarrier_impossible g.lanes
                grp₂ hex₂ hall).elim
          | gridBarrier =>
              rename_i lanes₂ hex₂ hall₂ heq₂
              have hdet := gridStep_det_gridBarrier dispatch g.lanes
                g.mem lanes' lanes₂ heq heq₂
              rw [hdet.1.symm] at htail
              refine ⟨fin, _, [], htail, GridRun.done fin, ?_, ?_⟩
              · intro e hm
                simp only [gridRunEvents] at hm ⊢
                exact List.mem_append.mpr
                  (Or.inr (List.mem_append.mpr (Or.inr hm)))
              · intro e hm
                simp only [gridRunEvents] at hm
                cases hm

end Gabbro.Core.Ast.LowLevel.AccelRuns
