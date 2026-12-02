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

/-- Two event lists over one race-free universe join. -/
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
  induction R generalizing m₁ lbl evs s with
  | done g =>
      refine ⟨m₁, [], [(lbl, evs)], GridRun.done _, ?_, ?_, ?_⟩
      · exact GridRun.step s (GridRun.done _)
      · intro e hm
        simp only [gridRunEvents] at hm
        cases hm
      · intro e hm
        simp only [gridRunEvents, List.append_nil] at hm ⊢
        exact hm
  | @step g mid fin lbl₂ evs₂ rest h₂ htail _ ih =>
      have hdistMid : gridIdsDistinct mid.lanes :=
        gridStep_preserves_distinct dispatch spaceOf g mid lbl₂ evs₂ hdist
          h₂
      cases s with
      | @single iA laneA laneA' stepA evsA memA hgetA hstepA =>
          cases h₂ with
          | @single iB laneB laneB' stepB evsB memB hgetB hstepB =>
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
                have hcleanD : ∀ eA ∈ evsA, ∀ eB ∈ evsB,
                    ¬ gridConflict eA eB := by
                  intro eA hA eB hB
                  apply hclean eA _ eB _
                  · exact List.mem_append.mpr (Or.inl hA)
                  · simp only [gridRunEvents]
                    exact List.mem_append.mpr
                      (Or.inr (List.mem_append.mpr (Or.inl hB)))
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_op_op dispatch spaceOf g.lanes g.mem iA iB
                    heq laneA laneB laneA' laneB' stepA stepB evsA evsB
                    memA memB hgetA hgetB hstepA hstepB hid hcleanD
                have hsubT : ∀ e ∈ gridRunEvents rest,
                    e ∈ evsA ++ gridRunEvents
                      ((.single iB stepB, evsB) :: rest) := by
                  intro e hm
                  simp only [gridRunEvents]
                  exact List.mem_append.mpr
                    (Or.inr (List.mem_append.mpr (Or.inr hm)))
                have hcleanIH : gridEventsRaceFree
                    (evsA ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (evsA ++ gridRunEvents
                      ((.single iB stepB, evsB) :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm)) hsubT
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepA' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepB' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact List.mem_append.mpr (Or.inr
                      (List.mem_append.mpr (Or.inl h)))
                  · have hm' := hsubR' e h
                    simp only [gridRunEvents] at hm' ⊢
                    rcases List.mem_append.mp hm' with hA | hT
                    · exact List.mem_append.mpr (Or.inl hA)
                    · exact List.mem_append.mpr (Or.inr hT)
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm' ⊢
                  rcases List.mem_append.mp hm' with hA | hT
                  · exact List.mem_append.mpr (Or.inl hA)
                  · exact List.mem_append.mpr (Or.inr hT)
          | @branch iB laneB laneB' memB hgetB hstepB =>
              by_cases heq : iA = iB
              · subst heq
                have hLane : laneA = laneB := by
                  cases hgetA.symm.trans hgetB
                  rfl
                obtain ⟨instrA, uA, tailA, hrestA, hwaitA⟩ :=
                  gridSingleStep_some_op dispatch spaceOf laneA g.mem
                    laneA' stepA evsA memA hstepA
                obtain ⟨condB, thenB, elseB, uB, tailB, hrestB⟩ :=
                  gridSingleStep_branch_rest dispatch spaceOf laneB
                    g.mem laneB' evsB memB hstepB
                rw [hLane] at hrestA
                rw [hrestA] at hrestB
                cases hrestB
              · have hcleanIH : gridEventsRaceFree
                    (evsA ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (evsA ++ gridRunEvents
                      ((.branchStep iB, evsB) :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm))
                    (by intro e hm
                        simp only [gridRunEvents]
                        exact List.mem_append.mpr (Or.inr
                          (List.mem_append.mpr (Or.inr hm))))
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_single_branch dispatch spaceOf g.lanes g.mem
                    iA iB heq laneA laneB laneA' laneB' stepA evsA evsB
                    memA memB hgetA hstepB
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepA' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepB' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact List.mem_append.mpr (Or.inr
                      (List.mem_append.mpr (Or.inl h)))
                  · have hm' := hsubR' e h
                    simp only [gridRunEvents] at hm' ⊢
                    rcases List.mem_append.mp hm' with hA | hT
                    · exact List.mem_append.mpr (Or.inl hA)
                    · exact List.mem_append.mpr (Or.inr hT)
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm' ⊢
                  rcases List.mem_append.mp hm' with hA | hT
                  · exact List.mem_append.mpr (Or.inl hA)
                  · exact List.mem_append.mpr (Or.inr hT)
          | @groupBarrier grp lanes' hex hall heq =>
              by_cases hgrp : laneA.id.group = grp
              · exact (gridStep_single_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iA grp laneA laneA' stepA evsA
                  memA hgetA hstepA hgrp hall).elim
              · have hcleanIH : gridEventsRaceFree
                    (evsA ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (evsA ++ gridRunEvents
                      ((.groupBarrier grp,
                        groupBarrierEvents g.lanes grp) :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm))
                    (by intro e hm
                        simp only [gridRunEvents]
                        exact List.mem_append.mpr (Or.inr
                          (List.mem_append.mpr (Or.inr hm))))
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_single_groupBarrier dispatch spaceOf
                    g.lanes g.mem iA grp laneA laneA' stepA evsA memA
                    hgetA hstepA hgrp hex hall
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepA' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepB' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact List.mem_append.mpr (Or.inr
                      (List.mem_append.mpr (Or.inl h)))
                  · have hm' := hsubR' e h
                    simp only [gridRunEvents] at hm' ⊢
                    rcases List.mem_append.mp hm' with hA | hT
                    · exact List.mem_append.mpr (Or.inl hA)
                    · exact List.mem_append.mpr (Or.inr hT)
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm' ⊢
                  rcases List.mem_append.mp hm' with hA | hT
                  · exact List.mem_append.mpr (Or.inl hA)
                  · exact List.mem_append.mpr (Or.inr hT)
          | @gridBarrier lanes' hex hall heq =>
              exact (gridStep_single_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iA laneA laneA' stepA evsA memA
                hgetA hstepA hall).elim
      | @branch iA laneA laneA' memA hgetA hstepA =>
          cases h₂ with
          | @single iB laneB laneB' stepB evsB memB hgetB hstepB =>
              by_cases heq : iA = iB
              · subst heq
                have hLane : laneA = laneB := by
                  cases hgetA.symm.trans hgetB
                  rfl
                obtain ⟨condA, thenA, elseA, uA, tailA, hrestA⟩ :=
                  gridSingleStep_branch_rest dispatch spaceOf laneA g.mem
                    laneA' evsA memA hstepA
                obtain ⟨instrB, uB, tailB, hrestB, hwaitB⟩ :=
                  gridSingleStep_some_op dispatch spaceOf laneB g.mem
                    laneB' stepB evsB memB hstepB
                rw [hLane] at hrestA
                rw [hrestA] at hrestB
                cases hrestB
              · have hcleanIH : gridEventsRaceFree
                    (evsA ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (evsA ++ gridRunEvents
                      ((.single iB stepB, evsB) :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm))
                    (by intro e hm
                        simp only [gridRunEvents]
                        exact List.mem_append.mpr (Or.inr
                          (List.mem_append.mpr (Or.inr hm))))
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_single dispatch spaceOf g.lanes g.mem
                    iA iB heq laneA laneB laneA' laneB' stepB evsA evsB
                    memA memB hgetA hstepB
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepA' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepB' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact List.mem_append.mpr (Or.inr
                      (List.mem_append.mpr (Or.inl h)))
                  · have hm' := hsubR' e h
                    simp only [gridRunEvents] at hm' ⊢
                    rcases List.mem_append.mp hm' with hA | hT
                    · exact List.mem_append.mpr (Or.inl hA)
                    · exact List.mem_append.mpr (Or.inr hT)
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm' ⊢
                  rcases List.mem_append.mp hm' with hA | hT
                  · exact List.mem_append.mpr (Or.inl hA)
                  · exact List.mem_append.mpr (Or.inr hT)
          | @branch iB laneB laneB' memB hgetB hstepB =>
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
              · obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_branch dispatch spaceOf g.lanes g.mem
                    iA iB heq laneA laneB laneA' laneB' evsA evsB memA
                    memB hgetA hgetB hstepA hstepB
                have hcleanIH : gridEventsRaceFree
                    (evsA ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (evsA ++ gridRunEvents
                      ((.branchStep iB, evsB) :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm))
                    (by intro e hm
                        simp only [gridRunEvents]
                        exact List.mem_append.mpr (Or.inr
                          (List.mem_append.mpr (Or.inr hm))))
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepA' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepB' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact List.mem_append.mpr (Or.inr
                      (List.mem_append.mpr (Or.inl h)))
                  · have hm' := hsubR' e h
                    simp only [gridRunEvents] at hm' ⊢
                    rcases List.mem_append.mp hm' with hA | hT
                    · exact List.mem_append.mpr (Or.inl hA)
                    · exact List.mem_append.mpr (Or.inr hT)
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm' ⊢
                  rcases List.mem_append.mp hm' with hA | hT
                  · exact List.mem_append.mpr (Or.inl hA)
                  · exact List.mem_append.mpr (Or.inr hT)
          | @groupBarrier grp lanes' hex hall heq =>
              by_cases hgrp : laneA.id.group = grp
              · exact (gridStep_branch_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iA grp laneA laneA' evsA memA
                  hgetA hstepA hgrp hall).elim
              · obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_groupBarrier dispatch spaceOf
                    g.lanes g.mem iA grp laneA laneA' evsA memA hgetA
                    hstepA hgrp hex hall
                have hcleanIH : gridEventsRaceFree
                    (evsA ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (evsA ++ gridRunEvents
                      ((.groupBarrier grp,
                        groupBarrierEvents g.lanes grp) :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm))
                    (by intro e hm
                        simp only [gridRunEvents]
                        exact List.mem_append.mpr (Or.inr
                          (List.mem_append.mpr (Or.inr hm))))
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepA' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepB' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact List.mem_append.mpr (Or.inr
                      (List.mem_append.mpr (Or.inl h)))
                  · have hm' := hsubR' e h
                    simp only [gridRunEvents] at hm' ⊢
                    rcases List.mem_append.mp hm' with hA | hT
                    · exact List.mem_append.mpr (Or.inl hA)
                    · exact List.mem_append.mpr (Or.inr hT)
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm' ⊢
                  rcases List.mem_append.mp hm' with hA | hT
                  · exact List.mem_append.mpr (Or.inl hA)
                  · exact List.mem_append.mpr (Or.inr hT)
          | @gridBarrier lanes' hex hall heq =>
              exact (gridStep_branch_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iA laneA laneA' evsA memA hgetA
                hstepA hall).elim
      | @groupBarrier grp lanes' hex hall heq =>
          cases h₂ with
          | @single iB laneB laneB' stepB evsB memB hgetB hstepB =>
              by_cases hgrp : laneB.id.group = grp
              · exact (gridStep_single_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iB grp laneB laneB' stepB evsB
                  memB hgetB hstepB hgrp hall).elim
              · have hcleanIH : gridEventsRaceFree
                    (groupBarrierEvents g.lanes grp ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (groupBarrierEvents g.lanes grp ++ gridRunEvents rest)
                    hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm))
                    (by intro e hm
                        simp only [gridRunEvents] at hm ⊢
                        exact List.mem_append.mpr (Or.inr hm))
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_single_groupBarrier dispatch spaceOf
                    g.lanes g.mem iB grp laneB laneB' stepB evsB memB
                    hgetB hstepB hgrp hex hall
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepB' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepA' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact hsubR' _ h
                  · exact hsubS' _ h
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm ⊢
                  exact hm'
          | @branch iB laneB laneB' memB hgetB hstepB =>
              by_cases hgrp : laneB.id.group = grp
              · exact (gridStep_branch_groupBarrier_impossible dispatch
                  spaceOf g.lanes g.mem iB grp laneB laneB' evsB memB
                  hgetB hstepB hgrp hall).elim
              · have hcleanIH : gridEventsRaceFree
                    (groupBarrierEvents g.lanes grp ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (groupBarrierEvents g.lanes grp ++ gridRunEvents rest)
                    hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm))
                    (by intro e hm
                        simp only [gridRunEvents] at hm ⊢
                        exact List.mem_append.mpr (Or.inr hm))
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_branch_groupBarrier dispatch spaceOf
                    g.lanes g.mem iB grp laneB laneB' evsB memB hgetB
                    hstepB hgrp hex hall
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepB' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepA' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact hsubR' _ h
                  · exact hsubS' _ h
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm ⊢
                  exact hm'
          | @groupBarrier grp' lanes'' hex' hall' heq =>
              by_cases heq' : grp = grp'
              · subst heq'
                have hdet := gridStep_det_groupBarrier g.lanes g.mem grp
                  lanes' lanes'' heq hex
                rw [hdet.1] at htail
                refine ⟨fin, _, [], htail, GridRun.done fin, ?_, ?_⟩
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm)))
                · intro e hm
                  simp only [gridRunEvents] at hm
                  cases hm
              · have hne : grp ≠ grp' := fun heq'' => heq' (heq''.symm ▸ rfl)
                have hsubT : ∀ e ∈ gridRunEvents rest,
                    e ∈ groupBarrierEvents g.lanes grp ++ gridRunEvents
                      ((.groupBarrier grp',
                        groupBarrierEvents g.lanes grp') :: rest) := by
                  intro e hm
                  simp only [gridRunEvents]
                  exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm)))
                have hcleanIH : gridEventsRaceFree
                    (groupBarrierEvents g.lanes grp ++ gridRunEvents rest) :=
                  gridEventsRaceFree_append_of_subset _ _
                    (groupBarrierEvents g.lanes grp ++ gridRunEvents
                      ((.groupBarrier grp', groupBarrierEvents g.lanes grp') :: rest)) hclean
                    (fun e hm => List.mem_append.mpr (Or.inl hm)) hsubT
                obtain ⟨midJ, hstepB', hstepA'⟩ :=
                  gridDiamond_groupBarrier_groupBarrier dispatch spaceOf
                    g.lanes g.mem grp grp' hne hex hall hex' hall'
                obtain ⟨fin', r', s', hR', hS', hsubR', hsubS'⟩ :=
                  ih _ _ _ _ hstepA' hdistMid hcleanIH
                refine ⟨fin', _, _, ?_, ?_, ?_, ?_⟩
                · exact GridRun.step hstepB' hR'
                · exact hS'
                · intro e hm
                  simp only [gridRunEvents] at hm ⊢
                  rcases List.mem_append.mp hm with h | h
                  · exact List.mem_append.mpr (Or.inr
                      (List.mem_append.mpr (Or.inl h)))
                  · have hm' := hsubR' e h
                    simp only [gridRunEvents] at hm' ⊢
                    rcases List.mem_append.mp hm' with hA | hT
                    · exact List.mem_append.mpr (Or.inl hA)
                    · exact List.mem_append.mpr (Or.inr hT)
                · intro e hm
                  have hm' := hsubS' e hm
                  simp only [gridRunEvents] at hm' ⊢
                  rcases List.mem_append.mp hm' with hA | hT
                  · exact List.mem_append.mpr (Or.inl hA)
                  · exact List.mem_append.mpr (Or.inr hT)
          | @gridBarrier lanes' hex hall heq =>
              exact (gridStep_groupBarrier_gridBarrier_impossible
                dispatch spaceOf g.lanes grp hex hall).elim
      | @gridBarrier lanes' hex hall heq =>
          cases h₂ with
          | @single iB laneB laneB' stepB evsB memB hgetB hstepB =>
              exact (gridStep_single_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iB laneB laneB' stepB evsB memB
                hgetB hstepB hall).elim
          | @branch iB laneB laneB' memB hgetB hstepB =>
              exact (gridStep_branch_gridBarrier_impossible dispatch
                spaceOf g.lanes g.mem iB laneB laneB' evsB memB hgetB
                hstepB hall).elim
          | @groupBarrier grp' lanes'' hex' hall' heq =>
              exact (gridStep_groupBarrier_gridBarrier_impossible
                dispatch spaceOf g.lanes grp' hex' hall).elim
          | @gridBarrier lanes'' hex' hall' heq =>
              subst heq
              subst heq'
              exact ⟨fin, _, [], htail, GridRun.done fin, ?_, ?_⟩
              · intro e hm
                simp only [gridRunEvents] at hm ⊢
                exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm)))
              · intro e hm
                simp only [gridRunEvents] at hm
                cases hm

end Gabbro.Core.Ast.LowLevel.AccelRuns
      | @gridBarrier lanes' hex hall heq =>
          cases h₂ with
          | @single iB laneB laneB' stepB evsB memB hgetB hstepB =>
              exact (gridStep_single_gridBarrier_impossible dispatch
                spaceOf g.lanes memB iB laneB laneB' stepB evsB memB
                hgetB hstepB hall).elim
          | @branch iB laneB laneB' memB hgetB hstepB =>
              exact (gridStep_branch_gridBarrier_impossible dispatch
                spaceOf g.lanes memB iB laneB laneB' evsB memB hgetB
                hstepB hall).elim
          | @groupBarrier grp' lanes'' hex' hall' heq =>
              exact (gridStep_groupBarrier_gridBarrier_impossible
                dispatch spaceOf g.lanes grp' hex' hall).elim
          | @gridBarrier lanes'' hex' hall' heq =>
              have hdet := gridStep_det_gridBarrier lanes g.mem lanes'
                lanes'' heq hex
              rw [hdet.1] at htail
              refine ⟨fin, _, [], htail, GridRun.done fin, ?_, ?_⟩
              · intro e hm
                simp only [gridRunEvents] at hm ⊢
                exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hm)))
              · intro e hm
                simp only [gridRunEvents] at hm
                cases hm

end Gabbro.Core.Ast.LowLevel.AccelRuns
