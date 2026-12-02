module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridRaceStepInv

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem gridConflict_noWriteLeft {e₁ e₂ : KernelMemEvent}
    (h : e₁.isWrite = false) : ¬ gridConflict e₁ e₂ := by
  intro hc
  rcases hc with ⟨_, _, _, _, hw⟩
  cases hw with
  | inl h1 =>
      have h1' := h1
      rw [h] at h1'
      cases h1'
  | inr h2 =>
      have h2' : e₂.isWrite = true := h2
      rw [h] at h2'
      cases h2' 

theorem gridConflict_noWriteRight {e₁ e₂ : KernelMemEvent}
    (h : e₂.isWrite = false) : ¬ gridConflict e₁ e₂ := by
  intro hc
  rcases hc with ⟨_, _, _, _, hw⟩
  cases hw with
  | inl h1 =>
      have h1' : e₁.isWrite = true := h1
      rw [h] at h1'
      cases h1'
  | inr h2 =>
      have h2' := h2
      rw [h] at h2'
      cases h2' 

theorem gridEventsRaceFree_of_noWrites (evs : List KernelMemEvent)
    (h : ∀ e ∈ evs, e.isWrite = false) :
    gridEventsRaceFree evs := by
  intro e₁ h₁ e₂ _h₂
  exact gridConflict_noWriteLeft (h e₁ h₁)

theorem groupBarrierEvents_noWrites (lanes : List GridLane) (grp : Nat) :
    ∀ e ∈ groupBarrierEvents lanes grp, e.isWrite = false := by
  intro e he
  induction lanes with
  | nil =>
      simp only [groupBarrierEvents, List.not_mem_nil] at he
  | cons head tail ih =>
      unfold groupBarrierEvents at he
      by_cases hcond : head.id.group = grp ∧ laneBarrierAux head.rest ≠ none
      · rw [if_pos hcond] at he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · exact ih he
      · rw [if_neg hcond] at he
        exact ih he

theorem deviceBarrierEvents_noWrites (lanes : List GridLane) :
    ∀ e ∈ deviceBarrierEvents lanes, e.isWrite = false := by
  intro e he
  induction lanes with
  | nil =>
      simp only [deviceBarrierEvents, List.not_mem_nil] at he
  | cons head tail ih =>
      unfold deviceBarrierEvents at he
      cases hbar : laneBarrierAux head.rest with
      | none =>
          simp only [hbar] at he
          exact ih he
      | some instr =>
          cases instr with
          | gridBarrier hh =>
              simp only [hbar] at he
              simp only [List.mem_cons] at he
              rcases he with rfl | he
              · rfl
              · exact ih he
          | subgroup a b c d f g =>
              simp only [hbar] at he
              exact ih he
          | fma a b c d f =>
              simp only [hbar] at he
              exact ih he
          | asyncCopy k s d t hh =>
              simp only [hbar] at he
              exact ih he
          | asyncWait t hh =>
              simp only [hbar] at he
              exact ih he
          | cluster op a b c =>
              cases op <;> simp only [hbar] at he <;> exact ih he
          | wgmma f a b c t o hh =>
              simp only [hbar] at he
              exact ih he
          | warpSplit p c s hh =>
              simp only [hbar] at he
              exact ih he

end Gabbro.Core.Ast.LowLevel.AccelRuns
