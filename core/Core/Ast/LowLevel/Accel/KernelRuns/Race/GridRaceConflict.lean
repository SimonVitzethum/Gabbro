module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceStepInv

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem gridConflict_noWrites {e₁ e₂ : KernelMemEvent}
    (h1 : e₁.isWrite = false) (h2 : e₂.isWrite = false) :
    ¬ gridConflict e₁ e₂ := by
  intro hc
  rcases hc with ⟨_, _, _, _, hw⟩
  cases hw with
  | inl hw1 =>
      have hw1' := hw1
      rw [h1] at hw1'
      cases hw1'
  | inr hw2 =>
      have hw2' := hw2
      rw [h2] at hw2'
      cases hw2'

theorem gridEventsRaceFree_of_noWrites (evs : List KernelMemEvent)
    (h : ∀ e ∈ evs, e.isWrite = false) :
    gridEventsRaceFree evs := by
  intro e₁ hm₁ e₂ hm₂
  exact gridConflict_noWrites (h e₁ hm₁) (h e₂ hm₂)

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
