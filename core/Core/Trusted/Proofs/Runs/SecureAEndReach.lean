module

public import Core.Trusted.Proofs.Runs.SecureAStates
import Mathlib.Tactic.IntervalCases

/-
  The program of the isolated witness ending with `stop` at `10` instead of looping, and the joins of
  its branch at `3`: every way on from `3` comes to `9`, the nearest join.
-/

@[expose] public section

namespace Gabbro.Core.Ref


/-- The program of the isolated witness, ending with `stop` at `10` instead of looping. -/
def aEndCode : Code := { aCode with instr := fun pc => if pc = 10 then some .stop else aCode.instr pc }


theorem allReach8_aEnd {j' pc : Nat} (h : aEndCode.AllReach j' pc) :
    (pc = 8 → j' = 8 ∨ j' = 9 ∨ j' = 10) ∧ (pc = 9 → j' = 9 ∨ j' = 10) ∧
    (pc = 10 → j' = 10) := by
  induction h
  case here => exact ⟨fun h8 => Or.inl h8, fun h9 => Or.inl h9, fun h10 => h10⟩
  case step i hne hins hsucc ih =>
    rename_i pcstep _
    have hbound : ∀ n, aEndCode.instr n ≠ none → n ≤ 10 := by
      intro n hn
      by_contra hlt
      push_neg at hlt
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      simp only [aEndCode, aCode, reduceCtorEq, if_false] at hn
      exact hn rfl
    have hle := hbound _ (fun h => by rw [h] at hne; cases hne)
    interval_cases pcstep <;>
      simp only [aEndCode, aCode, Instr.succs, Option.some.injEq, reduceCtorEq] at hne ih ⊢
    all_goals cases hne
    all_goals first
      | exact absurd rfl hins
      | skip
    all_goals
      simp only [Instr.succs] at ih
    all_goals
      first
        | have hi := ih _ (List.mem_singleton_self _)
        | have hi := ih 8 List.mem_cons_self
      obtain ⟨hi8, hi9, hi10⟩ := hi
      refine ⟨fun h8 => ?_, fun h9 => ?_, fun h10 => ?_⟩
      all_goals first
        | omega
        | tauto

theorem allReach4_aEnd {j' pc : Nat} (h : aEndCode.AllReach j' pc) :
    (pc = 4 → j' = 4 ∨ j' = 5 ∨ j' = 6 ∨ j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 5 → j' = 5 ∨ j' = 6 ∨ j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 6 → j' = 6 ∨ j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 7 → j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 9 → j' = 9 ∨ j' = 10) ∧
    (pc = 10 → j' = 10) := by
  induction h
  case here =>
    exact ⟨fun h4 => Or.inl h4, fun h5 => Or.inl h5, fun h6 => Or.inl h6,
      fun h7 => Or.inl h7, fun h9 => Or.inl h9, fun h10 => h10⟩
  case step i hne hins hsucc ih =>
    rename_i pcstep _
    have hbound : ∀ n, aEndCode.instr n ≠ none → n ≤ 10 := by
      intro n hn
      by_contra hlt
      push_neg at hlt
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      simp only [aEndCode, aCode, reduceCtorEq, if_false] at hn
      exact hn rfl
    have hle := hbound _ (fun h => by rw [h] at hne; cases hne)
    interval_cases pcstep <;>
      simp only [aEndCode, aCode, Instr.succs, Option.some.injEq, reduceCtorEq] at hne ih ⊢
    all_goals cases hne
    all_goals first
      | exact absurd rfl hins
      | skip
    all_goals
      simp only [Instr.succs] at ih
    all_goals
      first
        | have hi := ih _ (List.mem_singleton_self _)
        | have hi := ih 8 List.mem_cons_self
      obtain ⟨hi4, hi5, hi6, hi7, hi9, hi10⟩ := hi
      refine ⟨fun h4 => ?_, fun h5 => ?_, fun h6 => ?_, fun h7 => ?_, fun h9 => ?_,
        fun h10 => ?_⟩
      all_goals first
        | omega
        | tauto

theorem isJoin_aEndCode_3_9 : aEndCode.IsJoin 3 9 := by
  refine ⟨⟨by omega, .branch 1 8, rfl, fun q hq => ?_⟩, fun j' hj' => ?_⟩
  · simp only [aEndCode, aCode, Instr.succs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · exact Code.AllReach.step (by omega) rfl (by simp only [Instr.succs]; intro h; cases h) (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
    · exact Code.AllReach.step (by omega) rfl (by simp only [Instr.succs]; intro h; cases h) (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.step (by omega) rfl (by simp only [Instr.succs]; intro h; cases h) (fun q hq => by
          simp only [Instr.succs, List.mem_singleton] at hq
          subst hq
          exact Code.AllReach.step (by omega) rfl (by simp only [Instr.succs]; intro h; cases h) (fun q hq => by
            simp only [Instr.succs, List.mem_singleton] at hq
            subst hq
            exact Code.AllReach.step (by omega) rfl (by simp only [Instr.succs]; intro h; cases h) (fun q hq => by
              simp only [Instr.succs, List.mem_singleton] at hq
              subst hq
              exact Code.AllReach.here))))
  · obtain ⟨_, w, hw, hall⟩ := hj'
    have hw2 : (some (.branch 1 8) : Option Instr) = some w := hw
    obtain rfl : w = .branch 1 8 := (Option.some.inj hw2).symm
    have h8 := hall 8 (by simp only [Instr.succs]; exact List.mem_cons_self)
    have h4 := hall 4 (by simp only [Instr.succs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have e8 := (allReach8_aEnd h8).1 rfl
    have e4 := (allReach4_aEnd h4).1 rfl
    rcases e8 with rfl | rfl | rfl <;> rcases e4 with h | h | h | h | h | h <;> omega

theorem joinAt_aEndCode_3 : aEndCode.joinAt 3 = some 9 := by
  unfold Code.joinAt
  rw [dif_pos ⟨9, isJoin_aEndCode_3_9⟩]
  congr 1
  have hspec := Classical.choose_spec ⟨9, isJoin_aEndCode_3_9⟩
  exact le_antisymm (hspec.2 9 isJoin_aEndCode_3_9.1) (isJoin_aEndCode_3_9.2 _ hspec.1)
