module

public import Core.Trusted.Proofs.Runs.SecureAStates
public import Core.Trusted.Proofs.Axiomatic.SecrecySatisfiable
import Mathlib.Tactic.IntervalCases

/-
  The joins of the branch of the secret run's program and the events the two runs read as: every way on
  from the branch at `3` comes to `9`, the nearest join, and the readings list the question, the answer,
  the ticks and touches, and the send.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic


theorem allReach8 {j' pc : Nat} (h : aCode.AllReach j' pc) :
    (pc = 8 → j' = 8 ∨ j' = 9 ∨ j' = 10) ∧ (pc = 9 → j' = 9 ∨ j' = 10) ∧
    (pc = 10 → j' = 10 ∨ j' = 9) := by
  induction h
  case here => exact ⟨fun h8 => Or.inl h8, fun h9 => Or.inl h9, fun h10 => Or.inl h10⟩
  case step i hne hins hsucc ih =>
    rename_i pcstep _
    have hbound : ∀ n, aCode.instr n ≠ none → n ≤ 10 := by
      intro n hn
      by_contra hlt
      push_neg at hlt
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      exact hn rfl
    have hle := hbound _ (fun h => by rw [h] at hne; cases hne)
    interval_cases pcstep <;>
      simp only [aCode, Instr.succs, Option.some.injEq, reduceCtorEq] at hne ih ⊢
    all_goals cases hne
    all_goals simp only [Instr.succs] at ih
    all_goals
      first
        | have hi := ih _ (List.mem_singleton_self _)
        | have hi := ih 8 List.mem_cons_self
      obtain ⟨hi8, hi9, hi10⟩ := hi
      refine ⟨fun h8 => ?_, fun h9 => ?_, fun h10 => ?_⟩
      all_goals first
        | omega
        | tauto

theorem allReach4 {j' pc : Nat} (h : aCode.AllReach j' pc) :
    (pc = 4 → j' = 4 ∨ j' = 5 ∨ j' = 6 ∨ j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 5 → j' = 5 ∨ j' = 6 ∨ j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 6 → j' = 6 ∨ j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 7 → j' = 7 ∨ j' = 9 ∨ j' = 10) ∧
    (pc = 9 → j' = 9 ∨ j' = 10) ∧
    (pc = 10 → j' = 10 ∨ j' = 9) := by
  induction h
  case here =>
    exact ⟨fun h4 => Or.inl h4, fun h5 => Or.inl h5, fun h6 => Or.inl h6,
      fun h7 => Or.inl h7, fun h9 => Or.inl h9, fun h10 => Or.inl h10⟩
  case step i hne hins hsucc ih =>
    rename_i pcstep _
    have hbound : ∀ n, aCode.instr n ≠ none → n ≤ 10 := by
      intro n hn
      by_contra hlt
      push_neg at hlt
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      exact hn rfl
    have hle := hbound _ (fun h => by rw [h] at hne; cases hne)
    interval_cases pcstep <;>
      simp only [aCode, Instr.succs, Option.some.injEq, reduceCtorEq] at hne ih ⊢
    all_goals cases hne
    all_goals simp only [Instr.succs] at ih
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

theorem isJoin_aCode_3_9 : aCode.IsJoin 3 9 := by
  refine ⟨⟨by omega, .branch 1 8, rfl, fun q hq => ?_⟩, fun j' hj' => ?_⟩
  · simp only [aCode, Instr.succs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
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
    have e8 := (allReach8 h8).1 rfl
    have e4 := (allReach4 h4).1 rfl
    rcases e8 with rfl | rfl | rfl <;> rcases e4 with h | h | h | h | h | h <;> omega

theorem joinAt_aCode_3 : aCode.joinAt 3 = some 9 := by
  unfold Code.joinAt
  rw [dif_pos ⟨9, isJoin_aCode_3_9⟩]
  congr 1
  have hspec := Classical.choose_spec ⟨9, isJoin_aCode_3_9⟩
  exact le_antisymm (hspec.2 9 isJoin_aCode_3_9.1) (isJoin_aCode_3_9.2 _ hspec.1)


/-- The events of the secret run, read as B reads them: the question, the answer, then ticks and touches,
    the send of `0` last. -/
theorem aReadS_events :
    AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (aTrS.map Prod.fst)) =
      [.ask 0 0, .tick 0 1 false, .touch 0 0 0, .recv 0 ⟨0, 1, 1⟩, .tick 0 1 true, .touch 0 0 0, .tick 0 1 false,
        .touch 0 0 0, .tick 0 1 false, .touch 0 0 0, .tick 0 96 false, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none,
        .tick 0 1 false, .touch 0 0 0] := by
  have h6 : ((aSU6.ctl 0).atJoin aCode).ctlLab = 0 := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd89 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd99 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aSU6, aSU5, aSU4, aSU3, aSU2, aSU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, bne_self_eq_false, Bool.false_eq_true, if_false, Ctl.ctlLab, List.foldl_cons, List.foldl_nil,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd89, hd99]
  unfold aTrS
  rw [h6]
  rfl

/-- The events of the zeroed run: the same wall times, more ticks. -/
theorem aReadZ_events :
    AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (aTrZ.map Prod.fst)) =
      [.ask 0 0, .tick 0 1 false, .touch 0 0 0, .recv 0 ⟨0, 1, 0⟩, .tick 0 1 true, .touch 0 0 0, .tick 0 1 false,
        .touch 0 0 0, .tick 0 1 false, .touch 0 0 0, .tick 0 40 false, .touch 0 0 0, .tick 0 30 false, .touch 0 0 0,
        .tick 0 26 false, .touch 0 0 0, .tick 0 0 false, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none, .tick 0 1 false,
        .touch 0 0 0] := by
  have h9 : ((aZU9.ctl 0).atJoin aCode).ctlLab = 0 := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd49 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd59 : ((some 9 : Option Nat) != some 5) = true := rfl
    have hd69 : ((some 9 : Option Nat) != some 6) = true := rfl
    have hd79 : ((some 9 : Option Nat) != some 7) = true := rfl
    have hd89 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd99 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aZU9, aZU8, aZU7, aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset,
      Ctl.init, Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, bne_self_eq_false, Bool.false_eq_true, if_false, Ctl.ctlLab, List.foldl_cons, List.foldl_nil,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd49, hd59, hd69, hd79, hd89, hd99]
  unfold aTrZ
  rw [h9]
  rfl
