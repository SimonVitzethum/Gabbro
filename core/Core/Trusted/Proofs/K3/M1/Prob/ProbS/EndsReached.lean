module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsPres

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The history invariant of `p_ends` at every reached history (assignment K3-W9): the start
  history satisfies it, and one filled pick of a valid adversary preserves it
  (`endsHistInv_preserved`), so induction on `ReachedSF` gives it everywhere. From it, a
  history whose first answer to question `0` is not `1` has at most `2 * 16 + 4 + 2` steps of
  context `0` before the first hardware choice and has not stopped: the basis of the ending
  bound of `p_ends` on S.
-/

/-- The empty history satisfies the history invariant of `p_ends`. -/
theorem endsHistInv_nil {M : CodeModel} {os : S.Os} {hw : S.SHw} {A : S.SAdversary} :
    endsHistInv (M := M) (os := os) (hw := hw) A [] := by
  have hreach : S.ReachedSF (M.simage p_ends) os hw A [] := ReachedG.nil
  have hstart : (S.SState.start os).threads 0 =
      some (S.Thread.start os.startRegs os.startFlags) := rfl
  refine ⟨hreach, endsInv_start os, ?_, ?_⟩
  · intro t ht
    have htEq : t = S.Thread.start os.startRegs os.startFlags := by
      have h0 : (S.lastS os (S.beforeHwS ([] : List S.SChoice))).threads 0 =
          some (S.Thread.start os.startRegs os.startFlags) := hstart
      rw [h0] at ht
      cases ht
      rfl
    subst htEq
    have hrip0 : (S.Thread.start os.startRegs os.startFlags).rip = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro _
        rw [hrip0]
        exact Nat.zero_le 2
      · intro _
        rfl
    · intro v hv
      cases hv
    · intro v hv
      cases hv
    · intro v hv
      cases hv
    · intro h9 _
      rw [hrip0] at h9
      exact (Nat.not_succ_le_zero 8 h9).elim
    · intro _
      simp only [S.stepsOfS, S.beforeHwS, List.takeWhile_nil, List.range_zero, List.filter_nil,
        List.length_nil]
      exact Nat.zero_le _
  · intro hstop
    obtain ⟨j, t, -, -, i, ch, hi, -, -⟩ := hstop
    cases hi

/-- Every history a valid adversary reaches for `p_ends` satisfies the history invariant. -/
theorem endsHistInv_of_reached {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {A : S.SAdversary}
    (hvalid : S.ValidSF (M.simage p_ends) os hw A) {h : List S.SChoice}
    (hreach : S.ReachedSF (M.simage p_ends) os hw A h) :
    endsHistInv (M := M) (os := os) (hw := hw) A h := by
  induction hreach with
  | nil => exact endsHistInv_nil
  | step d hd _ ih =>
      rename_i h
      have hosf : os.freshRandom = true := (hos0.freshRandom (by
        show decide (17 ∈ rowsOfText p_ends) = true
        rw [pEnds_text.2.1]
        simp only [decide_eq_true_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
      have hdS : Ref.Drawable (S.drawS (M.simage p_ends) (A h)) d := by
        simpa only [S.drawSF, hosf] using hd
      exact endsHistInv_preserved hE hf ht hos hos0 hhw hvalid ih hdS

/-- Before the first hardware choice, a reached history of `p_ends` whose first answer to
    question `0` is not `1` has taken at most `38` steps of context `0` and has not stopped
    context `0`: it does not satisfy `WithoutEndS 0 100` there. -/
theorem ends_not_withoutEnd_of_not_one {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {A : S.SAdversary}
    (hvalid : S.ValidSF (M.simage p_ends) os hw A) {h : List S.SChoice}
    (hreach : S.ReachedSF (M.simage p_ends) os hw A h)
    (hane : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) ≠ some 1) :
    ¬ S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS h) := by
  obtain ⟨-, hinv0, hcomp, hstop⟩ :=
    endsHistInv_of_reached hE hf ht hos hos0 hhw hvalid hreach
  obtain ⟨t, ht0⟩ := hinv0.2.1
  have hrip16 : t.rip ≤ 16 := (hinv0.2.2.1 t ht0).2.2.1
  have hsteps := (hcomp t ht0).2.2.2.2.2 hane
  have hle : S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) ≤ 2 * t.rip + 4 + 2 := by
    refine le_trans hsteps ?_
    split
    · exact Nat.le_refl _
    · exact Nat.le_add_right (2 * t.rip + 4 + 1) 1
  have h38 : 2 * t.rip + 4 + 2 ≤ 38 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrip16) 4) 2
  have hlt : S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) < 100 :=
    Nat.lt_of_succ_le (le_trans (Nat.succ_le_succ (le_trans hle h38))
      (Nat.le.intro (n := 39) (m := 100) (k := 61) rfl))
  intro hwe
  rcases hwe with ⟨h100, -⟩
  rcases h100 with h100 | h100
  · exact absurd hlt (Nat.not_lt.mpr h100)
  · exact hstop h100

end Gabbro.Core.Goal.M1
