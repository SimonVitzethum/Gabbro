module

public import Core.Trusted.Proofs.K3.S.PortableS
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-! Step counting of thread `0` on S runs and its enabledness under the image of `p0` (progress, assignment A8). -/

/-- The number of steps of thread `0` in `[a, m)`. -/
def cntSteps (lb : Nat → S.SEv) (a : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cntSteps lb a m + (if a ≤ m ∧ (lb m).thread = some 0 then 1 else 0)

/-- One more index adds its step count. -/
theorem cntSteps_succ {lb : Nat → S.SEv} {a m : Nat} :
    cntSteps lb a (m + 1) =
      cntSteps lb a m + (if a ≤ m ∧ (lb m).thread = some 0 then 1 else 0) :=
  rfl

/-- No counted step in the interval means a zero count. -/
theorem cntSteps_eq_zero {lb : Nat → S.SEv} {a m : Nat}
    (h : ∀ j, a ≤ j → j < m → (lb j).thread ≠ some 0) : cntSteps lb a m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [cntSteps_succ, if_neg (fun hcond => h m hcond.1 (Nat.lt_succ_self m) hcond.2),
        ih (fun j hj1 hj2 => h j hj1 (by omega)), Nat.add_zero]

/-- Counts add over adjacent intervals. -/
theorem cntSteps_add {lb : Nat → S.SEv} {a b m : Nat} (hab : a ≤ b) (hbm : b ≤ m) :
    cntSteps lb a m = cntSteps lb a b + cntSteps lb b m := by
  induction m, hbm using Nat.le_induction with
  | base =>
      rw [cntSteps_eq_zero (a := b) (m := b) (fun j hj1 hj2 _ => by omega), Nat.add_zero]
  | succ m hm ih =>
      rw [cntSteps_succ, cntSteps_succ (a := b), ih]
      by_cases hc : (lb m).thread = some 0
      · simp only [hc, show a ≤ m by omega, show b ≤ m from hm, and_true, ↓reduceIte]
        omega
      · simp only [hc, and_false, false_and, ↓reduceIte, Nat.add_zero]

/-- Thread `0` can step at every invariant state of the image. -/
theorem enabled0_of_inv {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} (hinv : p0Inv s)
    (hex : (s.threads 0).isSome = true) : S.Enabled (M0.simage p0) os hw s 0 := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hex
  obtain ⟨-, -, -, -, hrip7, -, -, -, -, -, -⟩ := hinv.2.1 t ht
  by_cases h6 : t.rip = 6
  · obtain ⟨s', r, hstep, -⟩ := step_call_one hos hhw hinv ht h6
    exact ⟨_, s', hstep, rfl⟩
  · by_cases h7 : t.rip = 7
    · obtain ⟨s', hstep, -, -⟩ := step_exec_jmp hos hhw hinv ht h7
      exact ⟨_, s', hstep, rfl⟩
    · obtain ⟨i, hcodei⟩ := p0_simage_code_some (show t.rip ≤ 7 by omega)
      obtain (⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩ | ⟨h4, rfl⟩ | ⟨h5, rfl⟩ | ⟨h6v, rfl⟩ |
        ⟨h7v, rfl⟩ | ⟨h8, rfl⟩) := p0_simage_code_cases t.rip i hcodei
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · exact absurd h7v h6
      · exact absurd h8 h7

end Gabbro.Core.Goal
