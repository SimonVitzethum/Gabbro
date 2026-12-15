module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainPrefS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Other threads and flushing of the infinite-trace states on S (assignment
  K3-W5 r4, NV:161): every state of `p_sessC`/`p_sessB` has no thread but
  thread `0` and an empty flushing list, so no enabled step is by another
  thread and no flush or buffered store is outstanding.
-/

/-- A `stepState` keeps other threads. -/
theorem stepState_threads_ne {s : S.SState} {t' : S.Thread} {k : Nat}
    (hk : k ≠ 0) : (stepState s t').threads k = s.threads k := by
  simp only [stepState, hk, ↓reduceIte]

/-- Updating the offer list keeps the threads. -/
theorem offerState_threads {s : S.SState} {o : List (Nat × Nat)} :
    ({ s with offer := o } : S.SState).threads = s.threads := rfl

/-- A `stepState` keeps the flushing list. -/
theorem stepState_flushing {s : S.SState} {t' : S.Thread} :
    (stepState s t').flushing = s.flushing := rfl

/-- A call state keeps the flushing list. -/
theorem callState_flushing {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat}
    {t : S.Thread} {r : Nat} {ps : List S.Pending} :
    (S.callState os hw s k t r ps).flushing = s.flushing := rfl

/-- The `rax` of the blocked input thread of a `p_sessC` round is `0`. -/
theorem cSegT2w_rax {hw : S.SHw} {t0 : S.Thread} (h0 : CLoopThreadInv t0) :
    (cSegT2w t0).reg .rax = 0 := by
  have h := (cSegThreadAt_regs (hw := hw) h0 3 (by omega)).1
  rw [if_neg (by omega)] at h
  simpa only [cSegThreadAt] using h

/-- The `rax` of the output thread of a `p_sessC` round is `1`. -/
theorem cSegT9_rax {hw : S.SHw} {t0 : S.Thread} (h0 : CLoopThreadInv t0) :
    (cSegT9 hw t0).reg .rax = 1 := by
  have h := (cSegThreadAt_regs (hw := hw) h0 11 (by omega)).1
  simpa only [cSegThreadAt, ↓reduceIte] using h

/-- A `p_sessC` loop segment state keeps every other thread of its start. -/
theorem cSegStateAt_threads_ne {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (h0 : CLoopThreadInv t0) {k : Nat} (hk : k ≠ 0) :
    ∀ j, j ≤ 13 → (cSegStateAt hw s0 t0 j).threads k = s0.threads k := by
  have hoff : (cSegS4offer s0 t0).threads k = s0.threads k := by
    show (stepState (stepState (stepState s0 (cSegT1 t0)) (cSegT2 t0))
      (cSegT2w t0)).threads k = s0.threads k
    simp only [stepState_threads_ne hk]
  intro j hj
  interval_cases j <;>
    simp only [cSegStateAt, cSegS5, cSegS6, cSegS7, cSegS8, cSegS9,
      cSegS10, cSegS11, cSegS12, stepState_threads_ne hk]
  all_goals
    try simp only [stepState_threads_ne hk]
    try rw [callState_threads_ne (hw := hw) (Or.inl (cSegT2w_rax (hw := hw) h0)) hk]
    try rw [callState_threads_ne (hw := hw) (Or.inr (cSegT9_rax (hw := hw) h0)) hk]
    try simp only [stepState_threads_ne hk]
    try rw [callState_threads_ne (hw := hw) (Or.inl (cSegT2w_rax (hw := hw) h0)) hk]
    exact hoff

/-- A `p_sessC` loop segment state keeps its start state's flushing list. -/
theorem cSegStateAt_flushing {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (hs0 : s0.flushing = []) :
    ∀ j, j ≤ 13 → (cSegStateAt hw s0 t0 j).flushing = [] := by
  intro j hj
  interval_cases j <;>
    simp only [cSegStateAt, cSegS4offer, cSegS5, cSegS6, cSegS7, cSegS8, cSegS9,
      cSegS10, cSegS11, cSegS12, stepState_flushing, callState_flushing, hs0]

/-- The `rax` of the blocked input thread of a `p_sessB` round is `0`. -/
theorem bSegT2w_rax {hw : S.SHw} {t0 : S.Thread} (h0 : BLoopThreadInv t0) :
    (bSegT2w t0).reg .rax = 0 := by
  have h := (bSegThreadAt_regs (hw := hw) h0 3 (by omega)).1
  rw [if_neg (by omega)] at h
  simpa only [bSegThreadAt] using h

/-- The `rax` of the output thread of a `p_sessB` round is `1`. -/
theorem bSegT9_rax {hw : S.SHw} {t0 : S.Thread} (h0 : BLoopThreadInv t0) :
    (bSegT9 hw t0).reg .rax = 1 := by
  have h := (bSegThreadAt_regs (hw := hw) h0 11 (by omega)).1
  simpa only [bSegThreadAt, ↓reduceIte] using h

/-- A `p_sessB` loop segment state keeps every other thread of its start. -/
theorem bSegStateAt_threads_ne {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (h0 : BLoopThreadInv t0) {k : Nat} (hk : k ≠ 0) :
    ∀ j, j ≤ 13 → (bSegStateAt hw s0 t0 j).threads k = s0.threads k := by
  have hoff : (bSegS4offer s0 t0).threads k = s0.threads k := by
    show (stepState (stepState (stepState s0 (bSegT1 t0)) (bSegT2 t0))
      (bSegT2w t0)).threads k = s0.threads k
    simp only [stepState_threads_ne hk]
  intro j hj
  interval_cases j <;>
    simp only [bSegStateAt, bSegS5, bSegS6, bSegS7, bSegS8, bSegS9,
      bSegS10, bSegS11, bSegS12, stepState_threads_ne hk]
  all_goals
    try simp only [stepState_threads_ne hk]
    try rw [callState_threads_ne (hw := hw) (Or.inl (bSegT2w_rax (hw := hw) h0)) hk]
    try rw [callState_threads_ne (hw := hw) (Or.inr (bSegT9_rax (hw := hw) h0)) hk]
    try simp only [stepState_threads_ne hk]
    try rw [callState_threads_ne (hw := hw) (Or.inl (bSegT2w_rax (hw := hw) h0)) hk]
    exact hoff

/-- A `p_sessB` loop segment state keeps its start state's flushing list. -/
theorem bSegStateAt_flushing {hw : S.SHw} {s0 : S.SState} {t0 : S.Thread}
    (hs0 : s0.flushing = []) :
    ∀ j, j ≤ 13 → (bSegStateAt hw s0 t0 j).flushing = [] := by
  intro j hj
  interval_cases j <;>
    simp only [bSegStateAt, bSegS4offer, bSegS5, bSegS6, bSegS7, bSegS8, bSegS9,
      bSegS10, bSegS11, bSegS12, stepState_flushing, callState_flushing, hs0]

/-- No round start state of `p_sessC` has a thread but thread `0`. -/
theorem cRoundState_threads_ne (hw : S.SHw) {k : Nat} (hk : k ≠ 0) :
    ∀ r, (cRoundState hw r).threads k = none := by
  intro r
  induction r with
  | zero =>
    show (cS6 hw).threads k = none
    simp only [cS6, callState_threads_ne (Or.inr cT5_facts.2.2.2.2.1) hk, cS5, cS4,
      cS3, cS2, cS1, stepState_threads_ne hk, cS0, S.SState.start, hk, ↓reduceIte]
  | succ r ih =>
    show (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 13).threads k = none
    rw [cSegStateAt_threads_ne (cRoundThread_inv hw r) hk 13 (by omega)]
    exact ih

/-- No round start state of `p_sessB` has a thread but thread `0`. -/
theorem bRoundState_threads_ne (hw : S.SHw) {k : Nat} (hk : k ≠ 0) :
    ∀ r, (bRoundState hw r).threads k = none := by
  intro r
  induction r with
  | zero =>
    show cS0.threads k = none
    simp only [cS0, S.SState.start, hk, ↓reduceIte]
  | succ r ih =>
    show (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 13).threads k = none
    rw [bSegStateAt_threads_ne (bRoundThread_inv hw r) hk 13 (by omega)]
    exact ih

/-- Every round start state of `p_sessC` has empty flushing. -/
theorem cRoundState_flushing (hw : S.SHw) :
    ∀ r, (cRoundState hw r).flushing = [] := by
  intro r
  induction r with
  | zero =>
    show (cS6 hw).flushing = []
    simp only [cS6, callState_flushing, cS5, cS4, cS3, cS2, cS1, stepState_flushing,
      cS0, S.SState.start]
  | succ r ih =>
    show (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 13).flushing = []
    exact cSegStateAt_flushing ih 13 (by omega)

/-- Every round start state of `p_sessB` has empty flushing. -/
theorem bRoundState_flushing (hw : S.SHw) :
    ∀ r, (bRoundState hw r).flushing = [] := by
  intro r
  induction r with
  | zero =>
    show cS0.flushing = []
    simp only [cS0, S.SState.start]
  | succ r ih =>
    show (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 13).flushing = []
    exact bSegStateAt_flushing ih 13 (by omega)

/-- No state of `p_sessC`'s infinite trace has a thread but thread `0`. -/
theorem cStateAt_threads_ne {hw : S.SHw} {k : Nat} (hk : k ≠ 0) :
    ∀ i, (cStateAt hw i).threads k = none := by
  intro i
  by_cases hi : i < 6
  · interval_cases i <;>
      simp only [cStateAt, hi, cInitStateAt, cS5, cS4, cS3, cS2, cS1,
        stepState_threads_ne hk, cS0, S.SState.start, hk, ↓reduceIte]
  · simp only [cStateAt, hi, ↓reduceIte]
    rw [cSegStateAt_threads_ne (cRoundThread_inv hw _) hk _
      (Nat.le_of_lt (Nat.mod_lt _ (by omega)))]
    exact cRoundState_threads_ne hw hk _

/-- No state of `p_sessB`'s infinite trace has a thread but thread `0`. -/
theorem bStateAt_threads_ne {hw : S.SHw} {k : Nat} (hk : k ≠ 0) :
    ∀ i, (bStateAt hw i).threads k = none := by
  intro i
  simp only [bStateAt]
  rw [bSegStateAt_threads_ne (bRoundThread_inv hw _) hk _
    (Nat.le_of_lt (Nat.mod_lt _ (by omega)))]
  exact bRoundState_threads_ne hw hk _

/-- Every state of `p_sessC`'s infinite trace has empty flushing. -/
theorem cStateAt_flushing (hw : S.SHw) : ∀ i, (cStateAt hw i).flushing = [] := by
  intro i
  by_cases hi : i < 6
  · interval_cases i <;>
      simp only [cStateAt, hi, ↓reduceIte, cInitStateAt, cS5, cS4, cS3, cS2, cS1,
        stepState_flushing, cS0, S.SState.start]
  · simp only [cStateAt, hi, ↓reduceIte]
    exact cSegStateAt_flushing (cRoundState_flushing hw _) _
      (Nat.le_of_lt (Nat.mod_lt _ (by omega)))

/-- Every state of `p_sessB`'s infinite trace has empty flushing. -/
theorem bStateAt_flushing (hw : S.SHw) : ∀ i, (bStateAt hw i).flushing = [] := by
  intro i
  simp only [bStateAt]
  exact bSegStateAt_flushing (bRoundState_flushing hw _) _
    (Nat.le_of_lt (Nat.mod_lt _ (by omega)))

end Gabbro.Core.Goal.M1.Session2
