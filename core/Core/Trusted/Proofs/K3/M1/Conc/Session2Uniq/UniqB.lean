module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.StepUniq
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step and prefix-end uniqueness for `p_sessB`'s infinite trace on S
  (assignment K3-W5 r4, NV:161), by the forced step forms of `StepUniq`.
-/

/-- A step of `p_sessB`'s infinite trace from its state lands in the next
    state there. -/
theorem bStepAt_result_unique {M : CodeModel} {hw : S.SHw}
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    ∀ i (s' : S.SState), S.SStep (M.simage p_sessB).code S.genericOs hw
      (bStateAt hw i) (bEvAt hw i) s' → s' = bStateAt hw (i + 1) := by
  obtain ⟨hb0, hb1, -, hb3, hb4, hb5, hb6, hb7, hb8, -, hb10⟩ :=
    sessB_simage_code_all11 hfB htB
  intro i s' hstep
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 13 * r + j :=
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), (Nat.div_add_mod i 13).symm⟩
  simp only [bStateAt, bEvAt, div13_add hj, mod13_add hj] at hstep
  have hthj := bSeg_threads (hw := hw) (bRoundState_threads hw r) (bRoundThread_inv hw r)
  interval_cases j
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 0)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 0).rip) s' := hstep
    rw [sstep_exec_movRI_unique (hthj 0 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 0 (by omega)]; exact hb0) hstep']
    simp only [bStateAt, div13_add1 r 0 (by omega), mod13_add1 r 0 (by omega),
      bSegStateAt, bSegThreadAt, bSegT1]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 1)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 1).rip) s' := hstep
    rw [sstep_exec_movRI_unique (hthj 1 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 1 (by omega)]; exact hb1) hstep']
    simp only [bStateAt, div13_add1 r 1 (by omega), mod13_add1 r 1 (by omega),
      bSegStateAt, bSegThreadAt, bSegT1, bSegT2]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 2)
        (S.SEv.wait 0) s' := hstep
    rw [sstep_wait_unique (hthj 2 (by omega)) hstep']
    simp only [bStateAt, div13_add1 r 2 (by omega), mod13_add1 r 2 (by omega),
      bSegStateAt, bSegThreadAt, bSegT2w]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 3)
        (.offer 0 ((bSegThreadAt hw (bRoundThread hw r) 3).reg .rax)) s' := hstep
    have hrax3 : (bSegThreadAt hw (bRoundThread hw r) 3).reg .rax = 0 := by
      have h := (bSegThreadAt_regs (hw := hw) (bRoundThread_inv hw r) 3 (by omega)).1
      rw [if_neg (by omega : ¬ ((3 : Nat) = 11))] at h
      exact h
    rw [sstep_offer_unique (hthj 3 (by omega)) hstep']
    simp only [bStateAt, div13_add1 r 3 (by omega), mod13_add1 r 3 (by omega),
      bSegStateAt, bSegThreadAt, bSegS4offer, hrax3, bSegT2w]
    rfl
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 4)
        (.call 0 ((bSegThreadAt hw (bRoundThread hw r) 4).reg .rax)
          ((bSegThreadAt hw (bRoundThread hw r) 4).args) 0 []) s' := hstep
    rw [sstep_call_unique (hthj 4 (by omega)) hstep']
    simp only [bStateAt, div13_add1 r 4 (by omega), mod13_add1 r 4 (by omega),
      bSegStateAt, bSegThreadAt, bSegS5]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 5)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 5).rip) s' := hstep
    rw [sstep_exec_movRR_unique (hthj 5 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 5 (by omega)]; exact hb3) hstep']
    simp only [bStateAt, div13_add1 r 5 (by omega), mod13_add1 r 5 (by omega),
      bSegStateAt, bSegThreadAt, bSegS6, bSegT3, bSegT4]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 6)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 6).rip) s' := hstep
    rw [sstep_exec_movRI_unique (hthj 6 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 6 (by omega)]; exact hb4) hstep']
    simp only [bStateAt, div13_add1 r 6 (by omega), mod13_add1 r 6 (by omega),
      bSegStateAt, bSegThreadAt, bSegS7, bSegT4, bSegT5]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 7)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 7).rip) s' := hstep
    rw [sstep_exec_movRI_unique (hthj 7 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 7 (by omega)]; exact hb5) hstep']
    simp only [bStateAt, div13_add1 r 7 (by omega), mod13_add1 r 7 (by omega),
      bSegStateAt, bSegThreadAt, bSegS8, bSegT5, bSegT6]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 8)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 8).rip) s' := hstep
    rw [sstep_exec_movRI_unique (hthj 8 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 8 (by omega)]; exact hb6) hstep']
    simp only [bStateAt, div13_add1 r 8 (by omega), mod13_add1 r 8 (by omega),
      bSegStateAt, bSegThreadAt, bSegS9, bSegT6, bSegT7]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 9)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 9).rip) s' := hstep
    rw [sstep_exec_movRI_unique (hthj 9 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 9 (by omega)]; exact hb7) hstep']
    simp only [bStateAt, div13_add1 r 9 (by omega), mod13_add1 r 9 (by omega),
      bSegStateAt, bSegThreadAt, bSegS10, bSegT7, bSegT8]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 10)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 10).rip) s' := hstep
    rw [sstep_exec_movRI_unique (hthj 10 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 10 (by omega)]; exact hb8) hstep']
    simp only [bStateAt, div13_add1 r 10 (by omega), mod13_add1 r 10 (by omega),
      bSegStateAt, bSegThreadAt, bSegS11, bSegT8, bSegT9]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 11)
        (.call 0 ((bSegThreadAt hw (bRoundThread hw r) 11).reg .rax)
          ((bSegThreadAt hw (bRoundThread hw r) 11).args) 0 []) s' := hstep
    rw [sstep_call_unique (hthj 11 (by omega)) hstep']
    simp only [bStateAt, div13_add1 r 11 (by omega), mod13_add1 r 11 (by omega),
      bSegStateAt, bSegThreadAt, bSegS12]
  · have hstep' : S.SStep (M.simage p_sessB).code S.genericOs hw
        (bSegStateAt hw (bRoundState hw r) (bRoundThread hw r) 12)
        (.exec 0 (bSegThreadAt hw (bRoundThread hw r) 12).rip) s' := hstep
    rw [sstep_exec_jmp_unique (hthj 12 (by omega))
      (by rw [bSegThreadAt_rip (bRoundThread_inv hw r) 12 (by omega)]; exact hb10) hstep']
    simp only [bStateAt, div13_12, mod13_12, bSegStateAt, bRoundState, bSegS12,
      bSegThreadAt, bSegT11]

/-- The end state of a run of a prefix of `p_sessB`'s infinite trace is forced. -/
theorem bPref_end_unique {M : CodeModel} {hw : S.SHw}
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    ∀ n (s : S.SState), S.SRun (M.simage p_sessB) S.genericOs hw cS0 (bPref hw n) s →
      s = bStateAt hw n := by
  intro n
  induction n with
  | zero =>
    intro s h
    cases h
    rfl
  | succ n ih =>
    intro s h
    rw [bPref_succ] at h
    obtain ⟨s1, h1, h2⟩ := srun_append_inv h
    have hs1 : s1 = bStateAt hw n := ih s1 h1
    subst hs1
    cases h2 with
    | cons hstep hrun =>
      cases hrun
      exact bStepAt_result_unique hfB htB n s hstep

end Gabbro.Core.Goal.M1.Session2
