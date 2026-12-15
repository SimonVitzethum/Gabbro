module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.StepUniq
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step and prefix-end uniqueness for `p_sessC`'s infinite trace on S
  (assignment K3-W5 r4, NV:161), by the forced step forms of `StepUniq`.
-/

/-- A step of `p_sessC`'s infinite trace from its state lands in the next
    state there. -/
theorem cStepAt_result_unique {M : CodeModel} {hw : S.SHw}
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) :
    ∀ i (s' : S.SState), S.SStep (M.simage p_sessC).code S.genericOs hw
      (cStateAt hw i) (cEvAt hw i) s' → s' = cStateAt hw (i + 1) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13,
    hc14, hc15, hc16⟩ := sessC_simage_code_all17 hfC htC
  intro i s' hstep
  by_cases hi : i < 6
  · interval_cases i
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS0 (.exec 0 0) s' at hstep
      have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw cS0
          (.exec 0 cT0.rip) s' := by
        rw [cT0_facts.1]
        exact hstep
      rw [sstep_exec_movRI_unique rfl (by rw [cT0_facts.1]; exact hc0) hstep']
      rfl
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS1 (.exec 0 1) s' at hstep
      have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw cS1
          (.exec 0 cT1.rip) s' := by
        rw [cT1_facts.1]
        exact hstep
      rw [sstep_exec_movRI_unique (cS_threads0 hw).1
        (by rw [cT1_facts.1]; exact hc1) hstep']
      rfl
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS2 (.exec 0 2) s' at hstep
      have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw cS2
          (.exec 0 cT2.rip) s' := by
        rw [cT2_facts.1]
        exact hstep
      rw [sstep_exec_movRI_unique (cS_threads0 hw).2.1
        (by rw [cT2_facts.1]; exact hc2) hstep']
      rfl
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS3 (.exec 0 3) s' at hstep
      have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw cS3
          (.exec 0 cT3.rip) s' := by
        rw [cT3_facts.1]
        exact hstep
      rw [sstep_exec_movRI_unique (cS_threads0 hw).2.2.1
        (by rw [cT3_facts.1]; exact hc3) hstep']
      rfl
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS4 (.exec 0 4) s' at hstep
      have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw cS4
          (.exec 0 cT4.rip) s' := by
        rw [cT4_facts.1]
        exact hstep
      rw [sstep_exec_movRI_unique (cS_threads0 hw).2.2.2.1
        (by rw [cT4_facts.1]; exact hc4) hstep']
      rfl
    · change S.SStep (M.simage p_sessC).code S.genericOs hw cS5
        (.call 0 (cT5.reg .rax) cT5.args 0 []) s' at hstep
      rw [sstep_call_unique (cS_threads0 hw).2.2.2.2.1 hstep]
      rfl
  · obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 13 ∧ i = 6 + 13 * r + j :=
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega), by omega⟩
    have hd : (6 + 13 * r + j - 6) / 13 = r := by omega
    have hm : (6 + 13 * r + j - 6) % 13 = j := by omega
    simp only [cStateAt, cEvAt, show ¬ (6 + 13 * r + j < 6) by omega, ↓reduceIte, hd, hm]
      at hstep
    have hthj := cSeg_threads (hw := hw) (cRoundState_threads hw r) (cRoundThread_inv hw r)
    interval_cases j
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 0)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 0).rip) s' := hstep
      rw [sstep_exec_movRI_unique (hthj 0 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 0 (by omega)]; exact hc6) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 0 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 0 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 0 + 1 - 6) % 13 = 1 by omega, cSegStateAt, cSegThreadAt, cSegT1]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 1)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 1).rip) s' := hstep
      rw [sstep_exec_movRI_unique (hthj 1 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 1 (by omega)]; exact hc7) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 1 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 1 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 1 + 1 - 6) % 13 = 2 by omega, cSegStateAt, cSegThreadAt, cSegT1,
        cSegT2]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 2)
          (S.SEv.wait 0) s' := hstep
      rw [sstep_wait_unique (hthj 2 (by omega)) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 2 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 2 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 2 + 1 - 6) % 13 = 3 by omega, cSegStateAt, cSegThreadAt, cSegT2w]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 3)
          (.offer 0 ((cSegThreadAt hw (cRoundThread hw r) 3).reg .rax)) s' := hstep
      have hrax3 : (cSegThreadAt hw (cRoundThread hw r) 3).reg .rax = 0 := by
        have h := (cSegThreadAt_regs (hw := hw) (cRoundThread_inv hw r) 3 (by omega)).1
        simpa using h
      rw [sstep_offer_unique (hthj 3 (by omega)) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 3 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 3 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 3 + 1 - 6) % 13 = 4 by omega, cSegStateAt, cSegThreadAt,
        cSegS4offer, hrax3, cSegT2w]
      rfl
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 4)
          (.call 0 ((cSegThreadAt hw (cRoundThread hw r) 4).reg .rax)
            ((cSegThreadAt hw (cRoundThread hw r) 4).args) 0 []) s' := hstep
      rw [sstep_call_unique (hthj 4 (by omega)) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 4 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 4 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 4 + 1 - 6) % 13 = 5 by omega, cSegStateAt, cSegThreadAt, cSegS5]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 5)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 5).rip) s' := hstep
      rw [sstep_exec_movRR_unique (hthj 5 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 5 (by omega)]; exact hc9) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 5 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 5 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 5 + 1 - 6) % 13 = 6 by omega, cSegStateAt, cSegThreadAt, cSegS6,
        cSegT3, cSegT4]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 6)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 6).rip) s' := hstep
      rw [sstep_exec_movRI_unique (hthj 6 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 6 (by omega)]; exact hc10) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 6 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 6 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 6 + 1 - 6) % 13 = 7 by omega, cSegStateAt, cSegThreadAt, cSegS7,
        cSegT4, cSegT5]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 7)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 7).rip) s' := hstep
      rw [sstep_exec_movRI_unique (hthj 7 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 7 (by omega)]; exact hc11) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 7 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 7 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 7 + 1 - 6) % 13 = 8 by omega, cSegStateAt, cSegThreadAt, cSegS8,
        cSegT5, cSegT6]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 8)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 8).rip) s' := hstep
      rw [sstep_exec_movRI_unique (hthj 8 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 8 (by omega)]; exact hc12) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 8 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 8 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 8 + 1 - 6) % 13 = 9 by omega, cSegStateAt, cSegThreadAt, cSegS9,
        cSegT6, cSegT7]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 9)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 9).rip) s' := hstep
      rw [sstep_exec_movRI_unique (hthj 9 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 9 (by omega)]; exact hc13) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 9 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 9 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 9 + 1 - 6) % 13 = 10 by omega, cSegStateAt, cSegThreadAt, cSegS10,
        cSegT7, cSegT8]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 10)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 10).rip) s' := hstep
      rw [sstep_exec_movRI_unique (hthj 10 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 10 (by omega)]; exact hc14) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 10 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 10 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 10 + 1 - 6) % 13 = 11 by omega, cSegStateAt, cSegThreadAt, cSegS11,
        cSegT8, cSegT9]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 11)
          (.call 0 ((cSegThreadAt hw (cRoundThread hw r) 11).reg .rax)
            ((cSegThreadAt hw (cRoundThread hw r) 11).args) 0 []) s' := hstep
      rw [sstep_call_unique (hthj 11 (by omega)) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 11 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 11 + 1 - 6) / 13 = r by omega,
        show (6 + 13 * r + 11 + 1 - 6) % 13 = 12 by omega, cSegStateAt, cSegThreadAt, cSegS12]
    · have hstep' : S.SStep (M.simage p_sessC).code S.genericOs hw
          (cSegStateAt hw (cRoundState hw r) (cRoundThread hw r) 12)
          (.exec 0 (cSegThreadAt hw (cRoundThread hw r) 12).rip) s' := hstep
      rw [sstep_exec_jmp_unique (hthj 12 (by omega))
        (by rw [cSegThreadAt_rip (cRoundThread_inv hw r) 12 (by omega)]; exact hc16) hstep']
      simp only [cStateAt, show ¬ (6 + 13 * r + 12 + 1 < 6) by omega, ↓reduceIte,
        show (6 + 13 * r + 12 + 1 - 6) / 13 = r + 1 by omega,
        show (6 + 13 * r + 12 + 1 - 6) % 13 = 0 by omega, cSegStateAt, cRoundState, cSegS12,
        cSegThreadAt, cSegT11]

/-- The end state of a run of a prefix of `p_sessC`'s infinite trace is forced. -/
theorem cPref_end_unique {M : CodeModel} {hw : S.SHw}
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate) :
    ∀ n (s : S.SState), S.SRun (M.simage p_sessC) S.genericOs hw cS0 (cPref hw n) s →
      s = cStateAt hw n := by
  intro n
  induction n with
  | zero =>
    intro s h
    cases h
    rfl
  | succ n ih =>
    intro s h
    rw [cPref_succ] at h
    obtain ⟨s1, h1, h2⟩ := srun_append_inv h
    have hs1 : s1 = cStateAt hw n := ih s1 h1
    subst hs1
    cases h2 with
    | cons hstep hrun =>
      cases hrun
      exact cStepAt_result_unique hfC htC n s hstep

end Gabbro.Core.Goal.M1.Session2
