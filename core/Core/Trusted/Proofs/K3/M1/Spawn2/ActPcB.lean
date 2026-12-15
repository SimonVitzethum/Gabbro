module

public import Core.Trusted.Proofs.K3.M1.Spawn2.ActPcA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The remaining successor-address facts for acting steps at `p_preempt` (assignment K3-W6):
  after the spawn the address is `4`, after a send of context `2` its address is `9`, and
  after the ending step of context `0` its address is unchanged and it has ended.
-/

    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · rw [pm_send6_step_eq hu hpc'] at hexec
      cases hexec
      refine ⟨?_, rfl, rfl, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 7
      rw [haj.1, hpc']
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
theorem pm_act_spawn_pc {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.spawn 0 2 0)) true d cell w rd)) v) :
    (v.ctl 0).pc = 4 ∧ (v.ctl 2).pc = (u.ctl 2).pc ∧ v.ref.spawner 2 = some 0 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
        rw [haj.2.1 0, pm_reg_zero hu, if_pos (Or.inr (Or.inl hpc'))]
      rw [← hregA] at hexec
      cases hexec
      refine ⟨?_, ?_, ?_⟩
      · simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 4
        rw [haj.1, hpc']
      · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
      · show upd u.ref.spawner (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) (some 0) 2 =
          some 0
        rw [hregA, updAtSelf]
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec

/-- After a send step of context `2` its address is `9`. -/
theorem pm_act_send8_pc2 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d cell w rd)) v) :
    (v.ctl 2).pc = 9 ∧ (v.ctl 0).pc = (u.ctl 0).pc ∧ v.ref.spawner 2 = u.ref.spawner 2 ∧
      v.ref.ended 0 = u.ref.ended 0 := by
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
    · rw [pm_send8_step_eq hu] at hexec
      cases hexec
      refine ⟨?_, ?_, rfl, rfl⟩
      · simp only [upd, ↓reduceIte]
        show ((u.ctl 2).atJoin (elaborateText p_preempt)).pc + 1 = 9
        rw [haj2.1, hpc']
      · simp only [upd, show ¬ ((0 : Ctx) = 2) from by decide, ↓reduceIte]
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hL
      · rcases hR.2 with hS | hJ
        · have hpcf := hS.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hS <;> exact absurd hpcf (by rw [hpc']; decide)
        · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hJ
end Gabbro.Core.Goal.M1

/-- After the ending step of context `0` its address is unchanged and it has ended. -/
theorem pm_act_stop0_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.endCtx 0)) true d cell w rd)) v) :
    (v.ctl 0).pc = (u.ctl 0).pc ∧ v.ref.ended 0 = true ∧ (v.ctl 2).pc = (u.ctl 2).pc := by
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · exfalso
      have hform := pm_act_form hf hc hu (CStep.act hfin hout hstarted hended hinstr hexec) rfl
      rcases hform with hL | hR
      · rcases hL.2 with hA | hB
        · have hpcf := hA.1
          simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hA <;> first | (rcases hpcf with hh | hh <;> omega) | omega
        · rcases hB with hB1 | hC
          · have hpcf := hB1.1
            simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hB1 <;> exact absurd hpcf (by rw [hpc']; decide)
          · rcases hC with hC1 | hD
            · have hpcf := hC1.1
              simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hC1 <;> exact absurd hpcf (by rw [hpc']; decide)
            · rcases hD with hD1 | hE
              · have hpcf := hD1.1
                simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hD1 <;> exact absurd hpcf (by rw [hpc']; decide)
              · rcases hE with hE1 | hF
                · have hpcf := hE1.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> exact absurd hpcf (by rw [hpc']; decide)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> exact absurd hpcf (by rw [hpc']; decide)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · cases hexec
      refine ⟨?_, ?_, ?_⟩
      · simp only [upd, ↓reduceIte]
        rw [haj.1, hpc']
      · show upd u.ref.ended 0 true 0 = true
        rw [updAtSelf]
      · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]

end Gabbro.Core.Goal.M1
