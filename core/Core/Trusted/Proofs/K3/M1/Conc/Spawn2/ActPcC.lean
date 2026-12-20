module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ActPcA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The successor address after a send of context `0` at address `6` of `p_preempt`
  (assignment K3-W6), factored out of `ActPcA` for the file size limit.
-/

theorem pm_act_send6_pc {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w rd)) v) :
    (v.ctl 0).pc = 10 ∧ (v.ctl 2).pc = (u.ctl 2).pc ∧ v.ref.spawner 2 = u.ref.spawner 2 ∧
      v.ref.ended 0 = u.ref.ended 0 := by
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)
    · rw [pm_send6_step_eq hu hpc'] at hexec
      cases hexec
      refine ⟨?_, rfl, rfl, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 10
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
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
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hE1 <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hE1.2.1; cases hr)
                · have hpcf := hF.1
                  simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hF <;> first | exact absurd hpcf (by rw [hpc']; decide) | (obtain ⟨_, hr⟩ := hF.2.1; cases hr)
      · simp only [Option.some.injEq, Step.send.injEq, Msg.mk.injEq, Step.spawn.injEq,
          Step.preempt.injEq, Step.endCtx.injEq, reduceCtorEq, eq_self_iff_true, and_true, true_and,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((2 : Nat) = 0) by omega, and_false, false_and] at hR <;> exact absurd hR.1 (by decide)

end Gabbro.Core.Goal.M1
