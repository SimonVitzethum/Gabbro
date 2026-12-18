module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.PmSeg2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The A leg of `RefinesIdeal` at `p_preempt` (assignment K3-W6b): every run of
  `impl` from a `PmInv` state groups into single-instruction units (context
  `0`'s consts, sends, spawn and stop, context `2`'s jump), the preempt unit
  of context `0` and the sending unit of context `2` as segmented units, and
  single environment steps.
-/

/-- Every run at `p_preempt` from an invariant state groups into ideal units
    and environment steps. -/
theorem pm_refines_aux {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (impl M p_preempt h).Label)) {s t : CSys}, PmInv s →
      Path (impl M p_preempt h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c t')
          [] s obs t' ∧ (impl M p_preempt h).equiv t' t ∧
        Hoist (impl M p_preempt h) obs (ls.filter (impl M p_preempt h).shown) ∧
        PmInv t' := by
  have key : ∀ (N : Nat) (ls : List (Option (impl M p_preempt h).Label))
      {s t : CSys}, ls.length = N → PmInv s →
      Path (impl M p_preempt h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p_preempt h) (fun c => ¬ Done (impl M p_preempt h) c t')
          [] s obs t' ∧ (impl M p_preempt h).equiv t' t ∧
        Hoist (impl M p_preempt h) obs (ls.filter (impl M p_preempt h).shown) ∧
        PmInv t' := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
        intro ls s t hlen hu hpath
        rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
        · exact ⟨s, [], IRun.nil (M := impl M p_preempt h)
            (E := fun c => ¬ Done (impl M p_preempt h) c s) s
            (by intro c hc; exact absurd hc List.not_mem_nil), impl_lawful.1 s,
            Hoist.refl [], hu⟩
        · subst hls
          obtain ⟨hu', hlform, hpcfact⟩ := implStep_pm_class hE hf hc hu hstep
          have hlen' : ls'.length < N := by
            simp only [List.length_cons] at hlen
            omega
          have ihmain : ∀ (ls'' : List (Option (impl M p_preempt h).Label))
              {s' tend : CSys}, ls''.length < N → PmInv s' →
              Path (impl M p_preempt h) (fun _ _ => True) s' ls'' tend →
              ∃ t' obs, IRun (impl M p_preempt h)
                  (fun c => ¬ Done (impl M p_preempt h) c t') [] s' obs t' ∧
                (impl M p_preempt h).equiv t' tend ∧
                Hoist (impl M p_preempt h) obs
                  (ls''.filter (impl M p_preempt h).shown) ∧ PmInv t' :=
            fun ls'' _ _ hlt hu'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hp''
          rcases hpcfact with ⟨hlab, hpc1, -, -, -⟩ | ⟨hlab, -, hpcv, -⟩ |
            ⟨hlab, -, hpcv, -⟩ | ⟨hlab, -, hpcv, -⟩ |             ⟨hlab, -, hvpc5, -, -, -⟩ |
            ⟨hlab, -, hpcv, -, -, -⟩ | ⟨hlab, -, hvpc9, hst2f, hend2f, hvpc0keep⟩ |
            ⟨hlab, -, hvpc8, -, -, -⟩ | ⟨c, m, hlab, -⟩ | ⟨hlab, -, -⟩ |
            ⟨x, hlab, -⟩ | ⟨c, pc, n, sc, ds, hlab, -⟩ | ⟨cell, wt, hlab, -⟩ |
            ⟨x, hlab, -⟩
          · -- silent instruction (const) alone is a unit
            subst hlab
            have hDone : Done (impl M p_preempt h) 0 u :=
              pm_done0 hE hf hc hu' (by
                rcases hpc1 with ⟨-, hpcv⟩ | ⟨-, hpcv⟩
                · exact Or.inl hpcv
                · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
                  exact hpcv)
            have hup2 : UnitPath (impl M p_preempt h) 0
                (FamB.f1UnitPred M p_preempt h 0) s [some FamB.f1JumpLabel] u
                (0 + (if (impl M p_preempt h).visible (some FamB.f1JumpLabel) &&
                  !((impl M p_preempt h).midCan s (some FamB.f1JumpLabel) 0) then 1
                  else 0)) :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 0 s (some FamB.f1JumpLabel) from
                  Or.inl ⟨FamB.impl_actor_jump, FamB.impl_error_jump⟩) (UnitPath.nil u)
            have hcontrib : (if (impl M p_preempt h).visible (some FamB.f1JumpLabel) &&
                !((impl M p_preempt h).midCan s (some FamB.f1JumpLabel) 0) then 1
                else 0) = 0 := rfl
            have hup : UnitPath (impl M p_preempt h) 0
                (FamB.f1UnitPred M p_preempt h 0) s [some FamB.f1JumpLabel] u 0 :=
              hcontrib ▸ hup2
            have hunit : IsUnit (impl M p_preempt h) 0 s [some FamB.f1JumpLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨0, hup, Nat.zero_le 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- first send alone is a unit
            subst hlab
            have hDone : Done (impl M p_preempt h) 0 u :=
              pm_done0 hE hf hc hu' (by
                apply Or.inr; apply Or.inl; exact hpcv)
            have hup : UnitPath (impl M p_preempt h) 0
                (FamB.f1UnitPred M p_preempt h 0) s [some pmSendALabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 0 s (some pmSendALabel) from
                  Or.inl ⟨pm_actor_sendA, pm_error_sendA⟩) (UnitPath.nil u)
            have hunit : IsUnit (impl M p_preempt h) 0 s [some pmSendALabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- second send alone is a unit
            subst hlab
            have hDone : Done (impl M p_preempt h) 0 u :=
              pm_done0 hE hf hc hu' (by
                apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
                exact hpcv)
            have hup : UnitPath (impl M p_preempt h) 0
                (FamB.f1UnitPred M p_preempt h 0) s [some pmSendBLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 0 s (some pmSendBLabel) from
                  Or.inl ⟨pm_actor_sendB, pm_error_sendB⟩) (UnitPath.nil u)
            have hunit : IsUnit (impl M p_preempt h) 0 s [some pmSendBLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- spawn alone is a unit
            subst hlab
            have hDone : Done (impl M p_preempt h) 0 u :=
              pm_done0 hE hf hc hu' (by
                apply Or.inr; apply Or.inr; apply Or.inl; exact hpcv)
            have hup : UnitPath (impl M p_preempt h) 0
                (FamB.f1UnitPred M p_preempt h 0) s [some pmSpawnLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 0 s (some pmSpawnLabel) from
                  Or.inl ⟨pm_actor_spawn, pm_error_spawn⟩) (UnitPath.nil u)
            have hunit : IsUnit (impl M p_preempt h) 0 s [some pmSpawnLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- preempt: the segmented unit of context 0
            subst hlab
            have hup : UnitPath (impl M p_preempt h) 0
                (FamB.f1UnitPred M p_preempt h 0) s [some pmPreemptLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 0 s (some pmPreemptLabel) from
                  Or.inl ⟨pm_actor_preempt, pm_error_preempt⟩) (UnitPath.nil u)
            have h2len : (some pmPreemptLabel :: ls').length = ls'.length + 1 := rfl
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              pm_seg_preempt_aux (susp := []) (omObs := []) (omLabels := []) hE hf hc
                ihmain ls' (fun c hc => absurd hc List.not_mem_nil) hup
                (OmRun4.nil [0] u) rfl rfl hu' hvpc5 (by
                  have h2 : (some pmPreemptLabel :: ls').length = ls'.length + 1 := rfl
                  simp only [List.length_nil, Nat.zero_add]
                  omega) hpathrest
            refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- stop alone is a unit
            subst hlab
            have hDone : Done (impl M p_preempt h) 0 u :=
              pm_done0 hE hf hc hu' (by
                apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
                exact hpcv)
            have hup : UnitPath (impl M p_preempt h) 0
                (FamB.f1UnitPred M p_preempt h 0) s [some pmEnd0Label] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 0 s (some pmEnd0Label) from
                  Or.inl ⟨pm_actor_end0, pm_error_end0⟩) (UnitPath.nil u)
            have hunit : IsUnit (impl M p_preempt h) 0 s [some pmEnd0Label] u :=
              ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- context 2's send: the segmented unit of context 2
            subst hlab
            have hpc0eq : (s.ctl 0).pc = 7 := by
              rcases hu.2.1 with h | h | h | h | h | h | h
              · exfalso
                exact Bool.false_ne_true ((hu.2.2.1 (Or.inl h)).symm.trans hst2f)
              · exfalso
                exact Bool.false_ne_true
                  ((hu.2.2.1 (Or.inr (Or.inl h))).symm.trans hst2f)
              · exfalso
                exact Bool.false_ne_true
                  ((hu.2.2.1 (Or.inr (Or.inr h))).symm.trans hst2f)
              · exact h
              · exfalso
                exact Bool.false_ne_true (hend2f.symm.trans (hu.2.2.2.1 (Or.inl h)))
              · exfalso
                exact Bool.false_ne_true
                  (hend2f.symm.trans (hu.2.2.2.1 (Or.inr (Or.inl h))))
              · exfalso
                exact Bool.false_ne_true
                  (hend2f.symm.trans (hu.2.2.2.1 (Or.inr (Or.inr h))))
            have hup : UnitPath (impl M p_preempt h) 2
                (FamB.f1UnitPred M p_preempt h 2) s [some pmSendCLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 2 s (some pmSendCLabel) from
                  Or.inl ⟨pm_actor_sendC, pm_error_sendC⟩) (UnitPath.nil u)
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              pm_seg_send2_aux (omObs := []) (omLabels := []) hE hf hc ihmain ls' hup
                (OmRun4.nil [2] u) rfl rfl hu' hvpc9 (hvpc0keep.trans hpc0eq) (by
                  have h2 : (some pmSendCLabel :: ls').length = ls'.length + 1 := rfl
                  simp only [List.length_nil, Nat.zero_add]
                  omega) hpathrest
            refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- context 2's jump alone is a unit
            subst hlab
            have hup : UnitPath (impl M p_preempt h) 2
                (FamB.f1UnitPred M p_preempt h 2) s [some pmJump2Label] u
                (0 + (if (impl M p_preempt h).visible (some pmJump2Label) &&
                  !((impl M p_preempt h).midCan s (some pmJump2Label) 2) then 1
                  else 0)) :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_preempt h 2 s (some pmJump2Label) from
                  Or.inl ⟨pm_actor_jump2, pm_error_jump2⟩) (UnitPath.nil u)
            have hcontrib : (if (impl M p_preempt h).visible (some pmJump2Label) &&
                !((impl M p_preempt h).midCan s (some pmJump2Label) 2) then 1
                else 0) = 0 := rfl
            have hup0 : UnitPath (impl M p_preempt h) 2
                (FamB.f1UnitPred M p_preempt h 2) s [some pmJump2Label] u 0 :=
              hcontrib ▸ hup
            have hunit : IsUnit (impl M p_preempt h) 2 s [some pmJump2Label] u :=
              ⟨List.cons_ne_nil _ _, ⟨0, hup0, Nat.zero_le 1⟩,
                pm_done2 hE hf hc hu' (Or.inl hvpc8)⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- receive: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep pm_actor_recv)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- crash: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep pm_actor_crash)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- write-back: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep pm_actor_writeBack)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- transient run: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep pm_actor_spec)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- noise: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep FamB.impl_actor_noise)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- drain: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep pm_actor_drain)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
  intro ls s t hu hpath
  exact key ls.length ls rfl hu hpath

/-- The A leg of `RefinesIdeal` (LegsGoal:38, first conjunct) at `p_preempt`,
    under the elaboration pinning and the rows of the program. -/
theorem k3m1_preempt_refinesIdealA {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_preempt h) :
    IdealRun.RefinesIdeal (impl M p_preempt h) (M.init p_preempt) := by
  obtain ⟨hf, hc⟩ := pPreempt_rowsHold_faultfree hE hrows
  refine ⟨impl_lawful, fun ls t hpath => ?_⟩
  have hinit : PmInv (M.init p_preempt) := by
    show PmInv (codeInit (M.code p_preempt) (domainsOfText p_preempt)
      (durableOfText p_preempt))
    rw [pPreempt_code_of hE, pPreempt_text.2.2.2.2]
    exact pmInv_init
  obtain ⟨t', obs, hrun, hequiv, hhoist, -⟩ :=
    pm_refines_aux hE hf hc ls hinit hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩

end Gabbro.Core.Goal.M1
