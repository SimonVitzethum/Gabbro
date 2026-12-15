module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.SjSeg

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The A leg of `RefinesIdeal` at `p_spawnjoin` (assignment K3-W6b): every run
  of `impl` from an `SjInv` state groups into single-instruction units
  (context `0`'s `const`, sends, spawn and join, context `1`'s stop), the
  sending tail as a segmented unit (`SjSeg`), and single environment steps.
-/

/-- Every run at `p_spawnjoin` from an invariant state groups into ideal units
    and environment steps. -/
theorem sj_refines_aux {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (impl M p_spawnjoin h).Label)) {s t : CSys}, SjInv s →
      Path (impl M p_spawnjoin h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p_spawnjoin h) (fun c => ¬ Done (impl M p_spawnjoin h) c t')
          [] s obs t' ∧ (impl M p_spawnjoin h).equiv t' t ∧
        Hoist (impl M p_spawnjoin h) obs (ls.filter (impl M p_spawnjoin h).shown) ∧
        SjInv t' := by
  have key : ∀ (N : Nat) (ls : List (Option (impl M p_spawnjoin h).Label))
      {s t : CSys}, ls.length = N → SjInv s →
      Path (impl M p_spawnjoin h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M p_spawnjoin h) (fun c => ¬ Done (impl M p_spawnjoin h) c t')
          [] s obs t' ∧ (impl M p_spawnjoin h).equiv t' t ∧
        Hoist (impl M p_spawnjoin h) obs (ls.filter (impl M p_spawnjoin h).shown) ∧
        SjInv t' := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
        intro ls s t hlen hu hpath
        rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
        · exact ⟨s, [], IRun.nil (M := impl M p_spawnjoin h)
            (E := fun c => ¬ Done (impl M p_spawnjoin h) c s) s
            (by intro c hc; exact absurd hc List.not_mem_nil), impl_lawful.1 s,
            Hoist.refl [], hu⟩
        · subst hls
          obtain ⟨hu', hlform, hpcfact⟩ := implStep_sj_class hE hf hc hu hstep
          have hlen' : ls'.length < N := by
            simp only [List.length_cons] at hlen
            omega
          have ihmain : ∀ (ls'' : List (Option (impl M p_spawnjoin h).Label))
              {s' tend : CSys}, ls''.length < N → SjInv s' →
              Path (impl M p_spawnjoin h) (fun _ _ => True) s' ls'' tend →
              ∃ t' obs, IRun (impl M p_spawnjoin h)
                  (fun c => ¬ Done (impl M p_spawnjoin h) c t') [] s' obs t' ∧
                (impl M p_spawnjoin h).equiv t' tend ∧
                Hoist (impl M p_spawnjoin h) obs
                  (ls''.filter (impl M p_spawnjoin h).shown) ∧ SjInv t' :=
            fun ls'' _ _ hlt hu'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hp''
          rcases hpcfact with ⟨hlab, hpc1⟩ | ⟨hlab, hpc1⟩ | ⟨hlab, -, hpc1⟩ |
            ⟨hlab, -, hpc1⟩ | ⟨hlab, -, -, -, -⟩ | ⟨c, m, hlab, -⟩ | ⟨hlab, -, -⟩ |
            ⟨x, hlab, -⟩ | ⟨c, pc, n, sc, ds, hlab, -⟩ | ⟨cell, wt, hlab, -⟩
          · -- silent instruction (const or jump) alone is a unit
            subst hlab
            have hDone : Done (impl M p_spawnjoin h) 0 u :=
              sj_done0 hE hf hc hu' (by
                rcases hpc1 with ⟨-, hpcv⟩ | ⟨-, hpcv⟩ | ⟨-, hpcv⟩
                · exact Or.inl hpcv
                · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
                  exact hpcv
                · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
                  exact hpcv)
            have hup2 : UnitPath (impl M p_spawnjoin h) 0
                (FamB.f1UnitPred M p_spawnjoin h 0) s [some FamB.f1JumpLabel] u
                (0 + (if (impl M p_spawnjoin h).visible (some FamB.f1JumpLabel) &&
                  !((impl M p_spawnjoin h).midCan s (some FamB.f1JumpLabel) 0) then 1
                  else 0)) :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_spawnjoin h 0 s (some FamB.f1JumpLabel) from
                  Or.inl ⟨FamB.impl_actor_jump, FamB.impl_error_jump⟩) (UnitPath.nil u)
            have hcontrib : (if (impl M p_spawnjoin h).visible (some FamB.f1JumpLabel) &&
                !((impl M p_spawnjoin h).midCan s (some FamB.f1JumpLabel) 0) then 1
                else 0) = 0 := rfl
            have hup : UnitPath (impl M p_spawnjoin h) 0
                (FamB.f1UnitPred M p_spawnjoin h 0) s [some FamB.f1JumpLabel] u 0 :=
              hcontrib ▸ hup2
            have hunit : IsUnit (impl M p_spawnjoin h) 0 s [some FamB.f1JumpLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨0, hup, Nat.zero_le 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- send: single unit, or the segmented tail at 6 and 9
            subst hlab
            have hup : UnitPath (impl M p_spawnjoin h) 0
                (FamB.f1UnitPred M p_spawnjoin h 0) s [some sjSendLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_spawnjoin h 0 s (some sjSendLabel) from
                  Or.inl ⟨sj_actor_send, sj_error_send⟩) (UnitPath.nil u)
            rcases hpc1 with ⟨hpcu, hpcv⟩ | ⟨hpcu, hpcv⟩ | ⟨hpcu, hpcv⟩ | ⟨hpcu, hpcv⟩
            · have hDone : Done (impl M p_spawnjoin h) 0 u :=
                sj_done0 hE hf hc hu' (by
                  apply Or.inr; apply Or.inl; exact hpcv)
              have hunit : IsUnit (impl M p_spawnjoin h) 0 s [some sjSendLabel] u :=
                ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
              obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
                ihmain ls' hlen' hu' hpathrest
              refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
                hequiv', ?_, hinv'⟩
              exact FamB.hoist_append_left hhoist'
            · have hDone : Done (impl M p_spawnjoin h) 0 u :=
                sj_done0 hE hf hc hu' (by
                  apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; exact hpcv)
              have hunit : IsUnit (impl M p_spawnjoin h) 0 s [some sjSendLabel] u :=
                ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
              obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
                ihmain ls' hlen' hu' hpathrest
              refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
                hequiv', ?_, hinv'⟩
              exact FamB.hoist_append_left hhoist'
            · obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
                sj_seg_tail_aux (omObs := []) (omLabels := []) hE hf hc ihmain ls' hup
                  (OmRun4.nil [0] u) rfl rfl hu'
                  (Or.inl hpcv) (by
                    have h2 : (some sjSendLabel :: ls').length = ls'.length + 1 := rfl
                    simp only [List.length_nil, Nat.zero_add]
                    omega) hpathrest
              refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
              exact hhoist'
            · obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
                sj_seg_tail_aux (omObs := []) (omLabels := []) hE hf hc ihmain ls' hup
                  (OmRun4.nil [0] u) rfl rfl hu'
                  (Or.inr hpcv) (by
                    have h2 : (some sjSendLabel :: ls').length = ls'.length + 1 := rfl
                    simp only [List.length_nil, Nat.zero_add]
                    omega) hpathrest
              refine ⟨t', obs', hrun', hequiv', ?_, hinv'⟩
              exact hhoist'
          · -- spawn alone is a unit
            subst hlab
            have hDone : Done (impl M p_spawnjoin h) 0 u :=
              sj_done0 hE hf hc hu' (by
                apply Or.inr; apply Or.inr; apply Or.inl; exact hpc1)
            have hup : UnitPath (impl M p_spawnjoin h) 0
                (FamB.f1UnitPred M p_spawnjoin h 0) s [some sjSpawnLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_spawnjoin h 0 s (some sjSpawnLabel) from
                  Or.inl ⟨sj_actor_spawn, sj_error_spawn⟩) (UnitPath.nil u)
            have hunit : IsUnit (impl M p_spawnjoin h) 0 s [some sjSpawnLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- join alone is a unit
            subst hlab
            have hDone : Done (impl M p_spawnjoin h) 0 u :=
              sj_done0 hE hf hc hu' (by
                apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
                exact hpc1)
            have hup : UnitPath (impl M p_spawnjoin h) 0
                (FamB.f1UnitPred M p_spawnjoin h 0) s [some sjJoinLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_spawnjoin h 0 s (some sjJoinLabel) from
                  Or.inl ⟨sj_actor_join, sj_error_join⟩) (UnitPath.nil u)
            have hunit : IsUnit (impl M p_spawnjoin h) 0 s [some sjJoinLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, hDone⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- context 1's stop alone is a unit
            subst hlab
            have hup : UnitPath (impl M p_spawnjoin h) 1
                (FamB.f1UnitPred M p_spawnjoin h 1) s [some sjEndLabel] u 1 :=
              UnitPath.cons hstep
                (show FamB.f1UnitPred M p_spawnjoin h 1 s (some sjEndLabel) from
                  Or.inl ⟨sj_actor_end, sj_error_end⟩) (UnitPath.nil u)
            have hunit : IsUnit (impl M p_spawnjoin h) 1 s [some sjEndLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨1, hup, le_refl 1⟩, sj_done1 hE hf hc hu'⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- receive: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep sj_actor_recv)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- crash: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep sj_actor_crash)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- write-back: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep sj_actor_writeBack)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- transient run: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep sj_actor_spec)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
          · -- noise: one environment step
            subst hlab
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep FamB.impl_actor_noise)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact FamB.hoist_append_left hhoist'
  intro ls s t hu hpath
  exact key ls.length ls rfl hu hpath

/-- The A leg of `RefinesIdeal` (LegsGoal:38, first conjunct) at `p_spawnjoin`,
    under the elaboration pinning and the rows of the program. -/
theorem k3m1_spawnjoin_refinesIdealA {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_spawnjoin h) :
    IdealRun.RefinesIdeal (impl M p_spawnjoin h) (M.init p_spawnjoin) := by
  obtain ⟨hf, hc⟩ := pSpawnJoin_rowsHold_faultfree hE hrows
  refine ⟨impl_lawful, fun ls t hpath => ?_⟩
  have hinit : SjInv (M.init p_spawnjoin) := by
    show SjInv (codeInit (M.code p_spawnjoin) (domainsOfText p_spawnjoin)
      (durableOfText p_spawnjoin))
    rw [pSpawnJoin_code_of hE, pSpawnJoin_text.2.2.2.2]
    exact sjInv_init
  obtain ⟨t', obs, hrun, hequiv, hhoist, -⟩ :=
    sj_refines_aux hE hf hc ls hinit hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩

end Gabbro.Core.Goal.M1
