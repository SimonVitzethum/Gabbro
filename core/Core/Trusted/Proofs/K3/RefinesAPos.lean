module

public import Core.Trusted.Proofs.K3.RefinesASteps
public import Core.Trusted.Proofs.K3.A.SegA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The A leg of `RefinesIdeal` for `M0` at `p0`, proved positively: a run groups into the sending
  instruction as one unit (the send, any middle steps — receives the jump cannot read, write-backs,
  noise, transient runs — and the jump), single environment steps, and a suspended beginning when
  a crash or the end of the run intervenes. Middle steps are shown and count not.
-/

/-- Every run at `p0` from an invariant state groups into ideal units and environment steps. -/
theorem refines_p0_aux {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ (ls : List (Option (impl M0 p0 h).Label)) {s t : CSys}, P0Inv s →
      Path (impl M0 p0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s obs t' ∧
        (impl M0 p0 h).equiv t' t ∧ Hoist (impl M0 p0 h) obs (ls.filter (impl M0 p0 h).shown) ∧
        P0Inv t' := by
  have key : ∀ (N : Nat) (ls : List (Option (impl M0 p0 h).Label)) {s t : CSys},
      ls.length = N → P0Inv s → Path (impl M0 p0 h) (fun _ _ => True) s ls t →
      ∃ t' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t') [] s obs t' ∧
        (impl M0 p0 h).equiv t' t ∧ Hoist (impl M0 p0 h) obs (ls.filter (impl M0 p0 h).shown) ∧
        P0Inv t' := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
        intro ls s t hlen hu hpath
        rcases Path.inv hpath with ⟨rfl, rfl⟩ | ⟨l', u, ls', hls, hstep, -, hpathrest⟩
        · exact ⟨s, [], IRun.nil (M := impl M0 p0 h) (E := fun c => ¬ Done (impl M0 p0 h) c s) s (by intro c hc; exact absurd hc List.not_mem_nil), impl_lawful.1 s, Hoist.refl [],
            hu⟩
        · subst hls
          obtain ⟨hu', hform, hsendPc, hjumpPc, -, -, -⟩ :=
            implStep_p0_class hf hc hu hstep
          have hlen' : ls'.length < N := by
            have e1 : (l' :: ls').length = ls'.length + 1 :=
              @List.length_cons _ l' ls'
            omega
          have ihmain : ∀ (ls'' : List (Option (impl M0 p0 h).Label)) {s' t' : CSys},
              ls''.length < N → P0Inv s' →
              Path (impl M0 p0 h) (fun _ _ => True) s' ls'' t' →
              ∃ t'' obs, IRun (impl M0 p0 h) (fun c => ¬ Done (impl M0 p0 h) c t'') [] s' obs t'' ∧
                (impl M0 p0 h).equiv t'' t' ∧
                Hoist (impl M0 p0 h) obs (ls''.filter (impl M0 p0 h).shown) ∧ P0Inv t'' :=
            fun ls'' _ _ hlt hu'' hp'' => ihN ls''.length hlt ls'' rfl hu'' hp''
          rcases hform with rfl | rfl | ⟨m, rfl⟩ | rfl | ⟨x, rfl⟩ |
            ⟨pc, n, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
          · -- send: the segmented unit
            have hup0 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) s [some sendLabel] u 1 :=
              UnitPath.cons hstep (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil u)
            exact seg_aux hf hc ihmain ls' hup0 (Path.nil u)
              (fun l hl => (List.not_mem_nil l hl).elim) hu hu' (hsendPc rfl).2 (by
              have e1 : ((some sendLabel :: ls') : List (Option (impl M0 p0 h).Label)).length = ls'.length + 1 :=
                @List.length_cons (Option (impl M0 p0 h).Label) (some sendLabel) ls'
              simp only [List.length_nil]
              omega) hpathrest
          · -- jump alone is a unit
            have hunit : IsUnit (impl M0 p0 h) 0 s [some jumpLabel] u :=
              ⟨List.cons_ne_nil _ _, ⟨0, UnitPath.cons hstep
                (Or.inl ⟨impl_actor_jump, impl_error_jump⟩) (.nil u), Nat.zero_le 1⟩,
                done_p0 hf hc hu' (hjumpPc rfl).2⟩
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.unit hunit) (fun c _ hc => by cases hc) hrun',
              hequiv', ?_, hinv'⟩
            exact hhoist'
          · -- receive: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_recv)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- crash: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_crash)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- write-back: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_writeBack)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- transient run: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_spec)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
          · -- noise: one environment step
            obtain ⟨t', obs', hrun', hequiv', hhoist', hinv'⟩ :=
              ihmain ls' hlen' hu' hpathrest
            refine ⟨t', _, IRun.cons (IStep.env hstep impl_actor_noise)
              (fun c hc => by cases hc) hrun', hequiv', ?_, hinv'⟩
            exact hoist_append_left hhoist'
  intro ls s t hu hpath
  exact key ls.length ls rfl hu hpath

/-- The A leg of `GabbroGoal` holds for `M0`: every accepted program (only `p0`) under rows-holding
    hardware refines its ideal run. -/
theorem k3_refinesIdealA : ∀ p h, M0.accepts p → M0.rowsHold p h →
    IdealRun.RefinesIdeal (impl M0 p h) (M0.init p) := by
  intro p h hacc hrows
  have hp0 : p = p0 := (m0_accepts_iff p).mp hacc
  subst hp0
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  refine ⟨impl_lawful, fun ls t hpath => ?_⟩
  obtain ⟨t', obs, hrun, hequiv, hhoist, -⟩ :=
    refines_p0_aux hf hc ls p0Inv_init hpath
  exact ⟨t', obs, hrun, hequiv, hhoist⟩

/-- Satisfiable: a unit of machine A with an interspersed noise step — the send, noise on the timing
    cell, and the jump group as one unit with the send as its visible step. -/
theorem impl_mid_noise_unit_erfuellbar :
    ∃ h t, M0.rowsHold p0 h ∧
      IsUnit (impl M0 p0 h) 0 (M0.init p0)
        [some sendLabel, some (noiseLabel 0 1), some jumpLabel] t := by
  obtain ⟨h, hrows, -, -, hot, -⟩ := p0_counter_hw
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hpc0 : ((M0.init p0).ctl 0).pc = 3 := by
    show ((M0.init p0).ctl 0).pc = 3
    show (Ctl.init (M0.code p0) 0).pc = 3
    simp only [Ctl.init, p0_code_entry]
  obtain ⟨s1, hstep1, hpc1, hinv1, -⟩ := send_step_exists hf hc p0Inv_init hpc0
  obtain ⟨s2, hstep2, hs2eq, hinv2⟩ :=
    noise_step_exists hf hc hinv1 (cell := 0) (w := 1) (hot 0)
  have hpc2 : (s2.ctl 0).pc = 4 := by
    rw [hs2eq]
    exact hpc1
  obtain ⟨s3, hstep3, hpc3, hinv3, -⟩ := jump_step_exists hf hc hinv2 hpc2
  have hup1 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) (M0.init p0) [some sendLabel] s1 1 :=
    UnitPath.cons hstep1 (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil s1)
  have hcontribNoise : (if (impl M0 p0 h).visible (some (noiseLabel 0 1)) &&
      !((impl M0 p0 h).midCan s1 (some (noiseLabel 0 1)) 0) then 1 else 0) = 0 := by
    rw [impl_visible_noise, impl_mid_noise_pc1 hf hc hinv1 hpc1]
    rfl
  have hup2 := UnitPath.append_step hup1 hstep2
    (show unitPred h 0 s1 (some (noiseLabel 0 1)) from
      Or.inr ⟨impl_actor_noise,
        Or.inr (Or.inr (Or.inr (impl_mid_noise_pc1 hf hc hinv1 hpc1)))⟩)
  have hup2 := hcontribNoise ▸ hup2
  have hcontribJump : (if (impl M0 p0 h).visible (some jumpLabel) &&
      !((impl M0 p0 h).midCan s2 (some jumpLabel) 0) then 1 else 0) = 0 := rfl
  have hup3 := UnitPath.append_step hup2 hstep3
    (show unitPred h 0 s2 (some jumpLabel) from
      Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
  have hup3 := hcontribJump ▸ hup3
  exact ⟨h, s3, hrows, List.cons_ne_nil _ _, ⟨1, hup3, le_refl 1⟩,
    done_p0 hf hc hinv3 hpc3⟩

end Gabbro.Core.Goal
