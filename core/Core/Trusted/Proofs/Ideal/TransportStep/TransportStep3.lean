module

public import Core.Trusted.Proofs.Ideal.TransportStep.TransportStep2

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-- Code-step transport between core-equivalent states. -/
theorem cstep_transport {code : Code} {decl : Decl} {hw : Hw} {a b : CSys} (h : coreEquivCSys a b) :
    ∀ (e' : Option CEv) (u : CSys),
      (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } a e' u) →
      ∃ e'' v, (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } b e'' v) ∧
        transportOptCEv a.ref.bypass b.ref.bypass e' e'' ∧ coreEquivCSys v u := by
  intro e' u hs
  obtain ⟨w, hst⟩ := hs
  have hCSys := h
  obtain ⟨href, hctl, huarch, htimeline⟩ := h
  have hcore : coreEquivState a.ref b.ref := href
  have hstarted : a.ref.started = b.ref.started := coreEquiv_started hcore
  have hended : a.ref.ended = b.ref.ended := coreEquiv_ended hcore
  have hdom : a.ref.dom = b.ref.dom := coreEquiv_dom hcore
  have hcell : ∀ (t : Hw) (c : Ctx), t.timingCell (b.ref.dom c) = t.timingCell (a.ref.dom c) :=
    fun t c => congrArg t.timingCell (congrFun hdom.symm c)
  cases hst with
  | act hfin hout hstart hend hinstr hexec =>
      rename_i c0 i0 r0 l0
      rw [hctl] at hexec
      obtain ⟨r', hexec', huntimed, hvis, -, htickr, htickr'⟩ := exec_congr (hw := { hw with isolated := fun _ => false, wall := w }) (hw' := { hw with isolated := fun _ => false, wall := fun _ => w a.wallTimeline }) (tl := a.wallTimeline) (tl' := b.wallTimeline) rfl rfl rfl rfl rfl (by exact Eq.refl hw.zeroesFresh) rfl hcore hexec
      have happ := applyOpt_coreEquiv hcore huntimed htickr
      have hdurEq : ({ hw with isolated := fun _ => false, wall := fun _ => w a.wallTimeline } : Hw).dur i0
            (b.uarch (({ hw with isolated := fun _ => false, wall := fun _ => w a.wallTimeline } : Hw).timingCell
              (b.ref.dom c0))) (ctlView (b.ctl c0) i0) =
          ({ hw with isolated := fun _ => false, wall := w } : Hw).dur i0
            (a.uarch (({ hw with isolated := fun _ => false, wall := w } : Hw).timingCell
              (a.ref.dom c0))) (ctlView (b.ctl c0) i0) := by
        simp only [← huarch, ← hctl, hcell]
      rw [← hdurEq] at hexec'
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.act ?_ hout ?_ ?_ ?_ hexec'⟩, ?_, ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · rw [← hstarted]; exact hstart
      · rw [← hended]; exact hend
      · rw [← hctl]; exact hinstr
      · exact Or.inl (by simp only [CEv.untimed, huntimed, hvis])
      · refine ⟨?_, upd_congr hctl.symm rfl rfl, ?_, ?_⟩
        · simp only [Step.apply]
          rw [hdurEq, ← hctl]
          exact tickApply_coreEquiv (state_coreEquiv_symm happ) c0 _ i0.readsArrival
        · exact upd_congr huarch.symm (by simp only [hcell]) (by simp only [← huarch, ← hctl, hcell])
        · exact List.Perm.append htimeline.symm (by
            apply List.singleton_perm_singleton.mpr
            have hdomEq : (applyOpt b.ref r').dom c0 = (applyOpt a.ref r0).dom c0 :=
              (congrFun (coreEquiv_dom happ) c0).symm
            rw [hdurEq]
            simp only [← hctl, hdomEq])
  | @env r0 ctl0 houtside hnd =>
      have hout' := outsideStep_congr hcore houtside
      have htickr : ∀ c d rd, r0 ≠ .tick c d rd := fun c d _rd hd => by
        rw [hd] at houtside; simp only [OutsideStep] at houtside
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.env (ctl' := ctl0) hout' ⟨hnd.1, fun h => (hnd.2 h).trans (congrArg (afterOutside code r0) hctl)⟩⟩, Or.inl rfl, ?_⟩
      · refine ⟨state_coreEquiv_symm (apply_coreEquiv hcore rfl htickr), ?_, huarch.symm,
          htimeline.symm⟩
        rfl
  | spec hfin hout hstart hend hpc hbound htrans =>
      rename_i c0 pc0 n0 w0 ds0 sc0
      rcases htrans with htrans | ⟨hs1, htransp⟩
      · have htrans' := transient_transport_withRegs hCSys hctl htrans
        have hl : { a.ctl c0 with pc := pc0 } = { b.ctl c0 with pc := pc0 } := by rw [hctl]
        rw [hl] at htrans'
        have hw0 : a.uarch (({ hw with isolated := fun _ => false, wall := w } : Hw).timingCell
              (a.ref.dom c0)) =
            b.uarch (({ hw with isolated := fun _ => false, wall := fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length) } : Hw).timingCell
              (b.ref.dom c0)) := by
          simp only [← huarch, hcell]
        rw [hw0] at htrans'
        refine ⟨_, _, ⟨fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length), CStep.spec ?_ hout ?_ ?_ ?_ hbound (Or.inl htrans')⟩, ?_, ?_⟩
        · intro hfin2; apply hfin
          simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
        · rw [← hstarted]; exact hstart
        · rw [← hended]; exact hend
        · rw [← hctl]; exact hpc
        · refine Or.inr ⟨c0, pc0, n0, _, w0, sc0, _, ds0, rfl, ?_, rfl⟩
          simp only [hcell]
        · exact ⟨tick_coreEquiv (state_coreEquiv_symm hcore) c0 ds0, hctl.symm,
            upd_congr huarch.symm (by simp only [hcell]) rfl,
            List.Perm.append htimeline.symm (List.singleton_perm_singleton.mpr (by simp only [← hdom]))⟩
      · have htrans' := transient_transport_withRegs (hw := { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }) hCSys hctl htransp
        have hl : { a.ctl c0 with pc := pc0 } = { b.ctl c0 with pc := pc0 } := by rw [hctl]
        rw [hl] at htrans'
        have hw0 : a.uarch (({ hw with isolated := fun _ => false, wall := w } : Hw).timingCell
              (a.ref.dom c0)) =
            b.uarch (({ hw with isolated := fun _ => false, wall := fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length) } : Hw).timingCell
              (b.ref.dom c0)) := by
          simp only [← huarch, hcell]
        rw [hw0] at htrans'
        refine ⟨_, _, ⟨fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length), CStep.spec ?_ hout ?_ ?_ ?_ hbound (Or.inr ⟨hs1, htrans'⟩)⟩, ?_, ?_⟩
        · intro hfin2; apply hfin
          simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
        · rw [← hstarted]; exact hstart
        · rw [← hended]; exact hend
        · rw [← hctl]; exact hpc
        · refine Or.inr ⟨c0, pc0, n0, _, w0, sc0, _, ds0, rfl, ?_, rfl⟩
          simp only [hcell]
        · exact ⟨tick_coreEquiv (state_coreEquiv_symm hcore) c0 ds0, hctl.symm,
            upd_congr huarch.symm (by simp only [hcell]) rfl,
            List.Perm.append htimeline.symm (List.singleton_perm_singleton.mpr (by simp only [← hdom]))⟩
  | noise htouch =>
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.noise htouch⟩, Or.inl rfl, ?_⟩
      · exact ⟨state_coreEquiv_symm hcore, hctl.symm, upd_congr huarch.symm rfl rfl,
          htimeline.symm⟩
  | glitch hfin hcpu hout hstart hend =>
      rename_i c0 r0 v0 cap0
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.glitch (c := c0) (r := r0) (v := v0) (cap := cap0) ?_ hcpu hout ?_ ?_⟩, Or.inl (by simp only [CEv.untimed, ← hctl]), ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · rw [← hstarted]; exact hstart
      · rw [← hended]; exact hend
      · exact ⟨state_coreEquiv_symm hcore, upd_congr hctl.symm rfl (by simp only [← hctl]),
          huarch.symm, htimeline.symm⟩
  | glitchPc hfin hcpu hout hstart hend hn =>
      rename_i c0 r0 v0 cap0 npc0
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.glitchPc (c := c0) (r := r0) (v := v0) (cap := cap0) (npc := npc0) ?_ hcpu hout ?_ ?_ hn⟩, Or.inl (by simp only [CEv.untimed, ← hctl]), ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · rw [← hstarted]; exact hstart
      · rw [← hended]; exact hend
      · exact ⟨state_coreEquiv_symm hcore, upd_congr hctl.symm rfl (by simp only [← hctl]),
          huarch.symm, htimeline.symm⟩
  | undRegRead hno hv heq =>
      rename_i c0 r0 v0
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.undRegRead (c := c0) (r := r0) (v := v0)
        hno hv (by rw [← hctl]; exact heq)⟩, Or.inl (by simp only [CEv.untimed, ← hctl]), ?_⟩
      · exact ⟨state_coreEquiv_symm hcore, hctl.symm, huarch.symm, htimeline.symm⟩
  | physObsCF hno heq hnxt =>
      rename_i c0 pc0 nxt0
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.physObsCF (c := c0) (pc := pc0) (next := nxt0)
        hno (by rw [← hctl]; exact heq) hnxt⟩, Or.inl (by simp only [CEv.untimed, ← hctl]), ?_⟩
      · exact ⟨state_coreEquiv_symm hcore, hctl.symm, huarch.symm, htimeline.symm⟩
  | restore hno =>
      rename_i snap0
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.restore (snap := snap0) hno⟩, Or.inl rfl,
        ⟨apply_coreEquiv (state_coreEquiv_symm hcore) rfl (fun c d rd hd => by cases hd), rfl, rfl,
          htimeline.symm⟩⟩
  | undSet hfin hno hout hstart hend hv hn =>
      rename_i c0 r0 v0 cap0 npc0
      refine ⟨_, _, ⟨fun _ => w a.wallTimeline, CStep.undSet (c := c0) (r := r0) (v := v0)
        (cap := cap0) (npc := npc0) ?_ hno hout ?_ ?_ hv hn⟩,
        Or.inl (by simp only [CEv.untimed, ← hctl]), ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · rw [← hstarted]; exact hstart
      · rw [← hended]; exact hend
      · exact ⟨state_coreEquiv_symm hcore, upd_congr hctl.symm rfl (by simp only [← hctl]),
          huarch.symm, htimeline.symm⟩
  | clockJump hlt =>
      rename_i c0 d0
      refine ⟨_, _, ⟨fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length), CStep.clockJump ?_⟩, Or.inl rfl, ?_⟩
      · simpa only [List.drop_left, List.drop_length, List.append_nil] using hlt
      · exact ⟨state_coreEquiv_symm href, hctl.symm, huarch.symm, List.Perm.append htimeline.symm (List.singleton_perm_singleton.mpr (by simp only [← hdom]))⟩

/-- Machine A's core agreement is an `equiv` of the new form: the extension clauses hold by
    `cstep_transport`. -/
theorem implOf_equiv_of_coreEquiv {code : Code} {decl : Decl} {hw : Hw} {a b : CSys}
    (h : coreEquivCSys a b) :
    (implOf code decl hw).equiv a b :=
  ⟨h, cstep_transport h, cstep_transport (csys_coreEquiv_symm h)⟩



end Gabbro.Core.IdealRun
