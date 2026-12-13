module

public import Core.Trusted.Proofs.Ideal.TransportA

/- Transport of machine A steps between core-equivalent states, continued: application and
   execution congruence for the steps themselves, outside steps, transient runs and code steps. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Application congruence for an access step whose two events differ only in `rf` (and the ignored
    duration and authority fields): the resulting states are core-equivalent. -/
theorem apply_access_coreEquiv {s s' : State} (h : s.coreEquiv s') {c c' : Ctx} {via via' : Cap}
    {ev ev' : Event} {auth auth' : Option Msg} {dur dur' : Nat} (hc : c' = c) (hvia : via' = via)
    (hproj : { ev' with rf := none } = { ev with rf := none }) :
    ((Step.access c via ev auth dur).apply s).coreEquiv ((Step.access c' via' ev' auth' dur').apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hanswered, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced⟩ := h
  have hloc : ev'.loc = ev.loc := congrArg Event.loc hproj
  have hval : ev'.value = ev.value := congrArg Event.value hproj
  have hkind : ev'.kind = ev.kind := congrArg Event.kind hproj
  have hlabel : ev'.label = ev.label := congrArg Event.label hproj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [Step.apply, ← hcells, ← hword, ← hdurable, ← hheld, ← hdom, ← hstartDom, ← hended,
      ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt, ← hacquiredDom, ← hnextTicket,
      ← hserving, ← hticket, ← hdurRegion, ← hcreator, ← hspawner, ← hreceived, ← hanswered,
      ← hprompted, ← hasked, ← haskedBy, ← hmarked, List.map_append, List.map_cons, List.map_nil,
      hc, hvia, hloc, hval, hkind, hlabel] <;>
    first
      | rfl
      | exact List.Perm.refl _
      | assumption
      | (apply List.Perm.append <;> first
          | rfl
          | exact List.Perm.refl _
          | assumption
          | (apply List.singleton_perm_singleton.mpr; first | rfl | exact hproj | exact hproj.symm |
              simp only [hc, hloc, hval, hvia, ← hdom, ← hword]))
      | (split <;> split <;> dsimp only [↓reduceIte] <;> first
          | rfl
          | exact List.Perm.refl _
          | assumption
          | (apply List.Perm.append <;> first
              | rfl
              | exact List.Perm.refl _
              | assumption
              | (apply List.singleton_perm_singleton.mpr;
                  simp only [hc, hloc, hval, hvia, ← hdom, ← hword])))

/-- Application congruence: untimed-equal steps (never a tick on the source side) applied to
    core-equivalent states give core-equivalent states. -/
theorem apply_coreEquiv {s s' : State} (h : s.coreEquiv s') {r r' : Step}
    (hU : r'.untimed = r.untimed) (htick : ∀ c d, r ≠ .tick c d) :
    (r.apply s).coreEquiv (r'.apply s') := by
  have hcore := h
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hanswered, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced⟩ := h
  cases r <;> cases r' <;> simp only [Step.untimed, ↓reduceCtorEq] at hU <;>
    first
      | exact (htick _ _ rfl).elim
      | (injection hU with h1 h2 h3 h4; exact apply_access_coreEquiv hcore h1 h2 h3)
      | (try cases hU;
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            dsimp only [Step.apply, State.keeps, ← hcells, ← hword, ← hdurable, ← hheld, ← hdom,
              ← hstartDom, ← hended, ← hstarted, ← helapsed, ← hlocks, ← hlockRank, ← hacquiredAt,
              ← hacquiredDom, ← hnextTicket, ← hserving, ← hticket, ← hdurRegion, ← hcreator,
              ← hspawner, ← hreceived, ← hanswered, ← hprompted, ← hasked, ← haskedBy, ← hmarked,
              List.map_append, List.map_cons, List.map_nil] <;>
            first
              | rfl
              | exact List.Perm.refl _
              | assumption
              | (apply List.Perm.append <;> first | rfl | exact List.Perm.refl _ | assumption)
              | (apply List.Perm.filter <;> assumption)
              | (apply List.Perm.map <;> assumption)
              | (split <;> split <;> dsimp only [↓reduceIte] <;> first
                  | rfl
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.Perm.append <;> first | rfl | exact List.Perm.refl _ | assumption)
                  | (apply List.Perm.filter <;> assumption)))

/-- Application of an optional step between core-equivalent states. -/
theorem applyOpt_coreEquiv {s s' : State} (h : s.coreEquiv s') {r r' : Option Step}
    (hU : r'.map Step.untimed = r.map Step.untimed) (htick : ∀ c d, r ≠ some (.tick c d)) :
    (applyOpt s r).coreEquiv (applyOpt s' r') := by
  cases r <;> cases r' <;> simp only [applyOpt, Option.map_none, Option.map_some] at hU ⊢ <;>
    first
      | exact h
      | exact apply_coreEquiv h hU (fun c d hd => htick c d (by rw [hd]))
      | simp only [↓reduceCtorEq] at hU

/-- Charging a duration to a domain preserves core equivalence at the same duration. -/
theorem tick_coreEquiv {s s' : State} (h : s.coreEquiv s') (c : Ctx) (d : Nat) :
    (s.charge c d).coreEquiv (s'.charge c d) := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hanswered, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [State.charge] <;>
    first
      | rfl
      | exact List.Perm.refl _
      | (apply upd_congr helapsed (congrFun hdom c); rw [congrFun hdom c, congrFun helapsed])

/-- The outside steps transport between core-equivalent states. -/
theorem outsideStep_congr {decl : Decl} {hw : Hw} {a b : State} (h : a.coreEquiv b)
    {conf : Ctx → Bool} {faults crashes : Bool} {r : Step}
    (hout : OutsideStep decl hw conf faults crashes a r) :
    OutsideStep decl hw conf faults crashes b r := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hanswered, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced⟩ := h
  cases r <;> simp only [OutsideStep] at hout ⊢
  · obtain ⟨hdecl, hdur, hkind, hexec, hlabel, hreg, hdisj, hfree, hrange, hlayout, hpage, hbound⟩ := hout
    refine ⟨hdecl, hdur, hkind, hexec, hlabel, ?_, ?_, ?_, hrange, hlayout, hpage, hbound⟩
    · intro bb nn hb; rw [← hdurRegion] at hb; exact hreg bb nn hb
    · intro bb cell hb; rw [← hcells] at hb; exact hdisj bb cell hb
    · intro cell hc1; rw [← hcells] at hc1; exact hfree cell hc1
  · cases hout
  · obtain ⟨hdecl, hconf, hctx, hkind, horder, hrf, hlabel, hauth, hdur, hval⟩ := hout
    refine ⟨hdecl, fun hc => ?_, hctx, hkind, horder, hrf, hlabel, hauth, hdur, hval⟩
    obtain ⟨h1, h2, h3, h4⟩ := hconf hc
    refine ⟨by rw [← hheld]; exact h1, h2, fun hm => h3 ((List.Perm.mem_iff hrevoked).mpr hm), ?_⟩
    obtain ⟨cell, hc1, hc2, h3, h4⟩ := h4
    exact ⟨cell, by rw [← hcells]; exact hc1, hc2, h3, h4⟩
  · cases hout
  · refine ⟨?_, hout.2.1, hout.2.2⟩
    rw [← hstarted]; exact hout.1
  · obtain ⟨hdecl, houtd, husable, hauth, hdev⟩ := hout
    refine ⟨hdecl, houtd, ?_, hauth, hdev⟩
    obtain ⟨h1, cell, hc1, hc2, hc3⟩ := husable
    exact ⟨by rw [← hheld]; exact h1, cell, by rw [← hcells]; exact hc1, hc2, hc3⟩
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · exact hout
  · cases hout
  · obtain ⟨hdecl, houtd, husable, hdev⟩ := hout
    refine ⟨hdecl, houtd, ?_, hdev⟩
    obtain ⟨h1, cell, hc1, hc2, hc3⟩ := husable
    exact ⟨by rw [← hheld]; exact h1, cell, by rw [← hcells]; exact hc1, hc2, hc3⟩
  · exact hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · cases hout
  · exact hout
  · cases hout
  · cases hout
  · cases hout

/-- Untimed-equal optional steps store the same words. -/
theorem stores_congr {x y : Option Step} (h : y.map Step.untimed = x.map Step.untimed) :
    Step.stores y = Step.stores x := by
  cases x <;> cases y <;> simp only [Step.stores, Step.untimed, Option.map_some, Option.map_none,
    ↓reduceCtorEq] at h ⊢ <;>
    first
      | rfl
      | (injection h with h1 h2 h3 h4 h5;
          simp only [congrArg Event.kind h3, congrArg Event.loc h3, congrArg Event.value h3])

/-- Fitting renumbered back: a choice that fits from `b` under its renumbering fits from `a`. -/
theorem fits_of_renumber {code : Code} {hw : Hw} {a b : State}
    (hperm : a.bypass.Perm b.bypass) {c : Ctx} {fw : List (Loc × Nat)} {l : Ctl} {ch : TChoice}
    (hfit : (TChoice.renumber a.bypass b.bypass ch).Fits code hw b c fw l) :
    ch.Fits code hw a c fw l := by
  cases ch with
  | stale i =>
      simp only [TChoice.renumber, TChoice.Fits] at hfit ⊢
      obtain ⟨hload, c', a', v, f, hentryb, hcond⟩ := hfit
      refine ⟨hload, c', a', v, f, ?_, hcond⟩
      by_cases hex : ∃ en, a.bypass[i]? = some en
      · obtain ⟨en, hen⟩ := hex
        have htup : en = (c', a', v, f) :=
          Option.some.inj ((staleIdx_spec hperm hen).symm.trans hentryb)
        rw [htup] at hen; exact hen
      · exfalso
        have hlt : i < a.bypass.length := by
          rw [hperm.length_eq]; exact (List.getElem?_eq_some_iff.mp hentryb).1
        exact hex ⟨a.bypass[i], List.getElem?_eq_getElem hlt⟩
  | step => exact hfit
  | redirect pc => exact hfit
  | forward i => exact hfit
  | pass => exact hfit
  | alloc base => exact hfit
  | current a => exact hfit

/-- Transient-run transport between core-equivalent states (the wall read is taken constant). -/
theorem transient_transport {code : Code} {hw : Hw} {a b : CSys} (h : a.coreEquiv b)
    {w : List (Ctx × Nat) → Nat} :
    ∀ {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w0 w' : Nat} {sc : List TChoice} {c : Ctx},
      Transient code { hw with isolated := fun _ => false, wall := w } a.ref c a.timeline fw n l w0 w' sc →
      Transient code { hw with isolated := fun _ => false, wall := fun _ => w a.timeline } b.ref c
        b.timeline fw n l w0 w' (sc.map (TChoice.renumber a.ref.bypass b.ref.bypass)) := by
  intro fw n l w0 w' sc c htr
  induction htr with
  | stop => exact Transient.stop
  | step hinstr htransient hpass hexec hclock _tail ih =>
      obtain ⟨r', hexec', huntimed, -, hclockfwd, -, -⟩ := exec_congr h.1 hexec
      have hstores := stores_congr huntimed
      rw [← hstores] at ih
      exact Transient.step hinstr htransient hpass hexec'
        (fun v hv _ => hclock v (hclockfwd v hv) rfl) ih
  | stale i hinstr hcond hbypass _tail ih =>
      refine Transient.stale (staleIdx a.ref.bypass b.ref.bypass i) hinstr hcond ?_ ih
      exact staleIdx_spec (coreEquiv_bypass h.1) hbypass
  | redirect pc' hprem _tail ih => exact Transient.redirect pc' hprem ih
  | forward i hinstr hfw haddr _tail ih => exact Transient.forward i hinstr hfw haddr ih
  | pass hinstr hpass _tail ih => exact Transient.pass hinstr hpass ih
  | alloc base hinstr _tail ih => exact Transient.alloc base hinstr ih
  | allocS base hinstr _tail ih => exact Transient.allocS base hinstr ih
  | current a' hinstr hcond _tail ih =>
      rw [coreEquiv_word h.1] at ih
      exact Transient.current a' hinstr hcond ih
  | squash hnot =>
      exact Transient.squash (fun hfit => hnot (fits_of_renumber (coreEquiv_bypass h.1) hfit))

/-- Code-step transport between core-equivalent states. -/
theorem cstep_transport {code : Code} {decl : Decl} {hw : Hw} {a b : CSys} (h : a.coreEquiv b) :
    ∀ (e' : Option CEv) (u : CSys),
      (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } a e' u) →
      ∃ e'' v, (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } b e'' v) ∧
        e'.transportOpt a.ref.bypass b.ref.bypass e'' ∧ v.coreEquiv u := by
  intro e' u hs
  obtain ⟨w, hst⟩ := hs
  have hCSys := h
  obtain ⟨href, hctl, huarch, htimeline⟩ := h
  have hcore : a.ref.coreEquiv b.ref := href
  have hstarted : a.ref.started = b.ref.started := coreEquiv_started hcore
  have hended : a.ref.ended = b.ref.ended := coreEquiv_ended hcore
  have hdom : a.ref.dom = b.ref.dom := coreEquiv_dom hcore
  have hcell : ∀ (t : Hw) (c : Ctx), t.timingCell (b.ref.dom c) = t.timingCell (a.ref.dom c) :=
    fun t c => congrArg t.timingCell (congrFun hdom.symm c)
  cases hst with
  | act hfin hout hstart hend hinstr hexec hclock =>
      rename_i u0 c0 i0 r0 l0
      obtain ⟨r', hexec', huntimed, hvis, hclockfwd, htickr, htickr'⟩ := exec_congr hcore hexec
      have happ := applyOpt_coreEquiv hcore huntimed htickr
      have hdurEq : ({ hw with isolated := fun _ => false, wall := fun _ => w a.timeline } : Hw).dur i0
            (b.uarch (({ hw with isolated := fun _ => false, wall := fun _ => w a.timeline } : Hw).timingCell
              (b.ref.dom c0))) (ctlView (b.ctl c0) i0) =
          ({ hw with isolated := fun _ => false, wall := w } : Hw).dur i0
            (a.uarch (({ hw with isolated := fun _ => false, wall := w } : Hw).timingCell
              (a.ref.dom c0))) (ctlView (a.ctl c0) i0) := by
        simp only [← huarch, ← hctl, hcell]
      refine ⟨_, _, ⟨fun _ => w a.timeline, CStep.act ?_ hout ?_ ?_ ?_ hexec' ?_⟩, ?_, ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · rw [← hstarted]; exact hstart
      · rw [← hended]; exact hend
      · rw [← hctl]; exact hinstr
      · intro v hv _; exact hclock v (hclockfwd v hv) rfl
      · exact Or.inl (by simp only [CEv.untimed, huntimed, hvis])
      · refine ⟨?_, upd_congr hctl.symm rfl rfl, ?_, ?_⟩
        · simp only [Step.apply]
          rw [hdurEq]
          exact tick_coreEquiv (state_coreEquiv_symm happ) c0 _
        · exact upd_congr huarch.symm (by simp only [hcell]) (by simp only [← huarch, ← hctl, hcell])
        · exact List.Perm.append htimeline.symm (by
            apply List.singleton_perm_singleton.mpr
            rw [hdurEq])
  | env hfin houtside =>
      rename_i u0 r0
      have hout' := outsideStep_congr hcore houtside
      have htickr : ∀ c d, r0 ≠ .tick c d := fun c d hd => by
        rw [hd] at houtside; simp only [OutsideStep] at houtside; cases houtside
      refine ⟨_, _, ⟨fun _ => w a.timeline, CStep.env ?_ hout'⟩, Or.inl rfl, ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · refine ⟨state_coreEquiv_symm (apply_coreEquiv hcore rfl htickr), ?_, huarch.symm,
          htimeline.symm⟩
        simp only [afterOutside]
        split <;> first | rfl | exact hctl.symm
  | spec hfin hout hstart hend hpc htrans =>
      rename_i u0 c0 pc0 n0 w0 sc0
      have htrans' := transient_transport hCSys htrans
      refine ⟨_, _, ⟨fun _ => w a.timeline, CStep.spec ?_ hout ?_ ?_ ?_ htrans'⟩, ?_, ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · rw [← hstarted]; exact hstart
      · rw [← hended]; exact hend
      · rw [← hctl]; exact hpc
      · refine Or.inr ⟨c0, pc0, n0, _, w0, sc0, _, rfl, ?_, rfl⟩
        simp only [hcell]
      · exact ⟨state_coreEquiv_symm hcore, hctl.symm,
          upd_congr huarch.symm (by simp only [hcell]) rfl, htimeline.symm⟩
  | noise hfin htouch =>
      refine ⟨_, _, ⟨fun _ => w a.timeline, CStep.noise ?_ htouch⟩, Or.inl rfl, ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · exact ⟨state_coreEquiv_symm hcore, hctl.symm, upd_congr huarch.symm rfl rfl,
          htimeline.symm⟩
  | glitch hfin hcpu hout hstart hend =>
      refine ⟨_, _, ⟨fun _ => w a.timeline, CStep.glitch ?_ hcpu hout ?_ ?_⟩, Or.inl rfl, ?_⟩
      · intro hfin2; apply hfin
        simp only [CodeFinal, ← hstarted, ← hended] at hfin2; exact hfin2
      · rw [← hstarted]; exact hstart
      · rw [← hended]; exact hend
      · exact ⟨state_coreEquiv_symm hcore, upd_congr hctl.symm rfl (by simp only [← hctl]),
          huarch.symm, htimeline.symm⟩

/-- Machine A's core agreement is an `equiv` of the new form: the extension clauses hold by
    `cstep_transport`. -/
theorem implOf_equiv_of_coreEquiv {code : Code} {decl : Decl} {hw : Hw} {a b : CSys}
    (h : a.coreEquiv b) :
    (implOf code decl hw).equiv a b :=
  ⟨h, cstep_transport h, cstep_transport (csys_coreEquiv_symm h)⟩

end Gabbro.Core.IdealRun
