module

public import Core.Trusted.Proofs.Ideal.TransportStep
public import Core.Trusted.Proofs.Ideal.TransportStepB
public import Core.Trusted.Proofs.AB.Run.Spec

/- Transport of machine A steps between core-equivalent states, continued: charging, outside
   steps, transient runs and code steps. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Application congruence at a canonical step. -/
theorem apply_canon_self {s s' : State} (h : coreEquivState s s') {t : Step}
    (hnorm : Step.untimed t = t) :
    coreEquivState (t.apply s) (t.apply s') := by
  cases hhalf : halfA t <;> cases hq : quarterB t <;>
    first
      | exact apply_canon_b1 h hhalf hnorm
      | exact apply_canon_b2a h hhalf hq hnorm
      | exact apply_canon_b2b h hhalf hq hnorm
/-- Application congruence: untimed-equal steps (never a tick on the source side) applied to
    core-equivalent states give core-equivalent states. -/
theorem apply_coreEquiv {s s' : State} (h : coreEquivState s s') {r r' : Step}
    (hU : Step.untimed r' = Step.untimed r) (htick : ∀ c d rd, r ≠ .tick c d rd) :
    coreEquivState (r.apply s) (r'.apply s') := by
  have htick' : ∀ c d rd, r' ≠ .tick c d rd := by
    intro c d rd hd
    subst hd
    dsimp only [Step.untimed] at hU
    cases r <;> dsimp only [Step.untimed] at hU <;>
      first
        | (injection hU with hc; exact htick _ _ _ (by rw [← hc]))
        | (injection hU)
  have hcanon : Step.ofUntimed (Step.untimed r) = Step.ofUntimed (Step.untimed r') :=
    congrArg Step.ofUntimed hU.symm
  have hA := apply_canon h htick
  have hA' := apply_canon (state_coreEquiv_symm h) htick'
  have hB := apply_canon_self (state_coreEquiv_symm h)
    (t := Step.ofUntimed (Step.untimed r')) (untimed_ofUntimed_untimed r')
  rw [hcanon] at hA
  exact state_coreEquiv_trans hA (state_coreEquiv_trans hB (state_coreEquiv_symm hA'))
/-- Application of an optional step between core-equivalent states. -/
theorem applyOpt_coreEquiv {s s' : State} (h : coreEquivState s s') {r r' : Option Step}
    (hU : r'.map Step.untimed = r.map Step.untimed) (htick : ∀ c d rd, r ≠ some (.tick c d rd)) :
    coreEquivState (applyOpt s r) (applyOpt s' r') := by
  cases r <;> cases r' <;> simp only [applyOpt, Option.map_none, Option.map_some] at hU ⊢ <;>
    first
      | exact h
      | exact apply_coreEquiv h (Option.some.inj hU) (fun c d rd hd => htick c d rd (by rw [hd]))
      | (injection hU)


open Gabbro.Core.Goal
/-- Charging a duration to a domain preserves core equivalence at the same duration. -/
theorem tick_coreEquiv {s s' : State} (h : coreEquivState s s') (c : Ctx) (d : Nat) :
    coreEquivState (s.charge c d) (s'.charge c d) := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try dsimp only [hshapeLab, hdevPending, hdevCache, State.charge]) <;>
    first
      | rfl
      | exact List.Perm.refl _
      | assumption
      | exact ⟨hshared, hforced⟩
      | (apply upd_congr helapsed (congrFun hdom c); rw [congrFun hdom c, congrFun helapsed])

/-- Applying a tick to core-equivalent states preserves core equivalence. -/
theorem tickApply_coreEquiv {s s' : State} (h : coreEquivState s s') (c : Ctx) (d : Nat) (rd : Bool) :
    coreEquivState ((Step.tick c d rd).apply s) ((Step.tick c d rd).apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try dsimp only [hshapeLab, hdevPending, hdevCache, Step.apply, State.charge]) <;>
    first
      | rfl
      | exact List.Perm.refl _
      | assumption
      | exact ⟨hshared, hforced⟩
      | (apply upd_congr helapsed (congrFun hdom c); rw [congrFun hdom c, congrFun helapsed])
      | (apply upd_congr harchElapsed (congrFun hdom c); rw [congrFun hdom c, congrFun harchElapsed])

/-- The outside steps transport between core-equivalent states. -/
theorem outsideStep_congr {decl : Decl} {hw : Hw} {a b : State} (h : coreEquivState a b)
    {conf : Ctx → Bool} {faults crashes : Bool} {r : Step}
    (hout : OutsideStep decl hw conf faults crashes a r) :
    OutsideStep decl hw conf faults crashes b r := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache⟩ := h
  cases r <;> unfold OutsideStep at hout ⊢
  · obtain ⟨hdecl, hdur, hshape, hkind, hpos, hexec, hlabel, hreg, hdisj, hfree, hrange, hlayout, hpage, hbound⟩ := hout
    refine ⟨hdecl, hdur, hshape, hkind, hpos, hexec, hlabel, ?_, ?_, ?_, hrange, hlayout, hpage, hbound⟩
    · intro bb nn hb; rw [← hdurRegion] at hb; exact hreg bb nn hb
    · intro bb cell hb; rw [← hcells] at hb; exact hdisj bb cell hb
    · intro cell hc1; rw [← hcells] at hc1; exact hfree cell hc1
  · cases hout
  · have hdecl := hout.1
    have hdma := hout.2.1
    have hconf := hout.2.2.1
    have hctx := hout.2.2.2.1
    have hkind := hout.2.2.2.2.1
    have horder := hout.2.2.2.2.2.1
    have hrf := hout.2.2.2.2.2.2.1
    have hlabel := hout.2.2.2.2.2.2.2.1
    have hauth := hout.2.2.2.2.2.2.2.2.1
    have hdur := hout.2.2.2.2.2.2.2.2.2.1
    have hval := hout.2.2.2.2.2.2.2.2.2.2
    refine ⟨hdecl, hdma, fun hc => ?_, hctx, hkind, horder, hrf, hlabel, hauth, hdur, ?_⟩
    · rcases hconf hc with ⟨h1, h2, h4⟩ | ⟨h2, hflush, sz, hcache, hpg, hlay⟩
      · refine Or.inl ⟨by rw [← hheld]; exact h1, h2, ?_⟩
        rcases h4 with ⟨hnotrev, cell, hc1, hc2, hpg⟩ | ⟨hflush, sz, hcache, hpg, hlay⟩
        · exact Or.inl ⟨fun hm => hnotrev ((List.Perm.mem_iff hrevoked).mpr hm), cell,
            by rw [← hcells]; exact hc1, hc2, hpg⟩
        · refine Or.inr ⟨?_, sz, (List.Perm.mem_iff hdevCache.1).mp hcache, hpg, ?_⟩
          · rcases hflush with hio | hnotrev
            · exact Or.inl hio
            · exact Or.inr (fun hm => hnotrev ((List.Perm.mem_iff hrevoked).mpr hm))
          · intro cell hcellb hlive hgen hle hlt
            rw [← hcells] at hcellb
            exact hlay cell hcellb hlive hgen hle hlt
      · refine Or.inr ⟨h2, ?_, sz, (List.Perm.mem_iff hdevCache.1).mp hcache, hpg, ?_⟩
        · rcases hflush with hio | hnotrev
          · exact Or.inl hio
          · exact Or.inr (fun hm => hnotrev ((List.Perm.mem_iff hrevoked).mpr hm))
        · intro cell hcellb hlive hgen hle hlt
          rw [← hcells] at hcellb
          exact hlay cell hcellb hlive hgen hle hlt
    · exact ⟨hval.1, fun hk => by rw [← hword]; exact hval.2 hk⟩
  · cases hout
  · refine ⟨?_, hout.2.1, hout.2.2.1, fun hr hf => ?_⟩
    · rw [← hstarted]; exact hout.1
    · rw [← hreceived, ← haskedBy]; exact hout.2.2.2 hr hf
  · obtain ⟨hdecl, hnodev, husable, hauth, hdev⟩ := hout
    refine ⟨hdecl, hnodev, ?_, hauth, hdev⟩
    simp only [Usable] at husable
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
  · obtain ⟨hdecl, hnodev, husable, hdev⟩ := hout
    refine ⟨hdecl, hnodev, ?_, hdev⟩
    simp only [Usable] at husable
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
  · obtain ⟨h1, h2, h3, h4⟩ := hout
    refine ⟨h1, h2, by rw [← hstarted]; exact h3, by rw [← hended]; exact h4.1, h4.2.1, ?_⟩
    have hcl : ∀ h, cellLabel b h = cellLabel a h := fun h => by
      unfold cellLabel
      rw [← hcells]
    rw [h4.2.2, ← congrFun hheld]
    congr 1
    simp only [hcl]
  · cases hout
  · obtain ⟨hdecl, hdma, hkind, hconf, hctx, horder, hrf, hlabel, hval⟩ := hout
    refine ⟨hdecl, hdma, hkind, fun hc => ?_, hctx, horder, hrf, hlabel, hval⟩
    rcases hconf hc with ⟨h1, h2, h4⟩ | ⟨h2, hflush, sz, hcache, hpg, hlay⟩
    · refine Or.inl ⟨by rw [← hheld]; exact h1, h2, ?_⟩
      rcases h4 with ⟨hnotrev, cell, hc1, hc2, hpg⟩ | ⟨hflush, sz, hcache, hpg, hlay⟩
      · exact Or.inl ⟨fun hm => hnotrev ((List.Perm.mem_iff hrevoked).mpr hm), cell,
          by rw [← hcells]; exact hc1, hc2, hpg⟩
      · refine Or.inr ⟨?_, sz, (List.Perm.mem_iff hdevCache.1).mp hcache, hpg, ?_⟩
        · rcases hflush with hio | hnotrev
          · exact Or.inl hio
          · exact Or.inr (fun hm => hnotrev ((List.Perm.mem_iff hrevoked).mpr hm))
        · intro cell hcellb hlive hgen hle hlt
          rw [← hcells] at hcellb
          exact hlay cell hcellb hlive hgen hle hlt
    · refine Or.inr ⟨h2, ?_, sz, (List.Perm.mem_iff hdevCache.1).mp hcache, hpg, ?_⟩
      · rcases hflush with hio | hnotrev
        · exact Or.inl hio
        · exact Or.inr (fun hm => hnotrev ((List.Perm.mem_iff hrevoked).mpr hm))
      · intro cell hcellb hlive hgen hle hlt
        rw [← hcells] at hcellb
        exact hlay cell hcellb hlive hgen hle hlt
  · obtain ⟨h1, c, v, hm⟩ := hout
    exact ⟨h1, c, v, by rw [← hdevPending]; exact hm⟩
  · exact hout
  · exact hout
  · exact hout
  · exact False.elim hout
  · exact hout
  · exact hout
  · exact hout
  · cases hout
  · obtain ⟨h1, h2⟩ := hout
    exact ⟨h1, hstarted ▸ h2⟩
  · obtain ⟨hdecl, hdur, hshape, hz, hkeeps, hkind, hpos, hexec, hlabel, hreg, hdisj, hfree, hrange, hlayout, hpage, hbound, hcontent⟩ := hout
    refine ⟨hdecl, hdur, hshape, hz, ?_, hkind, hpos, hexec, hlabel, ?_, ?_, ?_, hrange, hlayout, hpage, hbound, hcontent⟩
    · simp only [State.keeps, ← hdurRegion, ← hcells, ← hdom]; exact hkeeps
    · intro bb nn hb; rw [← hdurRegion] at hb; exact hreg bb nn hb
    · intro bb cell hb; rw [← hcells] at hb; exact hdisj bb cell hb
    · intro cell hc1; rw [← hcells] at hc1; exact hfree cell hc1
  · exact hout
  · exact hout
  · exact hout
  · exact hout
  · exact hout
  · exact hout
  · cases hout

/-- Untimed-equal optional steps store the same words. -/
theorem stores_congr {x y : Option Step} (h : y.map Step.untimed = x.map Step.untimed) :
    Step.stores y = Step.stores x := by
  cases x with
  | none =>
      cases y with
      | none => rfl
      | some s2 =>
          simp only [Option.map_some, Option.map_none, ↓reduceCtorEq] at h
  | some s1 =>
      cases y with
      | none =>
          simp only [Option.map_some, Option.map_none, ↓reduceCtorEq] at h
      | some s2 =>
          cases s1 <;> cases s2 <;>
            dsimp only [Option.map_some, Step.untimed, ↓reduceCtorEq] at h <;>
            simp only [Step.stores] at ⊢ <;>
            first
              | rfl
              | (have h2 := Option.some.inj h;
                  cases h2)
              | (have h2 := Option.some.inj h;
                  simp only [Step.access.injEq] at h2;
                  have hev := h2.2.2.1;
                  have hkind := congrArg (fun e : Event => e.kind) hev;
                  have hloc := congrArg (fun e : Event => e.loc) hev;
                  have hval := congrArg (fun e : Event => e.value) hev;
                  dsimp only [] at hkind hloc hval;
                  simp only [hkind, hloc, hval])


/-- Fitting renumbered back: a choice that fits from `b` under its renumbering fits from `a`. -/
theorem fits_of_renumber {code : Code} {hw : Hw} {a b : State}
    (hperm : a.bypass.Perm b.bypass) {c : Ctx} {fw : List (Loc × Nat)} {l : Ctl} {ch : TChoice}
    (hfit : (renumberChoice a.bypass b.bypass ch).Fits code hw b c fw l) :
    ch.Fits code hw a c fw l := by
  cases ch with
  | stale i =>
      simp only [renumberChoice, TChoice.Fits] at hfit ⊢
      obtain ⟨r, k, off, order, ty, width, c', a', v, f, hload, hentryb, hcond⟩ := hfit
      refine ⟨r, k, off, order, ty, width, c', a', v, f, hload, ?_, hcond⟩
      by_cases hex : ∃ en, a.bypass[i]? = some en
      · obtain ⟨en, hen⟩ := hex
        have htup : en = (c', a', v, f) :=
          Option.some.inj ((staleIdx_spec hperm hen).symm.trans hentryb)
        rw [htup] at hen; exact hen
      · exfalso
        have hi0 : a.bypass[i]? = none := by
          cases h : a.bypass[i]? with
          | none => rfl
          | some en => exact (hex ⟨en, h⟩).elim
        have hex2 : ∃ j, b.bypass[j]? = a.bypass[i]? :=
          ⟨b.bypass.length, by rw [hi0]; exact List.getElem?_eq_none (le_refl _)⟩
        have hspec : b.bypass[Classical.choose hex2]? = none :=
          (Classical.choose_spec hex2).trans hi0
        have hstale : staleIdx a.bypass b.bypass i = Classical.choose hex2 := by
          simp only [staleIdx, dif_pos hex2]
        rw [hstale, hspec] at hentryb
        cases hentryb
  | step => exact hfit
  | redirect pc => exact hfit
  | forward i => exact hfit
  | pass => exact hfit
  | alloc base => exact hfit
  | current a => exact hfit
  | regSample c' rr => exact hfit

/-- Transient-run transport between core-equivalent states (the wall read on the second side is
    that on the first, with the ticks run so far appended). -/
theorem transient_transport {code : Code} {hw : Hw} {a b : CSys} (h : coreEquivCSys a b)
    (hreg : a.ref.regOf = b.ref.regOf)
    {w : List (Ctx × Nat) → Nat} :
    ∀ {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w0 w' ds : Nat} {sc : List TChoice} {c : Ctx},
      Transient code { hw with isolated := fun _ => false, wall := w } a.ref c a.wallTimeline done fw n l w0 w' ds sc →
      Transient code { hw with isolated := fun _ => false, wall := fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length) } b.ref c
        b.wallTimeline done fw n l w0 w' ds (sc.map (renumberChoice a.ref.bypass b.ref.bypass)) := by
  intro done fw n l w0 w' ds sc c htr
  induction htr with
  | stop => exact Transient.stop
  | step hinstr htransient hpass hnc hexec _tail ih =>
      obtain ⟨r', hexec', huntimed, -, -, -, -⟩ := exec_congr (hw := { hw with isolated := fun _ => false, wall := w }) (hw' := { hw with isolated := fun _ => false, wall := fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length) }) (tl := a.wallTimeline) (tl' := b.wallTimeline) rfl rfl rfl rfl rfl (by exact Eq.refl hw.zeroesFresh) (by simp only [List.drop_length, List.append_nil]) h.1 hexec
      have hstores := stores_congr huntimed
      rw [← hstores] at ih
      exact Transient.step hinstr htransient hpass hnc hexec' ih
  | clock hinstr htransient hpass hv _tail ih =>
      refine Transient.clock hinstr htransient hpass ⟨fun hh => (Bool.false_ne_true hh).elim, fun _ => ?_⟩ ih
      simp only [List.drop_left]
      exact hv.2 rfl
  | stale i hinstr hcond hbypass _tail ih =>
      have hb' := staleIdx_spec (coreEquiv_bypass h.1) hbypass
      exact Transient.stale _ hinstr hcond hb' ih
  | redirect pc' hprem _tail ih => exact Transient.redirect pc' hprem ih
  | forward i hinstr hfw haddr _tail ih => exact Transient.forward i hinstr hfw haddr ih
  | pass hinstr hpass _tail ih => exact Transient.pass hinstr hpass ih
  | alloc base hinstr _tail ih => exact Transient.alloc base hinstr ih
  | allocS base hinstr _tail ih => exact Transient.allocS base hinstr ih
  | allocP base hinstr _tail ih => exact Transient.allocP base hinstr ih
  | current a' hinstr hcond _tail ih =>
      rw [coreEquiv_word h.1] at ih
      exact Transient.current a' hinstr hcond ih
  | regSample c' rr hinstr hsamp hv hlb _tail ih =>
      rw [hreg] at hv hlb
      exact Transient.regSample c' rr hinstr hsamp hv hlb ih
  | squash hnot =>
      exact Transient.squash (fun hfit => hnot (fits_of_renumber (coreEquiv_bypass h.1) hfit))

/-- Transient-run transport between core-equivalent states with the register file filled
    from the controls (the `CStep.spec` form): the filled register of a sampled register is
    the controls', which agree. -/
theorem transient_transport_withRegs {code : Code} {decl : Decl} {hw : Hw} {a b : CSys}
    (h : coreEquivCSys a b) (hctl : a.ctl = b.ctl)
    {w : List (Ctx × Nat) → Nat} :
    ∀ {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w0 w' ds : Nat} {sc : List TChoice} {c : Ctx},
      Transient code { hw with isolated := fun _ => false, wall := w } (a.ref.withRegs decl a.ctl) c a.wallTimeline done fw n l w0 w' ds sc →
      Transient code { hw with isolated := fun _ => false, wall := fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length) } (b.ref.withRegs decl b.ctl) c
        b.wallTimeline done fw n l w0 w' ds (sc.map (renumberChoice (a.ref.withRegs decl a.ctl).bypass (b.ref.withRegs decl b.ctl).bypass)) := by
  intro done fw n l w0 w' ds sc c htr
  induction htr with
  | stop => exact Transient.stop
  | step hinstr htransient hpass hnc hexec _tail ih =>
      obtain ⟨r', hexec', huntimed, -, -, -, -⟩ := exec_congr (hw := { hw with isolated := fun _ => false, wall := w }) (hw' := { hw with isolated := fun _ => false, wall := fun t => w (a.wallTimeline ++ t.drop b.wallTimeline.length) }) (tl := a.wallTimeline) (tl' := b.wallTimeline) rfl rfl rfl rfl rfl (by exact Eq.refl hw.zeroesFresh) (by simp only [List.drop_length, List.append_nil]) h.1 (Gabbro.Core.AB.exec_of_withRegs hexec)
      have hstores := stores_congr huntimed
      rw [← hstores] at ih
      exact Transient.step hinstr htransient hpass hnc (Gabbro.Core.AB.exec_withRegs hexec') ih
  | clock hinstr htransient hpass hv _tail ih =>
      refine Transient.clock hinstr htransient hpass ⟨fun hh => (Bool.false_ne_true hh).elim, fun _ => ?_⟩ ih
      simp only [List.drop_left]
      exact hv.2 rfl
  | stale i hinstr hcond hbypass _tail ih =>
      have hb' := staleIdx_spec (coreEquiv_bypass h.1) hbypass
      exact Transient.stale _ hinstr hcond hb' ih
  | redirect pc' hprem _tail ih => exact Transient.redirect pc' hprem ih
  | forward i hinstr hfw haddr _tail ih => exact Transient.forward i hinstr hfw haddr ih
  | pass hinstr hpass _tail ih => exact Transient.pass hinstr hpass ih
  | alloc base hinstr _tail ih => exact Transient.alloc base hinstr ih
  | allocS base hinstr _tail ih => exact Transient.allocS base hinstr ih
  | allocP base hinstr _tail ih => exact Transient.allocP base hinstr ih
  | current a' hinstr hcond _tail ih =>
      simp only [State.withRegs] at ih
      rw [coreEquiv_word h.1] at ih
      exact Transient.current a' hinstr hcond ih
  | regSample c' rr hinstr hsamp hv hlb _tail ih =>
      rw [hctl] at hv hlb
      exact Transient.regSample c' rr hinstr hsamp hv hlb ih
  | squash hnot =>
      exact Transient.squash (fun hfit => hnot (fits_of_renumber (coreEquiv_bypass h.1) hfit))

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
