module

public import Core.Trusted.Proofs.AB.Agree.Protocol
public import Core.Trusted.Proofs.AB.StepHbFree
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbA

/-
  A's happens-before on the steps of a run is part of B's happens-before on its reading. Program order is
  program order, since a faithful step is read as an event of its context, and every synchronisation edge of
  A is an edge of B: a free hands its memory to an allocation that overlaps the cell its last allocation at
  that base created, which is the cell of the freed handle in a memory-safe run, and an acquiring read sees a
  releasing write when no step between them can change what it sees, which is the update B finds visible.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Every synchronisation edge of A between two steps is a happens-before edge of the reading. -/
theorem stepSync_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : stepSync run i j) : Hb (readX dom dR run) i j := by
  obtain ⟨hij, h⟩ := h
  rcases h with ⟨c, c', l, r, hI, hJ, hno⟩ | ⟨c, c', d, s, hI, hJ, hs⟩ | ⟨c, c', shp, hI, hJ, hnoc⟩ | ⟨⟨s, hI⟩, hJ⟩ |
    ⟨hI, s, hJ⟩ | ⟨c, q, m, hI, hJ, hq⟩ |     ⟨c, cap, d, shp, b, s, a, asz, hI, hJ, hai, ha, hno, h1, h2⟩ |
    ⟨c, c', l, hI, hJ⟩ |     ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hI, hJ, hw, hrel, hacq, _, hk, hloc, hblk⟩ |
    ⟨c, c', s, shp, hJ, hI, hgive, hnoc⟩ | ⟨c, c', c'', shp, hI, hJ, hnoc⟩ |
    ⟨c, v, e, a, d, c', h, shp, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, e, c', h, shp, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, a, shp, c', h, shp₂, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, shp, c', h, shp₂, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, e, l, hI, hJ, hloc, hnoDev, hnoDrain, hnoc⟩ | ⟨c, v, e, val, hI, hJ, hnovel⟩
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inl ⟨c, c', l, r, ev_of_run hI, ev_of_run hJ,
      fun k k1 k2 c'' r'' => ⟨fun he => (hno k k1 k2 c'' r'').1 (run_release_of (dR := dR) (dom := dom) he),
        fun he => (hno k k1 k2 c'' r'').2 (run_acquire_of (dR := dR) (dom := dom) he)⟩⟩⟩))
  · have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
    have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
    by_cases hcr : ∃ k, i < k ∧ k < j ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)
    · obtain ⟨k, hik, hkj, hk⟩ := hcr
      have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
        fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
      rcases hk with hk | hk
      · have hkB := (crash_reading (dR := dR) (dom := dom)).mp hk
        exact Hb.trans (hb_to_crash hik (hsome i (by omega)) hkB)
          (hb_from_crash hkj hkB (hsome j (by omega)))
      · have hkB := (crashWarm_reading (dR := dR) (dom := dom)).mp hk
        exact Hb.trans (hb_to_crashWarm hik (hsome i (by omega)) hkB)
          (hb_from_crashWarm hkj hkB (hsome j (by omega)))
    ·
      have hconf := allSteps_at hR.guar.confinement hil
      have hI' : run[i] = .spawn c c' d :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hI)
      rw [hI'] at hconf
      change ((State.empty dom dR).after (run.take i)).started c' = false at hconf
      have hc0 : c' ≠ 0 := fun hc' => by
        rw [hc', started_zero dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil)] at hconf
        cases hconf
      have hof : s.ofHw = false := by
        cases s with
        | crash => exact (hc0 hs.symm).elim
        | fault l v => exact (hc0 hs.symm).elim
        | noise cell w => exact (hc0 hs.symm).elim
        | writeBack l => exact (hc0 hs.symm).elim
        | drainDev l => exact (hc0 hs.symm).elim
        | drainDevTo _ _ _ _ => exact (hc0 hs.symm).elim
        | clockJump cc dd => exact (hc0 hs.symm).elim
        | crashWarm => exact (hc0 hs.symm).elim
        | undRead _ => exact (hc0 hs.symm).elim
        | undWrite _ _ => exact (hc0 hs.symm).elim
        | copyOut _ => exact (hc0 hs.symm).elim
        | physObs _ => exact (hc0 hs.symm).elim
        | restore _ => exact (hc0 hs.symm).elim
        | aliasPage _ _ _ => exact (hc0 hs.symm).elim
        | undRegRead _ _ _ =>
          have hms := allSteps_at hR.guar.memorySafe hjl
          have hEq : run[j] = .undRegRead _ _ _ :=
            Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hJ)
          rw [hEq] at hms
          exact (hms : False).elim
        | physObsCF _ _ _ =>
          have hms := allSteps_at hR.guar.memorySafe hjl
          have hEq : run[j] = .physObsCF _ _ _ :=
            Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hJ)
          rw [hEq] at hms
          exact (hms : False).elim
        | hwFlip _ _ => exact (hc0 hs.symm).elim
        | fork _ => exact (hc0 hs.symm).elim
        | _ => rfl
      exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨c, c', d, _, hij, ev_of_run hI, ev_of_run hJ, (ctx_of_run hR hJ).trans hs,
        by rw [readStep_ofHw]; exact hof⟩)))
  · exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', shp, ev_of_run hI, ev_of_run hJ, hij⟩))))
  · rcases hJ with hJ | hJ
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, ev_of_run hI⟩, Or.inl (ev_of_run hJ)⟩)))⟩))
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, ev_of_run hI⟩, Or.inr (ev_of_run hJ)⟩)))⟩))
  · rcases hI with hI | hI
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨Or.inl (ev_of_run hI), _, ev_of_run hJ⟩)))))))⟩))
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨Or.inr (ev_of_run hI), _, ev_of_run hJ⟩)))))))⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, q, _, ev_of_run hI, ev_of_run hJ, hq⟩))))))⟩))
  · exact freeAlloc_read hR hij hI hJ hai ha hno h1 h2
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', l, ev_of_run hI, ev_of_run hJ⟩)))))))⟩))
  · have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
    rw [← hloc] at hblk
    have hvis := visible_read (dR := dR) (dom := dom) hij (Nat.le_of_lt hjl) hI hw hblk
    have hrf : (if e2.kind = .write then none else visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion (readRun (State.empty dom dR) [] (run.take j)) e2.loc) =
        some i := by
      rw [if_neg hk, ← hloc]
      exact hvis
    exact Hb.sw (Or.inl ⟨_, _, _, _, _, _, _, _, ev_of_run hI, ev_of_run hJ, hw, hrel, hacq, hrf, hloc, hij⟩)
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, Or.inl ⟨c, c', _, _, _, ev_of_run hJ, ev_of_run hI, ?_⟩⟩)))))
    rcases hgive with ⟨hctx, hofhw⟩ | ⟨c₁, h, a, shp, rfl⟩ | ⟨c₁, h, shp, rfl⟩
    · exact Or.inl ⟨(ctx_of_run hR hI).trans hctx, by rw [readStep_ofHw]; exact hofhw⟩
    · exact Or.inr (Or.inl ⟨c₁, toHandle h, _, _, rfl⟩)
    · exact Or.inr (Or.inr ⟨c₁, toHandle h, _, rfl⟩)
  · exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, Or.inr ⟨c, c', _, c'', _, ev_of_run hI, ev_of_run hJ⟩⟩)))))
  · have hctx : e.ctx = c := ctx_of_run hR hI
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, ev_of_run hI, ev_of_run hJ,
      hloc, hgen, hij, fun k k1 k2 => ⟨fun hev => (hnoc k k1 k2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hev), fun hev => (hnoc k k1 k2).2 ((crashWarm_reading (dR := dR) (dom := dom)).mpr hev)⟩, ?_, ?_⟩))))))
    · intro h0
      exact hc0 (hctx.symm.trans h0)
    · intro hsp
      obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
      exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, by rwa [hctx] at hev⟩
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, e, c', toHandle h, shp,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 => ⟨fun hev => (hnoc k k1 k2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hev), fun hev => (hnoc k k1 k2).2 ((crashWarm_reading (dR := dR) (dom := dom)).mpr hev)⟩, ?_, ?_⟩)))))))
    · intro h0
      have hctx : e.ctx = c := ctx_of_run hR hI
      exact hc0 (hctx.symm.trans h0)
    · intro hsp
      obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
      have hctx : e.ctx = c := ctx_of_run hR hI
      exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, by rwa [hctx] at hev⟩
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, c, dd, _, shp, c', toHandle h, _,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 => ⟨fun hev => (hnoc k k1 k2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hev), fun hev => (hnoc k k1 k2).2 ((crashWarm_reading (dR := dR) (dom := dom)).mpr hev)⟩, hc0, ?_⟩))))))))
    intro hsp
    obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
    exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, hev⟩
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, c, dd, shp, c', toHandle h, _,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 => ⟨fun hev => (hnoc k k1 k2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hev), fun hev => (hnoc k k1 k2).2 ((crashWarm_reading (dR := dR) (dom := dom)).mpr hev)⟩, hc0, ?_⟩)))))))))
    intro hsp
    obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
    exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, hev⟩
  · have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
    have hms := allSteps_at hR.guar.memorySafe hil
    have hI' : run[i] = .devWrite c v e :=
      Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hI)
    rw [hI'] at hms
    have hkw : e.kind = .write := hms.1
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨toHandle v, e, l, ⟨ev_of_run hI, by rw [hkw]; rfl, hloc, hij, ?_, ?_, ?_, ?_, ?_⟩, ev_of_run hJ⟩))))))))))
    · intro w' h' e' h1 h2 hev _
      obtain ⟨hwlen, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[w']? = _)
      cases hr : run[w'] with
      | devWrite c' v' e'' =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        injection hstep with hh' he'
        subst he'
        rcases hnoDev w' h1 h2 c' v' e' (by rw [List.getElem?_eq_getElem hwlen, hr]) with hh | ⟨kk, hk1, hk2, hk3⟩
        · exact Or.inl hh
        · refine Or.inr ⟨kk, hk1, hk2, ?_⟩
          have hjlen : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
          rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨vv, hd⟩
          · exact Or.inl (by
              have hkr : run[kk]'(by omega : kk < run.length) = .drainDev l :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega : kk < run.length)).symm.trans hd)
              have hkEv := readX_at (dom := dom) (dR := dR) (τ := kk) (r := Step.drainDev l) (by omega) hkr
              simpa only [readStep] using hkEv)
          · exact Or.inr (Or.inl (by
              have hkr : run[kk]'(by omega : kk < run.length) = .crash :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega : kk < run.length)).symm.trans hc)
              have hkEv := readX_at (dom := dom) (dR := dR) (τ := kk) (r := Step.crash) (by omega) hkr
              simpa only [readStep] using hkEv))
          · exact Or.inr (Or.inr (Or.inl ⟨d, by
              have hkr : run[kk]'(by omega : kk < run.length) = .resetDev d :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega : kk < run.length)).symm.trans hd)
              have hkEv := readX_at (dom := dom) (dR := dR) (τ := kk) (r := Step.resetDev d) (by omega) hkr
              simpa only [readStep] using hkEv⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨vv, by
              have hkr : run[kk]'(by omega : kk < run.length) = .drainDevTo c' v' e' vv :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega : kk < run.length)).symm.trans hd)
              have hkEv := readX_at (dom := dom) (dR := dR) (τ := kk) (r := Step.drainDevTo c' v' e' vv) (by omega) hkr
              simpa only [readStep, hh'] using hkEv⟩))
      | _ =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        cases hstep
    · intro k h1 h2 hev
      obtain ⟨hklen, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
      cases hr : run[k] with
      | drainDev l' =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        injection hstep with hl'
        subst hl'
        exact hnoDrain k h1 h2 (by rw [List.getElem?_eq_getElem hklen, hr])
      | _ =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        cases hstep
    · intro k h1 h2 hev
      exact (hnoc k h1 h2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hev)
    · intro k h1 h2 d hev
      obtain ⟨hklen, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
      cases hr : run[k] with
      | resetDev d' =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        injection hstep with hd'
        subst hd'
        exact ((hnoc k h1 h2).2.2 d).1 (by rw [List.getElem?_eq_getElem hklen, hr])
      | _ =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        cases hstep
    · intro k h1 h2 h' e' vv
      by_cases hh : h' = toHandle v ∧ e' = e
      · refine Or.inl (fun hev => ?_)
        obtain ⟨hklen, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
        cases hr : run[k] with
        | drainDevTo c'' v'' e'' val'' =>
          rw [hr] at hstep
          simp only [readStep] at hstep
          injection hstep with hh' he' hv'
          subst he'
          rcases ((hnoc k h1 h2).2.2 c).2 k h1 h2 c'' v'' e' val'' with hne | hloc2
          · exact hne (by rw [List.getElem?_eq_getElem hklen, hr])
          · apply hloc2
            have hv2 : v'' = v := by
              have hcc := congrArg capOfHandle (hh'.symm.trans hh.1)
              simpa only [capOfHandle_toHandle] using hcc
            exact ⟨hv2, hh.2⟩
        | _ =>
          rw [hr] at hstep
          simp only [readStep] at hstep
          cases hstep
      · exact Or.inr hh
  · have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
    have hms := allSteps_at hR.guar.memorySafe hil
    have hI' : run[i] = .devWrite c v e :=
      Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hI)
    rw [hI'] at hms
    have hkw : e.kind = .write := hms.1
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨toHandle v, e, val, ev_of_run hI, ev_of_run hJ, ⟨ev_of_run hI, by rw [hkw]; rfl, rfl, hij, ?_⟩⟩))))))))))
    intro k h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hev
      obtain ⟨hklen, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
      cases hr : run[k] with
      | drainDev l' =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        injection hstep with hl'
        subst hl'
        exact (hnovel k h1 h2).1 (by rw [List.getElem?_eq_getElem hklen, hr])
      | _ =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        cases hstep
    · intro hev
      exact (hnovel k h1 h2).2.1 ((crash_reading (dR := dR) (dom := dom)).mpr hev)
    · intro d hev
      obtain ⟨hklen, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
      cases hr : run[k] with
      | resetDev d' =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        injection hstep with hd'
        subst hd'
        exact (hnovel k h1 h2).2.2.1 d (by rw [List.getElem?_eq_getElem hklen, hr])
      | _ =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        cases hstep
    · intro h' e' vv hev
      obtain ⟨hklen, hstep⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
      cases hr : run[k] with
      | drainDevTo c'' v'' e'' val'' =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        injection hstep with hh' he' hv'
        subst he'
        rcases (hnovel k h1 h2).2.2.2 c'' v'' e' val'' with hne | hloc2
        · exact absurd (by rw [List.getElem?_eq_getElem hklen, hr]) hne
        · intro hcon
          apply hloc2
          have hv2 : v'' = v := by
            have hcc := congrArg capOfHandle (hh'.symm.trans hcon.1)
            simpa only [capOfHandle_toHandle] using hcc
          exact ⟨hv2, hcon.2⟩
      | _ =>
        rw [hr] at hstep
        simp only [readStep] at hstep
        cases hstep

/-- A's happens-before on the steps of a run is part of B's on its reading. -/
theorem stepHb_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : StepHb run i j) : Hb (readX dom dR run) i j := by
  induction h with
  | po hij ha hb hc haf hbf =>
    exact Hb.po ⟨hij, _, _, ev_of_run ha, ev_of_run hb, by rw [ctx_of_run hR ha, ctx_of_run hR hb]; exact hc,
      by rw [readStep_ofHw]; exact haf, by rw [readStep_ofHw]; exact hbf⟩
  | sync hs => exact stepSync_read hR hs
  | trans _ _ ih1 ih2 => exact Hb.trans ih1 ih2
/-- In an execution of a text, the actor of a non-hardware event other than a crash whose context
    no spawn before a later index creates is an outside party: a context of the program other than
    `0` acts only after a spawn of it since the last crash (`ExecutionOf`), so it has no program
    events at all without a spawn. -/
theorem outside_of_no_spawn {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {dom0 : Ctx → Nat} {x : Execution}
    (hE : ExecutionOf code hw outside device clearance dom0 x)
    {i j : Nat} {e : Ev} (he : x.event i = some e) (hctx : e.ctx ≠ 0) (hof : e.ofHw = false)
    (hij : i < j) (hno : ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ e.ctx d)) :
    outside e.ctx = true := by
  cases hb : outside e.ctx with
  | true => rfl
  | false =>
    have hWF := hE.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := hE
    obtain ⟨evs, hEv, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hEv.1 i e he (Or.inl ⟨rfl, hof⟩)
    have hne : e ≠ .crash ∧ e ≠ .crashWarm := by
      constructor
      · intro hcr
        rw [hcr] at hctx
        exact hctx rfl
      · intro hcr
        rw [hcr] at hctx
        exact hctx rfl
    obtain ⟨s, c₀, d, hsp, hhb, -⟩ := (hcInfo.1 hb).2.1 hctx (i, e) hmem hne
    exact (hno ⟨s, c₀, d, Nat.lt_trans (hWF.hbForward s i hhb) hij, hsp⟩).elim
/-- An access of the reading is the reading of an access step with the same address, context, kind and order. -/
theorem run_access_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (he : (readX dom dR run).event k = some (.access h e a d)) :
    ∃ c v E a' d', run[k]? = some (.access c v E a' d') ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧ e.kind = E.kind ∧
      e.order = E.order := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | access c v E a' d' =>
    injection hs with hh' he' ha' hd'
    subst he'
    subst hd'
    exact ⟨c, v, E, a', d, rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A device write of the reading is the reading of a device-write step with the same address,
    context, kind, order and generation. -/
theorem run_devWrite_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event}
    (he : (readX dom dR run).event k = some (.devWrite h e)) :
    ∃ c v E, run[k]? = some (.devWrite c v E) ∧ toHandle v = h ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧
      e.kind = E.kind ∧ e.order = E.order := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | devWrite c v E =>
    injection hs with hh' he'
    subst he'
    exact ⟨c, v, e, rfl, hh'.symm, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A drain of the reading is the reading of a drain step. -/
theorem run_drain_of {dom : Ctx → Domain} {run : Run} {k : Nat} {l : Loc}
    (he : (readX dom dR run).event k = some (.drainDev l)) : run[k]? = some (.drainDev l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | drainDev l' =>
    injection hs with hl'
    subst hl'
    rfl
  | _ => cases hs

/-- A queued device write is the one a drain of its word takes: it stays the first pending entry
    at its word until the drain, when no later device write at its word, no drain of its word and
    no crash intervenes (a flush filters only the translation cache, never the queue). -/
theorem devPending_find_of_devWrite {dom : Ctx → Domain} {run : Run} {w j : Nat} {c2 : Ctx} {v2 : Cap}
    {E2 : Event} {l : Loc} (hrw : run[w]? = some (.devWrite c2 v2 E2)) (hl2 : E2.loc = l)
    (hwj : w < j) (hjlen : j ≤ run.length)
    (hno : ∀ k, w < k → k < j → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash)
    (hnoR : ∀ k, w < k → k < j → ∀ d, run[k]? ≠ some (.resetDev d))
    (hlatest : ∀ k, w < k → k < j → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l)
    (hnoTo : ∀ k, w < k → k < j → ∀ c' v' e' val', run[k]? ≠ some (.drainDevTo c' v' e' val') ∨
      e'.loc ≠ l) :
    ((State.empty dom dR).after (run.take j)).devPending.find? (fun p => p.2.2.loc = l) =
      some (c2, v2, E2) := by
  have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
  have hle : ∀ m, w + 1 ≤ m → m ≤ j →
      (∀ k, w < k → k < m → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash) →
      (∀ k, w < k → k < m → ∀ d, run[k]? ≠ some (.resetDev d)) →
      (∀ k, w < k → k < m → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l) →
      (∀ k, w < k → k < m → ∀ c' v' e' val', run[k]? ≠ some (.drainDevTo c' v' e' val') ∨
        e'.loc ≠ l) →
      ((State.empty dom dR).after (run.take m)).devPending.find? (fun p => p.2.2.loc = l) =
        some (c2, v2, E2) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _ _ _ _ _
      have hrw' : run[w] = .devWrite c2 v2 E2 :=
        Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
      rw [after_succ _ run hwlen, hrw']
      change ((c2, v2, E2) :: ((State.empty dom dR).after (run.take w)).devPending).find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2)
      rw [List.find?_cons, decide_eq_true hl2]
    | succ m hm1 ih =>
      intro hmj hno hnoR hlatest hnoTo
      have hfind := ih (by omega) (fun k hk1 hk2 => hno k hk1 (by omega))
        (fun k hk1 hk2 => hnoR k hk1 (by omega))
        (fun k hk1 hk2 => hlatest k hk1 (by omega)) (fun k hk1 hk2 => hnoTo k hk1 (by omega))
      have hmlen : m < run.length := by omega
      rw [after_succ _ run hmlen]
      revert hfind
      generalize hstep : run[m] = st
      intro hfind
      cases st with
      | drainDev l0 =>
        by_cases hl0 : l0 = l
        · subst hl0
          exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).1
        · change (((State.empty dom dR).after (run.take m)).devPending.filter
              (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) = some (c2, v2, E2)
          have hfind0 : ∀ P : List (Ctx × Cap × Event),
              (P.filter (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) =
                P.find? (fun p => p.2.2.loc = l) := by
            intro P
            induction P with
            | nil => rfl
            | cons x xs ihx =>
              by_cases hx : x.2.2.loc = l
              · by_cases hx0 : x.2.2.loc = l0
                · exact (hl0 (hx0.symm.trans hx)).elim
                · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons,
                    decide_eq_true hx]
              · by_cases hx0 : x.2.2.loc = l0
                · rw [List.filter_cons, decide_eq_false (fun h => h hx0), if_neg Bool.false_ne_true,
                    List.find?_cons, decide_eq_false hx, ihx]
                · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons,
                    decide_eq_false hx, ihx]
          rw [hfind0]
          exact hfind
      | drainDevTo c3 v3 ev3 val3 =>
        have hl0 : ev3.loc ≠ l := by
          rcases hnoTo m (by omega) (by omega) c3 v3 ev3 val3 with hne | hloc3
          · exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) hne
          · exact hloc3
        · change (((State.empty dom dR).after (run.take m)).devPending.filter
              (fun p => !(decide (p.2.1 = v3) && p.2.2.same ev3))).find? (fun p => p.2.2.loc = l) = some (c2, v2, E2)
          have hfind0 : ∀ P : List (Ctx × Cap × Event),
              (P.filter (fun p => !(decide (p.2.1 = v3) && p.2.2.same ev3))).find? (fun p => p.2.2.loc = l) =
                P.find? (fun p => p.2.2.loc = l) := by
            intro P
            induction P with
            | nil => rfl
            | cons x xs ihx =>
              by_cases hx : x.2.2.loc = l
              · by_cases hx0 : x.2.1 = v3 ∧ x.2.2.same ev3 = true
                · exact (hl0 ((congrArg Event.loc (Event.same_eq hx0.2)).symm.trans hx)).elim
                · have hpred : (!(decide (x.2.1 = v3) && x.2.2.same ev3)) = true := by
                    by_cases h1 : x.2.1 = v3
                    · cases hsame : x.2.2.same ev3 with
                      | false => simp only [hsame, Bool.and_false, Bool.not_false]
                      | true => exact absurd hsame (fun hh => hx0 ⟨h1, hh⟩)
                    · simp only [decide_eq_false h1, Bool.false_and, Bool.not_false]
                  rw [List.filter_cons, hpred, if_pos rfl, List.find?_cons, List.find?_cons,
                    decide_eq_true hx]
              · by_cases hx0 : x.2.1 = v3 ∧ x.2.2.same ev3 = true
                · have hpred : (!(decide (x.2.1 = v3) && x.2.2.same ev3)) = false := by
                    rw [decide_eq_true hx0.1, hx0.2]
                    simp only [Bool.and_true, Bool.not_true]
                  rw [List.filter_cons, hpred, if_neg Bool.false_ne_true, List.find?_cons, decide_eq_false hx, ihx]
                · have hpred : (!(decide (x.2.1 = v3) && x.2.2.same ev3)) = true := by
                    by_cases h1 : x.2.1 = v3
                    · cases hsame : x.2.2.same ev3 with
                      | false => simp only [hsame, Bool.and_false, Bool.not_false]
                      | true => exact absurd hsame (fun hh => hx0 ⟨h1, hh⟩)
                    · simp only [decide_eq_false h1, Bool.false_and, Bool.not_false]
                  rw [List.filter_cons, hpred, if_pos rfl, List.find?_cons, List.find?_cons,
                    decide_eq_false hx, ihx]
          rw [hfind0]
          exact hfind
      | crash =>
        exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).2
      | devWrite c3 v3 E3 =>
        change (((c3, v3, E3) :: ((State.empty dom dR).after (run.take m)).devPending)).find?
          (fun p => p.2.2.loc = l) = some (c2, v2, E2)
        rw [List.find?_cons]
        have hne : E3.loc ≠ l := hlatest m (by omega) (by omega) c3 v3 E3
          (by rw [List.getElem?_eq_getElem hmlen, hstep])
        simp only [decide_eq_false hne, ↓reduceIte]
        exact hfind
      | resetDev dd =>
        exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hnoR m (by omega) (by omega) dd)
      | _ => exact hfind
  exact hle j (by omega) (Nat.le_refl j) hno hnoR hlatest hnoTo
end Gabbro.Core.AB
