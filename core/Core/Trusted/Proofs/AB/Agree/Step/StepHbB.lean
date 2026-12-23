module

public import Core.Trusted.Proofs.AB.Agree.Protocol
public import Core.Trusted.Proofs.AB.StepHbFree
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbA
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbB0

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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Every synchronisation edge of A between two steps is a happens-before edge of the reading. -/
theorem stepSync_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : stepSync run i j) : Hb (readX dom dR ua run) i j := by
  obtain ⟨hij, h⟩ := h
  simp only [pendingAlive_eq] at h
  have htrans : ∀ (l0 : Nat) (h0 : Handle) (e0 : Event) (w0 u : Nat),
    identState (fun k => (run[k]?).bind Step.evOf) l0 h0 e0 w0 u =
    identState (readX dom dR ua run).event l0 h0 e0 w0 u :=
    fun l0 h0 e0 w0 u => identState_evOf_readX l0 h0 e0 w0 u
  rcases h with ⟨c, c', l, r, hI, hJ, hno⟩ | ⟨c, c', d, s, hI, hJ, hs⟩ | ⟨c, c', shp, hI, hJ, hnoc⟩ | ⟨⟨s, hI⟩, hJ⟩ |
    ⟨hI, s, hJ⟩ | ⟨c, q, m, hI, hJ, hq⟩ |     ⟨c, cap, d, shp, b, s, a, asz, hI, hJ, hai, ha, hno, h1, h2⟩ |
    ⟨c, c', l, hI, hJ⟩ |     ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hI, hJ, hw, hrel, hacq, _, hk, hloc, hblk⟩ |
    ⟨c, c', s, shp, hJ, hI, hgive, hnoc⟩ | ⟨c, c', c'', shp, hI, hJ, hnoc⟩ |
    ⟨c, v, e, a, d, c', h, shp, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, e, c', h, shp, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, a, shp, c', h, shp₂, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, shp, c', h, shp₂, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, e, l, hI, hJ, hloc, hnoDev, hnoDrain, hnoc⟩ | ⟨c, v, e, val, hI, hJ, hnovel⟩ |
    ⟨c, c', h, shp, shp₂, hI, hJ, hnoc⟩ | ⟨c, d, h, a, shp, e, hI, hJ, hd, hf⟩ |
    ⟨c, d, h, shp, e, hI, hJ, hd, hf⟩
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inl ⟨c, c', l, r, ev_of_run (ua := ua) hI, ev_of_run (ua := ua) hJ,
      fun k k1 k2 c'' r'' => ⟨fun he => (hno k k1 k2 c'' r'').1 (run_release_of (ua := ua) (dR := dR) (dom := dom) he),
        fun he => (hno k k1 k2 c'' r'').2 (run_acquire_of (ua := ua) (dR := dR) (dom := dom) he)⟩⟩⟩))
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
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inl ⟨⟨_, ev_of_run (ua := ua) hI⟩, Or.inl (ev_of_run (ua := ua) hJ)⟩))⟩))
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inl ⟨⟨_, ev_of_run (ua := ua) hI⟩, Or.inr (ev_of_run (ua := ua) hJ)⟩))⟩))
  · rcases hI with hI | hI
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨Or.inl (ev_of_run (ua := ua) hI), _, ev_of_run (ua := ua) hJ⟩))))))⟩))
    · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨Or.inr (ev_of_run (ua := ua) hI), _, ev_of_run (ua := ua) hJ⟩))))))⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, q, _, ev_of_run (ua := ua) hI, ev_of_run (ua := ua) hJ, hq⟩)))))⟩))
  · exact freeAlloc_read hR hij hI hJ hai ha hno h1 h2
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', l, ev_of_run (ua := ua) hI, ev_of_run (ua := ua) hJ⟩))))))⟩))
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
              have hkEv := readX_at (ua := ua) (dom := dom) (dR := dR) (τ := kk) (r := Step.drainDev l) (by omega) hkr
              simpa only [readStep] using hkEv)
          · exact Or.inr (Or.inl (by
              have hkr : run[kk]'(by omega : kk < run.length) = .crash :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega : kk < run.length)).symm.trans hc)
              have hkEv := readX_at (ua := ua) (dom := dom) (dR := dR) (τ := kk) (r := Step.crash) (by omega) hkr
              simpa only [readStep] using hkEv))
          · exact Or.inr (Or.inr (Or.inl ⟨d, by
              have hkr : run[kk]'(by omega : kk < run.length) = .resetDev d :=
                Option.some.inj ((List.getElem?_eq_getElem (by omega : kk < run.length)).symm.trans hd)
              have hkEv := readX_at (ua := ua) (dom := dom) (dR := dR) (τ := kk) (r := Step.resetDev d) (by omega) hkr
              simpa only [readStep] using hkEv⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨vv, ?_, ?_⟩))
            · have hkr : run[kk]'(by omega : kk < run.length) = .drainDevTo c' v' e' vv :=
              Option.some.inj ((List.getElem?_eq_getElem (by omega : kk < run.length)).symm.trans hd.1)
              have hkEv := readX_at (ua := ua) (dom := dom) (dR := dR) (τ := kk) (r := Step.drainDevTo c' v' e' vv) (by omega) hkr
              simpa only [readStep, hh'] using hkEv
            · unfold identAlive at hd ⊢
              rw [← htrans, hh']
              exact hd.2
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
    · have haliveKey : ∀ u, i < u → u ≤ j →
        identAlive (readX dom dR ua run).event l (toHandle v) e i u = true := by
        intro u
        induction u with
        | zero => intro hu _; exact absurd hu (Nat.not_lt_zero i)
        | succ u ih =>
          intro hu hu2
          by_cases huw : u = i
          · subst huw
            exact identAlive_posting (by simp only [ev_of_run hI, readStep])
          · have hwu : i < u := by omega
            have ih' := ih hwu (by omega)
            have hult : u < j := by omega
            have hc1 := hnoDrain u hwu hult
            have hc2 : (readX dom dR ua run).event u ≠ some .crash :=
              fun h => (hnoc u hwu hult).1 ((crash_reading (dR := dR) (dom := dom)).mpr h)
            unfold identAlive at ih' ⊢
            rw [identState_succ]
            cases hevK : (readX dom dR ua run).event u with
            | none =>
              simp only [identStep, hevK]
              exact ih'
            | some x =>
              cases x with
              | devWrite h'' e'' =>
                by_cases hid : (decide (h'' = toHandle v) && e''.same e) = true
                · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true,
                    decide_eq_false (show ¬u = i by omega), Bool.or_false]
                  exact ih'
                · have hnf : (decide (h'' = toHandle v) && e''.same e) = false := by
                    rw [← Bool.not_eq_true]; exact hid
                  simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                  exact ih'
              | drainDevTo h'' e'' v' =>
                obtain ⟨hklen, hstep⟩ := reading_at (hevK : (readRun (State.empty dom dR) [] run)[u]? = _)
                cases hr : run[u] with
                | drainDevTo c2 v2 e2 val2 =>
                  rw [hr] at hstep
                  simp only [readStep] at hstep
                  injection hstep with hh2 he2 hv2
                  rcases ((hnoc u hwu hult).2.2 0).2 u hwu hult c2 v2 e2 val2 with h1 | h1 | h1
                  · exact absurd (by rw [List.getElem?_eq_getElem hklen, hr]) h1
                  · have hnf : (decide (h'' = toHandle v) && e''.same e) = false := by
                      rw [← Bool.not_eq_true]
                      intro htrue
                      rw [Bool.and_eq_true] at htrue
                      apply h1
                      refine ⟨?_, he2.symm.trans (Event.same_eq htrue.2 : e'' = e)⟩
                      have hcc := congrArg capOfHandle (hh2.symm.trans (decide_eq_true_iff.mp htrue.1))
                      simpa only [capOfHandle_toHandle] using hcc
                    simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                    exact ih'
                  · have h1r : identAlive (readX dom dR ua run).event e.loc (toHandle v) e i (u + 1) = true := by
                      unfold identAlive at h1 ⊢
                      rw [← htrans]
                      exact h1
                    unfold identAlive at h1r
                    rw [identState_succ] at h1r
                    rw [hloc] at h1r
                    exact h1r
                | _ =>
                  rw [hr] at hstep
                  simp only [readStep] at hstep
                  cases hstep
              | drainDev l'' =>
                by_cases hl'' : l'' = l
                · subst hl''
                  obtain ⟨hklen, hstep⟩ := reading_at (hevK : (readRun (State.empty dom dR) [] run)[u]? = _)
                  cases hr : run[u] with
                  | drainDev l' =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    injection hstep with hl2
                    subst hl2
                    exact absurd (by rw [List.getElem?_eq_getElem hklen, hr]) hc1
                  | _ =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    cases hstep
                · simp only [identStep, hevK, hl'', if_false]
                  exact ih'
              | crash => exact absurd hevK hc2
              | resetDev d' =>
                  have hc3 := ((hnoc u hwu hult).2.2 d').1
                  obtain ⟨hklen, hstep⟩ := reading_at (hevK : (readRun (State.empty dom dR) [] run)[u]? = _)
                  cases hr : run[u] with
                  | resetDev d'' =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    injection hstep with hd2
                    subst hd2
                    exact absurd (by rw [List.getElem?_eq_getElem hklen, hr]) hc3
                  | _ =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    cases hstep
              | _ =>
                simp only [identStep, hevK]
                exact ih'
      exact haliveKey j hij (Nat.le_refl j)
  · have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
    have hms := allSteps_at hR.guar.memorySafe hil
    have hI' : run[i] = .devWrite c v e :=
      Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hI)
    rw [hI'] at hms
    have hkw : e.kind = .write := hms.1
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨toHandle v, e, val, ev_of_run hI, ev_of_run hJ,
        ⟨ev_of_run hI, by rw [hkw]; rfl, rfl, hij, ?_, ?_⟩⟩)))))))))))
    intro k h1 h2
    refine ⟨?_, ?_, ?_⟩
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

    · have haliveKey : ∀ u, i < u → u ≤ j →
        identAlive (readX dom dR ua run).event e.loc (toHandle v) e i u = true := by
        intro u
        induction u with
        | zero => intro hu _; exact absurd hu (Nat.not_lt_zero i)
        | succ u ih =>
          intro hu hu2
          by_cases huw : u = i
          · subst huw
            exact identAlive_posting (by simp only [ev_of_run hI, readStep])
          · have hwu : i < u := by omega
            have ih' := ih hwu (by omega)
            have hult : u < j := by omega
            have hc1 := (hnovel u hwu hult).1
            have hc2 : (readX dom dR ua run).event u ≠ some .crash :=
              fun h => (hnovel u hwu hult).2.1 ((crash_reading (dR := dR) (dom := dom)).mpr h)
            have hc3 := (hnovel u hwu hult).2.2.1
            have hc4 := (hnovel u hwu hult).2.2.2
            unfold identAlive at ih' ⊢
            rw [identState_succ]
            cases hevK : (readX dom dR ua run).event u with
            | none =>
              simp only [identStep, hevK]
              exact ih'
            | some x =>
              cases x with
              | devWrite h'' e'' =>
                by_cases hid : (decide (h'' = toHandle v) && e''.same e) = true
                · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true,
                    decide_eq_false (show ¬u = i by omega), Bool.or_false]
                  exact ih'
                · have hnf : (decide (h'' = toHandle v) && e''.same e) = false := by
                    rw [← Bool.not_eq_true]; exact hid
                  simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                  exact ih'
              | drainDevTo h'' e'' v' =>
                obtain ⟨hklen, hstep⟩ := reading_at (hevK : (readRun (State.empty dom dR) [] run)[u]? = _)
                cases hr : run[u] with
                | drainDevTo c2 v2 e2 val2 =>
                  rw [hr] at hstep
                  simp only [readStep] at hstep
                  injection hstep with hh2 he2 hv2
                  rcases hc4 c2 v2 e2 val2 with h1 | h1 | h1
                  · exact absurd (by rw [List.getElem?_eq_getElem hklen, hr]) h1
                  · have hnf : (decide (h'' = toHandle v) && e''.same e) = false := by
                      rw [← Bool.not_eq_true]
                      intro htrue
                      rw [Bool.and_eq_true] at htrue
                      apply h1
                      refine ⟨?_, he2.symm.trans (Event.same_eq htrue.2 : e'' = e)⟩
                      have hcc := congrArg capOfHandle (hh2.symm.trans (decide_eq_true_iff.mp htrue.1))
                      simpa only [capOfHandle_toHandle] using hcc
                    simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                    exact ih'
                  · have h1r : identAlive (readX dom dR ua run).event e.loc (toHandle v) e i (u + 1) = true := by
                      unfold identAlive at h1 ⊢
                      rw [← htrans]
                      exact h1
                    unfold identAlive at h1r
                    rw [identState_succ] at h1r
                    exact h1r
                | _ =>
                  rw [hr] at hstep
                  simp only [readStep] at hstep
                  cases hstep
              | drainDev l'' =>
                by_cases hl'' : l'' = e.loc
                · subst hl''
                  obtain ⟨hklen, hstep⟩ := reading_at (hevK : (readRun (State.empty dom dR) [] run)[u]? = _)
                  cases hr : run[u] with
                  | drainDev l' =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    injection hstep with hl2
                    subst hl2
                    exact absurd (by rw [List.getElem?_eq_getElem hklen, hr]) hc1
                  | _ =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    cases hstep
                · simp only [identStep, hevK, hl'', if_false]
                  exact ih'
              | crash => exact absurd hevK hc2
              | resetDev d' =>
                  obtain ⟨hklen, hstep⟩ := reading_at (hevK : (readRun (State.empty dom dR) [] run)[u]? = _)
                  cases hr : run[u] with
                  | resetDev d'' =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    injection hstep with hd2
                    subst hd2
                    exact absurd (by rw [List.getElem?_eq_getElem hklen, hr]) (hc3 d')
                  | _ =>
                    rw [hr] at hstep
                    simp only [readStep] at hstep
                    cases hstep
              | _ =>
                simp only [identStep, hevK]
                exact ih'
      exact haliveKey j hij (Nat.le_refl j)
  · exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', _, toHandle h, shp, shp₂, ev_of_run (ua := ua) hI, ev_of_run (ua := ua) hJ, hij, fun k k1 k2 =>
        ⟨fun hev => (hnoc k k1 k2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hev),
          fun hev => (hnoc k k1 k2).2 ((crashWarm_reading (dR := dR) (dom := dom)).mpr hev)⟩⟩)))))))))))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inl
      ⟨c, d, toHandle h, _, shp, _, ev_of_run (ua := ua) hI, ev_of_run (ua := ua) hJ, (ctx_of_run hR hJ).trans hd,
        readStep_ofHw.trans hf⟩)⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, d, toHandle h, shp, _, ev_of_run (ua := ua) hI, ev_of_run (ua := ua) hJ, (ctx_of_run hR hJ).trans hd,
        readStep_ofHw.trans hf⟩)))⟩))

/-- A device compromised before a step in A is compromised before it in the reading. -/
theorem takenOver_read {dom : Ctx → Domain} {run : Run} {c : Ctx} {j : Nat} (h : TakenOver run c j) :
    (readX dom dR ua run).TakenOver c j := by
  obtain ⟨k, shp, hkj, hk, hnoc⟩ := h
  exact ⟨k, _, shp, hkj, ev_of_run hk, fun m h1 h2 =>
    ⟨fun hev => (hnoc m h1 h2).1 ((crash_reading (dR := dR) (dom := dom)).mpr hev),
      fun hev => (hnoc m h1 h2).2 ((crashWarm_reading (dR := dR) (dom := dom)).mpr hev)⟩⟩

end Gabbro.Core.AB
