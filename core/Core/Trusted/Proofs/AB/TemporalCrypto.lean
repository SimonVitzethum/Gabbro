module

public import Core.Trusted.Proofs.AB.Agree.Temporal
public import Core.Trusted.Proofs.AB.Agree.Crypto
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbBFind
public import Core.Trusted.Proofs.AB.Agree.Step.TemporalCrypto0

/-!
  Temporal safety of the reading, completed with the wrap and nonce clauses cryptographic
  hygiene already gives for the reading, which `Agree.Temporal` cannot import without a cycle.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}
/-- The reading of a run of A is temporally safe. -/
theorem agree_temporal {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Temporal (readX dom dR ua run) := by
  refine ⟨fun i ev c h he hu => ?_, fun i c key dest he => ?_, fun i c key nl v purpose algo dur nf he => ?_, fun f g base gen hf hg => ?_, fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_,
    fun i l w h e hi hnew => ?_, fun i l hi => ?_, ⟨fun i hh e v hi => ?_, fun i hh e v w hi hpend => ?_⟩⟩
  · by_cases hct : ∃ c' a b d fa fb t, ev = .ctEq c' a b d fa fb t
    · obtain ⟨c', a, b, d, fa, fb, t, rfl⟩ := hct
      obtain ⟨rfl, hh⟩ := hu
      exact Or.inl (ctEq_use hR he hh)
    · have hne : ∀ c' a b d fa fb t, ev ≠ .ctEq c' a b d fa fb t := fun c' a b d fa fb t h => hct ⟨c', a, b, d, fa, fb, t, h⟩
      obtain ⟨r, cap, hr, hcu, hcap, hc⟩ := use_of_ev hR he hu hne
      subst hcap hc
      by_cases hrec : Reclaiming ((State.empty dom dR).after (run.take i)) r
      · cases r with
        | free c via d shp => cases hcu; exact Or.inr (Or.inl (reclaims_of_free hR hr hrec))
        | erase c via =>
          cases hcu
          exact Or.inr (Or.inr ⟨Option.some.inj (he.symm.trans (ev_of_run hr)), revoked_of_erase hR hr hrec⟩)
        | _ => exact hrec.elim
      · exact Or.inl ⟨holds_of_use hR hr hcu hrec, live_of_use hR hr hcu hrec⟩
  · have h := (agree_cryptoHygiene hR).2.2.1 i c key dest he
    obtain ⟨_, ⟨b, size, gen, owner, label, kind, purpose, n, _, hb, _, hlive, _, hd, hholds, hdb, hdg, hwr⟩, _⟩ := h
    exact ⟨hd, hholds, hdb.trans hb, hwr, by rw [hdb, hdg]; exact hlive⟩
  · have h := (agree_cryptoHygiene hR).2.1 i c key (some (nl, v)) purpose algo dur nf he
    obtain ⟨_, _, _, _, hnc⟩ := h
    obtain ⟨hn, hh, hb, hl, _⟩ := (hnc nl v rfl).1
    exact ⟨hn, hh, hb, hl⟩
  · have once : ∀ f g, f < g → (readX dom dR ua run).Ends f base gen → (readX dom dR ua run).Ends g base gen → False := by
      intro f g hfg hf hg
      obtain ⟨r, cap, hr, hcu, hl, hgn, hnr⟩ := end_used hR hg
      have hgl : g < run.length := (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR hr hcu hnr
      rw [hl] at hcell
      exact noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hgl) hcell (hgen.symm.trans hgn) hlive f hfg hf
    rcases Nat.lt_trichotomy f g with h | h | h
    · exact (once f g h hf hg).elim
    · exact h
    · exact (once g f h hg hf).elim
  · by_cases hab : a = b
    · exact hab
    · rcases ha with ⟨c1, d1, y1, shp1, ha'⟩ | ⟨c1, d1, y1, shp1, cv1, ha'⟩ <;>
        rcases hb with ⟨c2, d2, y2, shp2, hb'⟩ | ⟨c2, d2, y2, shp2, cv2, hb'⟩
      · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ => 0) hab (Or.inl ha') (Or.inl hb')).elim
      · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) cv2 hab (Or.inl ha') (Or.inr hb')).elim
      · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 (fun _ => 0) hab (Or.inr ha') (Or.inl hb')).elim
      · exact (reading_freshGen _ run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cv1 cv2 hab (Or.inr ha') (Or.inr hb')).elim
  · obtain ⟨hw_ev, hww, hloc, hwlt, hlatest, hnodrain, hnocrash, hnoR⟩ := hnew
    have hri : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨c2, v2, E2, hrw, hh2, hl2, hc2, -, -⟩ := run_devWrite_of hw_ev
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
    have hlive : (readX dom dR ua run).LiveAt w v2.loc v2.gen := live_of_use hR hrw rfl
    have hh' : h = toHandle v2 ∧ e = E2 := by
      have h1 : (readRun (State.empty dom dR) [] run)[w]? = some (.devWrite (toHandle v2) E2) := by
        rw [reading_at_step hrw]
        simp only [readStep]
      have h2 : (readX dom dR ua run).event w = some (.devWrite (toHandle v2) E2) := h1
      rw [hw_ev] at h2
      have hpair := Option.some.inj h2
      injection hpair with hh1 he1
      exact ⟨hh1, he1⟩
    have hnoTo' : ∀ k, w < k → k < i → ∀ (c' : Ctx) (v' : Cap) (e' : Event) (val' : Nat), run[k]? ≠ some (.drainDevTo c' v' e' val') ∨ ¬(v' = v2 ∧ e' = E2) ∨ identAlive (fun k => (run[k]?).bind Step.evOf) E2.loc (toHandle v2) E2 w (k + 1) = true := by
      intro k hk1 hk2 c' v' e' val'
      by_cases hnm : v' = v2 ∧ e' = E2
      · refine Or.inr (Or.inr ?_)
        have hal : identAlive (readX dom dR ua run).event l h e w (k + 1) = true := identAlive_antitone (by omega) (by omega) hnoR.2
        unfold identAlive at hal ⊢
        rw [← hh'.1, ← hh'.2, hloc, identState_evOf_readX]
        exact hal
      · exact Or.inr (Or.inl hnm)
    refine ⟨by rw [← hh2]; exact hlive, ?_, ?_⟩
    rintro ⟨f, hf, hend⟩
    have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hri).1
    rw [show run[i] = .drainDev l from
      Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hri).1).symm.trans hri)] at hms
    obtain ⟨c3, via3, ev3, hfind, -, hu, -, -⟩ := hms
    obtain ⟨_, cell, hcell, hlive3, hgen3⟩ := hu
    have hlatest' : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l ∨ ∃ k', k < k' ∧ k' < i ∧ (run[k']? = some (.drainDev l) ∨ run[k']? = some .crash ∨ (∃ d, run[k']? = some (.resetDev d)) ∨ ∃ c' val', run[k']? = some (.drainDevTo c' v e val') ∧ identAlive (fun k => (run[k]?).bind Step.evOf) l (toHandle v) e k (k' + 1) = false) := by
      intro k hk1 hk2 c v e hk3
      have hms2 := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms2
      rcases hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms2.1]; rfl) with hh | ⟨k', hk1', hk2', hk3'⟩
      · exact Or.inl hh
      · refine Or.inr ⟨k', hk1', hk2', ?_⟩
        rcases hk3' with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
        · exact Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | drainDev l'' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hl'
              subst hl'
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep)
        · exact Or.inr (Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hc
            cases hru : run[k'] with
            | crash => rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | resetDev d' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hd2
              subst hd2
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          obtain ⟨hklen, hstep⟩ := reading_at hd.1
          cases hru : run[k'] with
          | drainDevTo c'' v'' e'' val'' =>
            rw [hru] at hstep
            simp only [readStep] at hstep
            injection hstep with hh2 he2 hv2
            subst he2
            subst hv2
            have hv2' : v'' = v := by
              have hcc := congrArg capOfHandle hh2.symm
              simpa only [capOfHandle_toHandle] using hcc
            subst hv2'
            exact ⟨c'', v', by rw [List.getElem?_eq_getElem hklen, hru], by
              unfold identAlive at hd ⊢
              rw [identState_evOf_readX]
              exact hd.2⟩
          | _ =>
            rw [hru] at hstep
            simp only [readStep, reduceCtorEq] at hstep
    have hfind2 : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hR hrw (hl2.symm.trans hloc) hwlt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3), fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR.1 k hk1 hk2 d (ev_of_run hk3)) hlatest' hnoTo'
    have hvia3 : via3 = v2 := congrArg (fun p : Ctx × Cap × Event => p.2.1) (Option.some.inj (hfind.symm.trans hfind2))
    subst hvia3
    rw [← hh2] at hend
    exact noEnds dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
      hcell hgen3.symm hlive3 f hf hend
    have hri2 : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨c4, v4, E4, hrw4, hh4, hl4, hc4, -, -⟩ := run_devWrite_of hw_ev
    have hms4 := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hri2).1
    rw [show run[i] = .drainDev l from
      Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hri2).1).symm.trans hri2)] at hms4
    obtain ⟨c5, via5, ev5, hfind5, -, hu5, hw5, -⟩ := hms4
    have hlatest5 : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l ∨ ∃ k', k < k' ∧ k' < i ∧ (run[k']? = some (.drainDev l) ∨ run[k']? = some .crash ∨ (∃ d, run[k']? = some (.resetDev d)) ∨ ∃ c' val', run[k']? = some (.drainDevTo c' v e val') ∧ identAlive (fun k => (run[k]?).bind Step.evOf) l (toHandle v) e k (k' + 1) = false) := by
      intro k hk1 hk2 c v e hk3
      have hms5 := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms5
      rcases hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms5.1]; rfl) with hh | ⟨k', hk1', hk2', hk3'⟩
      · exact Or.inl hh
      · refine Or.inr ⟨k', hk1', hk2', ?_⟩
        rcases hk3' with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
        · exact Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | drainDev l'' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hl'
              subst hl'
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep)
        · exact Or.inr (Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hc
            cases hru : run[k'] with
            | crash => rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | resetDev d' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hd2
              subst hd2
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          obtain ⟨hklen, hstep⟩ := reading_at hd.1
          cases hru : run[k'] with
          | drainDevTo c'' v'' e'' val'' =>
            rw [hru] at hstep
            simp only [readStep] at hstep
            injection hstep with hh2 he2 hv2
            subst he2
            subst hv2
            have hv2' : v'' = v := by
              have hcc := congrArg capOfHandle hh2.symm
              simpa only [capOfHandle_toHandle] using hcc
            subst hv2'
            exact ⟨c'', v', by rw [List.getElem?_eq_getElem hklen, hru], by
              unfold identAlive at hd ⊢
              rw [identState_evOf_readX]
              exact hd.2⟩
          | _ =>
            rw [hru] at hstep
            simp only [readStep, reduceCtorEq] at hstep
    have hh4' : h = toHandle v4 ∧ e = E4 := by
      have h1 : (readRun (State.empty dom dR) [] run)[w]? = some (.devWrite (toHandle v4) E4) := by
        rw [reading_at_step hrw4]
        simp only [readStep]
      have h2 : (readX dom dR ua run).event w = some (.devWrite (toHandle v4) E4) := h1
      rw [hw_ev] at h2
      have hpair := Option.some.inj h2
      injection hpair with hh1 he1
      exact ⟨hh1, he1⟩
    have hnoTo4 : ∀ k, w < k → k < i → ∀ (c' : Ctx) (v' : Cap) (e' : Event) (val' : Nat), run[k]? ≠ some (.drainDevTo c' v' e' val') ∨ ¬(v' = v4 ∧ e' = E4) ∨ identAlive (fun k => (run[k]?).bind Step.evOf) E4.loc (toHandle v4) E4 w (k + 1) = true := by
      intro k hk1 hk2 c' v' e' val'
      by_cases hnm : v' = v4 ∧ e' = E4
      · refine Or.inr (Or.inr ?_)
        have hal : identAlive (readX dom dR ua run).event l h e w (k + 1) = true := identAlive_antitone (by omega) (by omega) hnoR.2
        unfold identAlive at hal ⊢
        rw [← hh4'.1, ← hh4'.2, hloc, identState_evOf_readX]
        exact hal
      · exact Or.inr (Or.inl hnm)
    have hfind6 : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c4, v4, E4) :=
      devPending_find_of_devWrite hR hrw4 (hl4.symm.trans hloc) hwlt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri2).1)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3), fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR.1 k hk1 hk2 d (ev_of_run hk3)) hlatest5 hnoTo4
    have hvia6 : via5 = v4 := congrArg (fun p : Ctx × Cap × Event => p.2.1) (Option.some.inj (hfind5.symm.trans hfind6))
    subst hvia6
    have hc5 : c5 = c4 := congrArg (fun p : Ctx × Cap × Event => p.1) (Option.some.inj (hfind5.symm.trans hfind6))
    subst hc5
    have hctx6 : e.ctx = c5 := by
      have h1 := ctx_of_run hR hrw4
      obtain ⟨hk6, hs6⟩ := reading_at (hw_ev : (readRun (State.empty dom dR) [] run)[w]? = _)
      have hget6 : run[w] = .devWrite c5 via5 E4 := Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hrw4).1).symm.trans hrw4)
      rw [hget6] at hs6
      rw [← hs6] at h1
      exact h1
    exact drain_no_loses_of_usable hR hri2 hh4 hctx6 (by rw [← hh4]; exact hw5) hu5
  · have hil : i < run.length := (List.getElem?_eq_some_iff.mp (run_drain_of hi)).1
    have hms := allSteps_at hR.guar.memorySafe hil
    rw [show run[i] = .drainDev l from
      Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans (run_drain_of hi))] at hms
    obtain ⟨c3, via3, ev3, hfind, -, hu, -, -⟩ := hms
    have hloc3 : ev3.loc = l := by
      have h2 := List.find?_some hfind
      exact decide_eq_true_iff.mp h2
    obtain ⟨w, hh, e, hev, hctx, hwr, hloc, hval, hwlt, hmax, hnodrain, hnocrash, hnoR, hnoTo⟩ := pending_find_reading hR.fit i (Nat.le_of_lt hil) l c3 via3 ev3 hfind hloc3
    have haliveKey : ∀ u, w < u → u ≤ i → identAlive (readX dom dR ua run).event l hh e w u = true := by
      intro u
      induction u with
      | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
      | succ u ih =>
        intro hu hu2
        by_cases huw : u = w
        · subst huw
          exact identAlive_posting hev
        · have hwu : w < u := by omega
          have ih' := ih hwu (by omega)
          have hui : u < i := by omega
          unfold identAlive at ih' ⊢
          rw [identState_succ]
          cases hevK : (readX dom dR ua run).event u with
          | none =>
            simp only [identStep, hevK]
            exact ih'
          | some x =>
            cases x with
            | devWrite h'' e'' =>
              by_cases hid : (decide (h'' = hh) && e''.same e) = true
              · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true, decide_eq_false (show ¬u = w by omega), Bool.or_false]
                exact ih'
              · have hnf : (decide (h'' = hh) && e''.same e) = false := by
                  rw [← Bool.not_eq_true]; exact hid
                simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                exact ih'
            | drainDevTo h'' e'' v'' =>
              rcases hnoTo u hwu hui h'' e'' v'' with hne | hnp | hal
              · exact absurd hevK hne
              · have hnf : (decide (h'' = hh) && e''.same e) = false := by
                  rw [← Bool.not_eq_true]
                  intro htrue
                  rw [Bool.and_eq_true] at htrue
                  exact hnp ⟨decide_eq_true_iff.mp htrue.1, Event.same_eq htrue.2⟩
                simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                exact ih'
              · unfold identAlive at hal
                rw [identState_succ] at hal
                exact hal
            | drainDev l'' =>
              by_cases hl'' : l'' = l
              · subst hl''
                exact absurd hevK (hnodrain u hwu hui)
              · simp only [identStep, hevK, hl'', if_false]
                exact ih'
            | crash => exact absurd hevK (hnocrash u hwu hui)
            | resetDev d' => exact absurd hevK (hnoR u hwu hui d')
            | _ =>
              simp only [identStep, hevK]
              exact ih'
    exact ⟨w, hh, e, hev, hwr, hloc, hwlt, fun w' h' e' hw1 hw2 hev hwr' => hmax w' h' e' hw1 hw2 hev hwr', hnodrain, hnocrash, hnoR, haliveKey i hwlt (Nat.le_refl i)⟩
  · obtain ⟨hilen, hstep⟩ := reading_at hi
    cases hr : run[i] with
    | drainDevTo c'' v'' e'' val =>
      rw [hr] at hstep
      simp only [readStep] at hstep
      injection hstep with hh' he' hv'
      subst he'
      have hms := allSteps_at hR.guar.memorySafe hilen
      rw [hr] at hms
      obtain ⟨hmem, -, hu, -, hcell, hc1, hc2, hc3, hc4, hc5, hc6⟩ := hms
      have hseg := (vis_run (dR := dR) dom run hR.guar.memorySafe (hR.guar.faithful hR.coh)
        (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
        (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) i (Nat.le_of_lt hilen)).2.2
      obtain ⟨w, hw_ev, hw_wr, hw_int⟩ := hseg (c'', v'', e) hmem
      have hwlen : w < i := by
        have h1 := (List.getElem?_eq_some_iff.mp hw_ev).1
        rwa [readRun_take_length _ _ (Nat.le_of_lt hilen)] at h1
      have haliveKeyT : ∀ u, w < u → u ≤ i → identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take i))[j_1]?) e.loc (toHandle v'') e w u = true := by
        intro u
        induction u with
        | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
        | succ u ih =>
          intro hu hu2
          by_cases huw : u = w
          · subst huw
            exact identAlive_posting hw_ev
          · have hwu : w < u := by omega
            have ih' := ih hwu (by omega)
            have hui : u < (readRun (State.empty dom dR) [] (run.take i)).length := by
              rw [readRun_take_length _ _ (Nat.le_of_lt hilen)]; omega
            have hc := hw_int u hwu hui
            unfold identAlive at ih' ⊢
            rw [identState_succ]
            cases hevK : (readRun (State.empty dom dR) [] (run.take i))[u]? with
            | none =>
              simp only [identStep, hevK]
              exact ih'
            | some x =>
              cases x with
              | devWrite h'' e'' =>
                by_cases hid : (decide (h'' = toHandle v'') && e''.same e) = true
                · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true, decide_eq_false (show ¬u = w by omega), Bool.or_false]
                  exact ih'
                · have hnf : (decide (h'' = toHandle v'') && e''.same e) = false := by
                    rw [← Bool.not_eq_true]; exact hid
                  simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                  exact ih'
              | drainDevTo h'' e'' val'' =>
                rcases hc.2.2.2 h'' e'' val'' with hne | hnp | hal
                · exact absurd hevK hne
                · have hnf : (decide (h'' = toHandle v'') && e''.same e) = false := by
                    rw [← Bool.not_eq_true]
                    intro htrue
                    rw [Bool.and_eq_true] at htrue
                    exact hnp ⟨decide_eq_true_iff.mp htrue.1, Event.same_eq htrue.2⟩
                  simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                  exact ih'
                · unfold identAlive at hal
                  rw [identState_succ] at hal
                  exact hal
              | drainDev l'' =>
                by_cases hl'' : l'' = e.loc
                · subst hl''
                  exact absurd hevK hc.1
                · simp only [identStep, hevK, hl'', if_false]
                  exact ih'
              | crash => exact absurd hevK hc.2.1
              | resetDev d' => exact absurd hevK (hc.2.2.1 d')
              | _ =>
                simp only [identStep, hevK]
                exact ih'
      have halT2 : identAlive (readX dom dR ua run).event e.loc hh e w i = true := by
        have h1 := haliveKeyT i hwlen (Nat.le_refl i)
        unfold identAlive at h1 ⊢
        rw [hh', identState_congr (f := (readX dom dR ua run).event)
          (g := fun j_1 => (readRun (State.empty dom dR) [] (run.take i))[j_1]?) (fun a2 ha2 => by
            by_cases hjlt : i < run.length
            · exact prefix_get hjlt a2 (by
              rw [readRun_take_length _ _ (Nat.le_of_lt hilen)]; exact ha2)
            · have hieq : i = run.length := by omega
              subst hieq
              simp only [List.take_of_length_le (Nat.le_refl _), readX, Execution.ofList])]
        exact h1
      refine ⟨w, by subst hh'; exact (reading_get_prefix _ run hwlen (Nat.le_of_lt hilen)).trans hw_ev, hw_wr, rfl, hwlen, fun k hk1 hk2 => ⟨?_, ?_, ?_⟩, halT2⟩
      · intro hev
        obtain ⟨hklen, hstep2⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
        cases hr2 : run[k] with
        | drainDev l' =>
          rw [hr2] at hstep2
          simp only [readStep] at hstep2
          injection hstep2 with hl'
          subst hl'
          exact (hw_int k hk1 (by rw [readRun_take_length _ _ (Nat.le_of_lt hilen)]; exact hk2)).1
            ((reading_get_prefix _ run hk2 (Nat.le_of_lt hilen)).symm.trans hev)
        | _ =>
          rw [hr2] at hstep2
          simp only [readStep] at hstep2
          cases hstep2
      · intro hev
        exact (hw_int k hk1 (by rw [readRun_take_length _ _ (Nat.le_of_lt hilen)]; exact hk2)).2.1
          ((reading_get_prefix _ run hk2 (Nat.le_of_lt hilen)).symm.trans hev)
      · intro d hev
        obtain ⟨hklen, hstep2⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[k]? = _)
        cases hr2 : run[k] with
        | resetDev d' =>
          rw [hr2] at hstep2
          simp only [readStep] at hstep2
          injection hstep2 with hd'
          subst hd'
          exact (hw_int k hk1 (by rw [readRun_take_length _ _ (Nat.le_of_lt hilen)]; exact hk2)).2.2.1 d
            ((reading_get_prefix _ run hk2 (Nat.le_of_lt hilen)).symm.trans hev)
        | _ =>
          rw [hr2] at hstep2
          simp only [readStep] at hstep2
          cases hstep2
    | _ =>
      rw [hr] at hstep
      simp only [readStep] at hstep
      cases hstep

  · obtain ⟨hw_ev, -, -, -, -⟩ := hpend
    obtain ⟨hilen, hstep⟩ := reading_at hi
    cases hr : run[i] with
    | drainDevTo c'' v'' e'' val =>
      rw [hr] at hstep
      simp only [readStep] at hstep
      injection hstep with hh' he' hv'
      subst he'
      obtain ⟨c2, v2, E2, hrw, hh2, hl2, hc2, -, -⟩ := run_devWrite_of hw_ev
      have hlive : (readX dom dR ua run).LiveAt w v2.loc v2.gen := live_of_use hR hrw rfl
      have hms := allSteps_at hR.guar.memorySafe hilen
      rw [hr] at hms
      obtain ⟨hmem, -, hu, hwr2, cell, hcell, -, -, -, -, -, -⟩ := hms
      have hc : e.ctx = c'' := devPending_ctx_take hR.fit i (Nat.le_of_lt hilen) (c'', v'', e) hmem
      have hwr : hh.write = true := by
        rw [hh']
        exact hwr2
      refine ⟨by rw [← hh2]; exact hlive, ?_, ?_⟩
      · rintro ⟨f, hf, hend⟩
        rw [hh'] at hend
        obtain ⟨-, cell', hcell', hlive3, hgen3⟩ := hu
        exact noEnds dom run hR.guar.memorySafe
          (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (Nat.le_of_lt hilen)
          hcell' hgen3.symm hlive3 f hf hend
      · rintro ⟨k, hb1, hki, hloses, hro | hnogive⟩
        · rw [hwr] at hro; cases hro
        · obtain ⟨g, hgi, hgives, hnone⟩ := held_inv' dom run dom
            (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hilen) c'' v'' hu.1
          rw [hc, ← hh'.symm] at hloses hnogive
          rcases Nat.lt_trichotomy g k with hlt | heq | hgt
          · exact hnone k hlt hki hloses
          · exact hnogive g (by omega) hgi hgives
          · exact hnogive g (by omega) hgi hgives
    | _ =>
      rw [hr] at hstep
      simp only [readStep] at hstep
      cases hstep

end Gabbro.Core.AB
