module

public import Core.Trusted.Proofs.AB.CrashUpdates
public import Core.Trusted.Proofs.AB.CrashSets.B

/- A step of A sets a word exactly when B reads it as a zeroing, fresh creation, partial reset
   or fault of the word, and updates of A and B agree. Split out of `Agree/Crash` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- An update B reads is an update of the same step of A. -/
theorem updates_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l : Nat} (h : (readX dom dR ua run).Updates u l) : UpdatesStep (State.empty dom dR) run u l := by
  rcases h with hw' | hz | hfresh | hreset | hf
  · rcases hw' with ⟨hh, e, a, d, he, hw, hl⟩ | ⟨l', w, hh2, e, he, hl', _hew, _hkw, _hloc, _hlt⟩ |
      ⟨hh, e, val, w, he, hl, _⟩ | ⟨l', v, he, hl⟩
    · obtain ⟨c, v, E, a', d', hr, hl', _, hk', _⟩ := run_access_of he
      exact ⟨_, hr, Or.inl ⟨by rw [← hk']; exact hw, by rw [← hl']; exact hl⟩⟩
    · exact ⟨_, run_drainDev_of he, Or.inl hl'⟩
    · obtain ⟨hku, hread⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[u]? = _)
      cases hst : run[u] with
      | drainDevTo c' v' e' val' =>
        rw [hst] at hread
        dsimp only [readStep] at hread
        injection hread with h1 h2 h3
        subst h1
        subst h2
        subst h3
        exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨hku, hst⟩, Or.inl hl⟩
      | _ =>
        rw [hst] at hread
        simp only [readStep, ↓reduceCtorEq] at hread
    · obtain ⟨hku, hread⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[u]? = _)
      have hstep : run[u]? = some (.undWrite l' v) := by
        cases hst : run[u] with
        | undWrite l'' v'' =>
          rw [hst] at hread
          dsimp only [readStep] at hread
          injection hread with h1 h2
          subst h1
          subst h2
          exact List.getElem?_eq_some_iff.mpr ⟨hku, hst⟩
        | _ =>
          rw [hst] at hread
          simp only [readStep, ↓reduceCtorEq] at hread
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hstep).1
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [List.getElem?_eq_getElem hlt] at hstep
      rw [Option.some.inj hstep] at hms
      exact (hms : False).elim
  · rcases hz with ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, h1, h2, hnk⟩ |
      ⟨c, hh, he, hcov⟩
    · obtain ⟨kd', ex, shp, hr, _, _⟩ := run_alloc_of he
      exact ⟨_, hr, Or.inr ⟨Bool.eq_false_iff.mpr fun ht => hnk ((keepsAt_run hR hr).mpr ht), h1, h2⟩⟩
    · obtain ⟨via, hr, hv⟩ := run_erase_of he
      subst hv
      exact ⟨_, hr, Or.inr ((cover_iff hR hr rfl l).mpr hcov)⟩
  · obtain ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, content, he, h1, h2, hnk⟩ := hfresh
    obtain ⟨kd', ex, shp2, content2, hr, _, _⟩ := run_allocFresh_of he
    exact ⟨_, hr, Or.inr ⟨Bool.eq_false_iff.mpr fun ht => hnk ((crypto_keepsAt_run_fresh hR hr).mpr ht), h1, h2⟩⟩
  · obtain ⟨r, hr, hs⟩ := (sets_iff hR u l).mp (Or.inl (Or.inl (Or.inr (Or.inr hreset))))
    exact ⟨r, hr, Or.inr hs⟩
  · obtain ⟨v, he⟩ := hf
    exact ⟨_, run_fault_of he, Or.inr rfl⟩

/-- An update of a step of A is an update B reads. -/
theorem updates_AB {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l : Nat} (h : UpdatesStep (State.empty dom dR) run u l) : (readX dom dR ua run).Updates u l := by
  obtain ⟨r, hr, hw | hs⟩ := h
  · cases r with
    | access c v ev a d =>
      obtain ⟨h1, h2⟩ := hw
      unfold Execution.Updates Execution.WritesAt
      refine Or.inl (Or.inl ?_)
      exact ⟨_, _, _, _, ev_of_run hr, h1, h2⟩
    | drainDev l' =>
      have hl' : l' = l := hw
      subst hl'
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      have hrr : run[u] = Step.drainDev l' := by
        have h2 := hr
        rw [List.getElem?_eq_getElem hlt] at h2
        exact Option.some.inj h2
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [hrr] at hms
      obtain ⟨c, via, ev, hp0, hlocE⟩ := hms
      obtain ⟨w, h, e, hev, -, hwr, hloc, -, hltw, hlatest, hdrain, hcrash, hreset⟩ :=
        pending_find_reading hR.fit u hlt.le l' c via ev hp0 hlocE.1
      unfold Execution.Updates Execution.WritesAt
      refine Or.inl (Or.inr ?_)
      have haliveKey : ∀ u', w < u' → u' ≤ u →
          identAlive (readX dom dR ua run).event l' h e w u' = true := by
        intro u'
        induction u' with
        | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
        | succ u' ih =>
          intro hu hu2
          by_cases huw : u' = w
          · subst huw
            exact identAlive_posting hev
          · have hwu : w < u' := by omega
            have ih' := ih hwu (by omega)
            have hui : u' < u := by omega
            unfold identAlive at ih' ⊢
            rw [identState_succ]
            cases hevK : (readX dom dR ua run).event u' with
            | none =>
              simp only [identStep, hevK]
              exact ih'
            | some x =>
              cases x with
              | devWrite h'' e'' =>
                by_cases hid : (decide (h'' = h) && e''.same e) = true
                · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true,
                  decide_eq_false (show ¬u' = w by omega), Bool.or_false]
                  exact ih'
                · have hnf : (decide (h'' = h) && e''.same e) = false := by
                    rw [← Bool.not_eq_true]; exact hid
                  simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                  exact ih'
              | drainDevTo h'' e'' v'' =>
                rcases hreset.2 u' hwu hui h'' e'' v'' with hne | hnp | hal
                · exact absurd hevK hne
                · have hnf : (decide (h'' = h) && e''.same e) = false := by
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
                by_cases hl'' : l'' = l'
                · subst hl''
                  exact absurd hevK (hdrain u' hwu hui)
                · simp only [identStep, hevK, hl'', if_false]
                  exact ih'
              | crash => exact absurd hevK (hcrash u' hwu hui)
              | resetDev d' => exact absurd hevK (hreset.1 u' hwu hui d')
              | _ =>
                simp only [identStep, hevK]
                exact ih'
      exact Or.inl ⟨l', w, h, e, ev_of_run hr, rfl, hev, hwr, hloc, hltw, (fun w' h' e' hw1 hw2 hev' hw'w => hlatest w' h' e' hw1 hw2 hev' hw'w), hdrain, hcrash, hreset.1, haliveKey u hltw (Nat.le_refl u)⟩
    | drainDevTo c via ev val =>
      have hl' : ev.loc = l := hw
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      have hrr : run[u] = Step.drainDevTo c via ev val := by
        have h2 := hr
        rw [List.getElem?_eq_getElem hlt] at h2
        exact Option.some.inj h2
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [hrr] at hms
      have hseg := (vis_run (dR := dR) dom run hR.guar.memorySafe (hR.guar.faithful hR.coh)
        (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
        (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) u (Nat.le_of_lt hlt)).2.2
      obtain ⟨w, hw_ev, hw_wr, hw_int⟩ := hseg (c, via, ev) hms.1
      have hwlen : w < u := by
        have h1 := (List.getElem?_eq_some_iff.mp hw_ev).1
        rwa [readRun_take_length _ _ (Nat.le_of_lt hlt)] at h1
      have hpend : pendingDevWriteAt (readX dom dR ua run).event ev.loc w u (toHandle via) ev := by
        have haliveU0 := identAlive_of_segment (entry := (c, via, ev)) hw_ev
          (fun k hk1 hk2 => hw_int k hk1 hk2)
        have haliveU : identAlive (fun j => (readRun (State.empty dom dR) [] (run.take u))[j]?)
            ev.loc (toHandle via) ev w u = true := by
          nth_rewrite 2 [← readRun_take_length _ _ (Nat.le_of_lt hlt)]
          exact haliveU0
        refine ⟨(reading_get_prefix _ run hwlen (Nat.le_of_lt hlt)).trans hw_ev, hw_wr, rfl,
          hwlen, fun k hk1 hk2 => ⟨?_, ?_, ?_⟩, ?_⟩
        · intro hev
          exact (hw_int k hk1 (by rw [readRun_take_length _ _ (Nat.le_of_lt hlt)]; exact hk2)).1
            ((reading_get_prefix _ run hk2 (Nat.le_of_lt hlt)).symm.trans hev)
        · intro hev
          exact (hw_int k hk1 (by rw [readRun_take_length _ _ (Nat.le_of_lt hlt)]; exact hk2)).2.1
            ((reading_get_prefix _ run hk2 (Nat.le_of_lt hlt)).symm.trans hev)
        · intro d hev
          exact (hw_int k hk1 (by rw [readRun_take_length _ _ (Nat.le_of_lt hlt)]; exact hk2)).2.2.1 d
            ((reading_get_prefix _ run hk2 (Nat.le_of_lt hlt)).symm.trans hev)
        · unfold identAlive at haliveU ⊢
          rw [← identState_congr (f := (readX dom dR ua run).event)
            (g := fun j => (readRun (State.empty dom dR) [] (run.take u))[j]?)
            (fun j hj => reading_get_prefix _ run hj (Nat.le_of_lt hlt))] at haliveU
          exact haliveU
      unfold Execution.Updates Execution.WritesAt
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨toHandle via, ev, val, w, ev_of_run hr, hl', hpend⟩)))
    | undWrite l' v =>
      unfold Execution.Updates Execution.WritesAt
      exact Or.inl (Or.inr (Or.inr (Or.inr ⟨l', v, ev_of_run hr, hw⟩)))
    | _ => exact hw.elim
  · cases r with
    | alloc c base size lb kd p du ly ex shp =>
      exact Or.inr (Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((keepsAt_run hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩))
    | allocFresh c base size lb kd p du ly ex shp content =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, content, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((crypto_keepsAt_run_fresh hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩))
    | erase c via => exact Or.inr (Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, (cover_iff hR hr rfl l).mp hs⟩))
    | resetDev d =>
      rcases (sets_iff hR u l).mpr ⟨Step.resetDev d, hr, hs⟩ with (hcase | hf) | hund
      · rcases hcase with hz | hfr
        · rcases hz with ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, -, -, -⟩ |
            ⟨c, hh, he, -⟩
          · have hev2 : (readX dom dR ua run).event u = some (.resetDev d) :=
              ev_of_run (dR := dR) (dom := dom) hr
            rw [he] at hev2
            cases hev2
          · have hev2 : (readX dom dR ua run).event u = some (.resetDev d) :=
              ev_of_run (dR := dR) (dom := dom) hr
            rw [he] at hev2
            cases hev2
        · rcases hfr with hfresh | hreset
          · obtain ⟨c', base', size', gen', o', lb', kd', p', du', ly', shp', content', he',
              -, -, -⟩ := hfresh
            have hev2 : (readX dom dR ua run).event u = some (.resetDev d) :=
              ev_of_run (dR := dR) (dom := dom) hr
            rw [he'] at hev2
            cases hev2
          · exact Or.inr (Or.inr (Or.inr (Or.inl hreset)))
      · obtain ⟨v, he⟩ := hf
        have heF : (readX dom dR ua run).event u = some (.fault l v) := he
        have hev2 : (readX dom dR ua run).event u = some (.resetDev d) :=
          ev_of_run (dR := dR) (dom := dom) hr
        rw [heF] at hev2
        cases hev2
      · obtain ⟨l', v, he, -⟩ := hund
        have heU : (readX dom dR ua run).event u = some (.undWrite l' v) := he
        have hev2 : (readX dom dR ua run).event u = some (.resetDev d) :=
          ev_of_run (dR := dR) (dom := dom) hr
        rw [heU] at hev2
        cases hev2
    | fault l' v =>
      have hl : l' = l := hs
      subst hl
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, ev_of_run hr⟩)))
    | undWrite l' v =>
      exact Or.inl (Or.inr (Or.inr (Or.inr ⟨l', v, ev_of_run hr, hs⟩)))
    | _ => exact hs.elim

end Gabbro.Core.AB
