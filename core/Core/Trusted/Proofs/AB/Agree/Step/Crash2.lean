module
public import Core.Trusted.Proofs.AB.Agree.Erasure
public import Core.Trusted.Proofs.AB.Run.Read.BypassRead
public import Core.Trusted.Proofs.AB.Agree.Crash
public import Core.Trusted.Proofs.AB.Agree.Step.Crash2Base
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbBFind
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}



/-- Every image B allows at a crash of the reading is one A's crash images allow, at either
    word atomicity: with `atomic = false` a torn value's bytes come from B's candidate values,
    which are candidate values on A (the seed is the initial durable contents), except across a
    certainly durable word-setting update, transferred by `must` and `sets_iff` exactly as A
    blocks it. Sources before the crash only: Hb on B becomes the index bound on A. -/
theorem image_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (atomic : Bool) {k : Nat} (hk : (readX dom dR ua run).event k = some .crash ∨
      (readX dom dR ua run).event k = some .crashWarm) {img : Nat → Nat}
    (h : (readX dom dR ua run).DurableImage k img atomic) :
    DurableImageStep (State.empty dom dR) run k img atomic := by
  have hkS : ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := by
    rcases hk with hk | hk <;> exact isSome_of_event hk
  have hkr : (readRun (State.empty dom dR) [] run)[k]? = some .crash ∨
      (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
    rcases hk with hk | hk
    · exact Or.inl hk
    · exact Or.inr hk
  have must : ∀ u l, UpdatesStep (State.empty dom dR) run u l → u < k → MustPersistStep (State.empty dom dR) run u l k →
      (readX dom dR ua run).MustPersist u l k := by
    intro u l hu huk hm
    obtain ⟨r, hr, _⟩ := id hu
    have huS := isSome_of_run (dR := dR) (dom := dom) hr
    obtain ⟨p, hp, hup, hpk, hnc⟩ := hm
    obtain ⟨rp, hrp, _⟩ := id hp
    rcases (persists_iff hR p l).mpr hp with ⟨c, h, hpe, hcov⟩ | hwb
    · rcases hkr with hkr | hkr
      · exact ⟨p, c, h, hpe, hcov, stepHb_read hR hup, hb_to_crash hpk (isSome_of_run hrp) hkr, (noCrash_iff hR huS (isSome_of_run hrp)).mpr hnc⟩
      · exact ⟨p, c, h, hpe, hcov, stepHb_read hR hup, hb_to_crashWarm hpk (isSome_of_run hrp) hkr, (noCrash_iff hR huS (isSome_of_run hrp)).mpr hnc⟩
    · exfalso
      have hsp : ∀ (i : Nat) (c : Ctx) (d : Domain), run[i]? ≠ some (Step.spawn c 0 d) :=
        fun i c d he => (agree_spawnOnce (ua := ua) hR.guar.confinement (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)).1 i c d (ev_of_run (ua := ua) (dR := dR) (dom := dom) he)
      obtain ⟨k', hk1, hk2, hk3⟩ := stepHb_to_hw hsp hup (run_writeBack_of hwb) rfl (fun e => by cases e)
        (fun e => by cases e) (fun l e => by cases e) (fun c via ev val he => by cases he)
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        obtain ⟨r', hr', hw'⟩ := hu
        rcases hk3 with hk3 | hk3 <;> rw [hk3] at hr' <;> cases hr' <;> rcases hw' with h' | h' <;> cases h'
      · exact hnc k' hk3 e hk2
  have mayBA : ∀ u' l, (readX dom dR ua run).Updates u' l → (readX dom dR ua run).MayPersist u' l k →
      MayPersistStep (State.empty dom dR) run u' l k := by
    intro u' l hu' hmay
    obtain ⟨r, hr, _⟩ := id (updates_BA hR hu')
    have huS := isSome_of_run (dR := dR) (dom := dom) hr
    rcases hmay with hz | hfresh | hreset | hf | ⟨p, hp, hnotb, hpk, hnc, hup⟩ | ⟨hw1, hnck⟩ |
      ⟨p, hp, hpu, hpk, hnc⟩ | ⟨l', vv, he, hl'⟩
    · exact Or.inl ((sets_iff hR u' l).mp (Or.inl (Or.inl (Or.inl hz))))
    · exact Or.inl ((sets_iff hR u' l).mp (Or.inl (Or.inl (Or.inr (Or.inl hfresh)))))
    · exact Or.inl ((sets_iff hR u' l).mp (Or.inl (Or.inl (Or.inr (Or.inr hreset)))))
    · exact Or.inl ((sets_iff hR u' l).mp (Or.inl (Or.inr hf)))
    · obtain ⟨rp, hrp, _⟩ := (persists_iff hR p l).mp hp
      exact Or.inr (Or.inl ⟨p, (persists_iff hR p l).mp hp, fun hs => hnotb (stepHb_read hR hs), hR.hb _ _ hpk,
        (noCrash_iff hR huS (isSome_of_run hrp)).mp hnc, hup⟩)
    · rcases hw1 with ⟨hh, e, a, d, he, hw1w, hw2⟩ | ⟨l'', w, hh2, e, he, hl'', _hew, _hkw, _hloc, _hlt⟩ |
        ⟨hh, e, val, w, he, hl, _hpend⟩ | ⟨l'', vv, he, hl''⟩
      · obtain ⟨c, v, E, a', d', hrr, hl', _, hk', _⟩ := run_access_of he
        rw [hr] at hrr
        cases hrr
        exact Or.inr (Or.inr (Or.inl ⟨_, hr, ⟨by rw [← hk']; exact hw1w, by rw [← hl']; exact hw2⟩,
          (noCrash_iff hR huS hkS).mp hnck⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨_, run_drainDev_of he, hl'', (noCrash_iff hR huS hkS).mp hnck⟩))
      · obtain ⟨hku, hread⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[u']? = _)
        cases hst : run[u'] with
        | drainDevTo c' v' e' val' =>
          rw [hst] at hread
          dsimp only [readStep] at hread
          injection hread with h1 h2 h3
          subst h1
          subst h2
          subst h3
          exact Or.inr (Or.inr (Or.inl ⟨_, List.getElem?_eq_some_iff.mpr ⟨hku, hst⟩, hl,
            (noCrash_iff hR huS hkS).mp hnck⟩))
        | _ =>
          rw [hst] at hread
          simp only [readStep, ↓reduceCtorEq] at hread
      · have hr2 := run_undWrite_of he
        have hlt : u' < run.length := (List.getElem?_eq_some_iff.mp hr2).1
        have hms := allSteps_at hR.guar.memorySafe hlt
        rw [List.getElem?_eq_getElem hlt] at hr2
        rw [Option.some.inj hr2] at hms
        exact (hms : False).elim
    · obtain ⟨rp, hrp, _⟩ := (persists_iff hR p l).mp hp
      exact Or.inr (Or.inl ⟨p, (persists_iff hR p l).mp hp,
        fun hs => by have h1 := (hR.hb (ua := ua)) _ _ (stepHb_read (ua := ua) hR hs); have h2 := hR.hb _ _ hpu; omega, hR.hb _ _ hpk,
        (noCrash_iff hR huS (isSome_of_run hrp)).mp hnc, hR.hb _ _ hpu⟩)
    · have hr2 := run_undWrite_of he
      have hlt : u' < run.length := (List.getElem?_eq_some_iff.mp hr2).1
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [List.getElem?_eq_getElem hlt] at hr2
      rw [Option.some.inj hr2] at hms
      exact (hms : False).elim
  have must' : ∀ u l r, run[u]? = some r → r ≠ Step.crash → r ≠ Step.crashWarm → u < k →
      MustPersistStep (State.empty dom dR) run u l k → (readX dom dR ua run).MustPersist u l k := by
    intro u l r hr hnc hncw huk hm
    have huS := isSome_of_run (dR := dR) (dom := dom) hr
    obtain ⟨p, hp, hup, hpk, hnc'⟩ := hm
    obtain ⟨rp, hrp, _⟩ := id hp
    rcases (persists_iff hR p l).mpr hp with ⟨c, h, hpe, hcov⟩ | hwb
    · rcases hkr with hkr | hkr
      · exact ⟨p, c, h, hpe, hcov, stepHb_read hR hup, hb_to_crash hpk (isSome_of_run hrp) hkr,
          (noCrash_iff hR huS (isSome_of_run hrp)).mpr hnc'⟩
      · exact ⟨p, c, h, hpe, hcov, stepHb_read hR hup, hb_to_crashWarm hpk (isSome_of_run hrp) hkr,
          (noCrash_iff hR huS (isSome_of_run hrp)).mpr hnc'⟩
    · exfalso
      have hsp : ∀ (i : Nat) (c : Ctx) (d : Domain), run[i]? ≠ some (Step.spawn c 0 d) :=
        fun i c d he => (agree_spawnOnce (ua := ua) hR.guar.confinement
          (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)).1 i c d
          (ev_of_run (ua := ua) (dR := dR) (dom := dom) he)
      obtain ⟨k', hk1, hk2, hk3⟩ := stepHb_to_hw hsp hup (run_writeBack_of hwb) rfl (fun e => by cases e)
        (fun e => by cases e) (fun l e => by cases e) (fun c via ev val he => by cases he)
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        rcases hk3 with hk3 | hk3
        · rw [hk3] at hr; cases hr; exact hnc rfl
        · rw [hk3] at hr; cases hr; exact hncw rfl
      · exact hnc' k' hk3 e hk2
  have hd0 : ∀ l, (readX dom dR ua run).seedVal l = (State.empty dom dR).durable l := fun l => by
    cases dR with
    | none => rfl
    | some bn =>
      obtain ⟨b, n⟩ := bn
      show (if b ≤ l ∧ l < b + n then (0 : Nat) else 0) = 0
      split <;> rfl
  cases atomic with
  | true =>
    intro l
    rcases h l with ⟨u, hu, hv, huk, hmay, hneg⟩ | ⟨h0, hneg⟩
    · left
      have huk' := hR.hb _ _ huk
      have hu' := updates_BA hR hu
      obtain ⟨r, hr, _⟩ := id hu'
      have huS := isSome_of_run (dR := dR) (dom := dom) hr
      refine ⟨u, r, hr, hu', value_BA hR hr hv, huk', mayBA u l hu hmay, fun u' hu'' hs hu'k hm => ?_⟩
      obtain ⟨r', hr', _⟩ := id hu''
      rcases hkr with hkr | hkr
      · exact hneg u' (updates_AB hR hu'') (stepHb_read hR hs) (hb_to_crash hu'k (isSome_of_run hr') hkr)
          (must u' l hu'' hu'k hm)
      · exact hneg u' (updates_AB hR hu'') (stepHb_read hR hs) (hb_to_crashWarm hu'k (isSome_of_run hr') hkr)
          (must u' l hu'' hu'k hm)
    · right
      have hd0 : (readX dom dR ua run).seedVal l = (State.empty dom dR).durable l := by
        cases dR with
        | none => rfl
        | some bn =>
          obtain ⟨b, n⟩ := bn
          show (if b ≤ l ∧ l < b + n then (0 : Nat) else 0) = 0
          split <;> rfl
      refine Or.inl ⟨hd0 ▸ h0, fun u hu huk hm => ?_⟩
      obtain ⟨r, hr, _⟩ := id hu
      rcases hkr with hkr | hkr
      · exact hneg u (updates_AB hR hu) (hb_to_crash huk (isSome_of_run hr) hkr) (must u l hu huk hm)
      · exact hneg u (updates_AB hR hu) (hb_to_crashWarm huk (isSome_of_run hr) hkr) (must u l hu huk hm)
  | false =>
    intro l
    rcases h l with ⟨u, huB, hHb, hMayB, hTornB⟩ | ⟨hTornB, hnoB⟩
    · have huA := updates_BA hR huB
      obtain ⟨r, hr, _⟩ := id huA
      refine Or.inl ⟨u, r, hr, huA, hR.hb _ _ hHb, mayBA u l huB hMayB, fun i => ?_⟩
      obtain ⟨a, ha, hbyte⟩ := hTornB i
      obtain ⟨haCand, haMust⟩ := ha
      refine ⟨a, ⟨?_, ?_⟩, hbyte⟩
      · rcases haCand with ha0 | ⟨u', hu'B, hHb', hMay', hVal'⟩
        · exact Or.inl (ha0.trans (hd0 l))
        · have hu'A := updates_BA hR hu'B
          obtain ⟨r', hr', _⟩ := id hu'A
          exact Or.inr (Or.inr ⟨u', r', hr', hu'A, hR.hb _ _ hHb', mayBA u' l hu'B hMay',
            value_BA hR hr' hVal'⟩)
      · intro us rs vs hrs hset hmA hvalA
        by_cases hdrain : ∃ l', rs = Step.drainDev l'
        · obtain ⟨l', rfl⟩ := hdrain
          exact False.elim hset
        · have hnd : ∀ l', rs ≠ Step.drainDev l' := fun l' hl' => hdrain ⟨l', hl'⟩
          have hnc : rs ≠ Step.crash := fun hc => by subst hc; cases hvalA
          have hncw : rs ≠ Step.crashWarm := fun hc => by subst hc; cases hvalA
          have hmB := must' us l rs hrs hnc hncw (by
            obtain ⟨p, _hp, hb', hpk, _hncl⟩ := hmA
            exact Nat.lt_trans (stepHb_lt hb') hpk) hmA
          have hvB : (readX dom dR ua run).UpdateValue us l vs := by
            by_cases hrd : ∃ d, rs = Step.resetDev d
            · obtain ⟨d, rfl⟩ := hrd
              have hres := (sets_iff (ua := ua) hR us l).mpr ⟨Step.resetDev d, hrs, hset⟩
              rcases hres with (hcase | hf) | hund
              · rcases hcase with hz | hfr
                · rcases hz with ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, -, -, -⟩ |
                    ⟨c, hh, he, -⟩
                  · have hev2 : (readX dom dR ua run).event us = some (.resetDev d) :=
                      ev_of_run (dR := dR) (dom := dom) hrs
                    rw [he] at hev2
                    cases hev2
                  · have hev2 : (readX dom dR ua run).event us = some (.resetDev d) :=
                      ev_of_run (dR := dR) (dom := dom) hrs
                    rw [he] at hev2
                    cases hev2
                · rcases hfr with hfresh | hreset
                  · obtain ⟨c', base', size', gen', o', lb', kd', p', du', ly', shp', content', he',
                      -, -, -⟩ := hfresh
                    have hev2 : (readX dom dR ua run).event us = some (.resetDev d) :=
                      ev_of_run (dR := dR) (dom := dom) hrs
                    rw [he'] at hev2
                    cases hev2
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hreset, hvalA⟩)))
              · obtain ⟨v, he⟩ := hf
                have hev2 : (readX dom dR ua run).event us = some (.resetDev d) :=
                  ev_of_run (dR := dR) (dom := dom) hrs
                rw [he] at hev2
                cases hev2
              · obtain ⟨l', v, he, -⟩ := hund
                have hev2 : (readX dom dR ua run).event us = some (.resetDev d) :=
                  ev_of_run (dR := dR) (dom := dom) hrs
                rw [he] at hev2
                cases hev2
            · have hnrd : ∀ d, rs ≠ Step.resetDev d := fun d hd => hrd ⟨d, hd⟩
              have hndTo : ∀ c via ev val, rs ≠ Step.drainDevTo c via ev val := by
                intro c via ev val hce
                subst hce
                cases hset
              exact value_AB hrs hnd hnrd hndTo hvalA
          have hsetB : (readX dom dR ua run).SetsWord us l := (sets_iff hR us l).mpr ⟨rs, hrs, hset⟩
          rcases haMust us vs hsetB hmB hvB with hEq | ⟨u', hu'B, hHb', hMay', hVal', hnhb⟩
          · exact Or.inl hEq
          · have hu'A := updates_BA hR hu'B
            obtain ⟨r', hr', _⟩ := id hu'A
            exact Or.inr ⟨u', r', hr', hu'A, hR.hb _ _ hHb', mayBA u' l hu'B hMay',
              value_BA hR hr' hVal', fun hb => hnhb (stepHb_read hR hb)⟩
    · refine Or.inr (Or.inl ⟨fun i => ?_, fun u huA huk hmA => ?_⟩)
      · obtain ⟨a, haEq, hbyte⟩ := hTornB i
        exact ⟨a, haEq.trans (hd0 l), hbyte⟩
      · obtain ⟨r, hr, _⟩ := id huA
        rcases hkr with hkr | hkr
        · exact hnoB u (updates_AB hR huA) (hb_to_crash huk (isSome_of_run hr) hkr) (must u l huA huk hmA)
        · exact hnoB u (updates_AB hR huA) (hb_to_crashWarm huk (isSome_of_run hr) hkr) (must u l huA huk hmA)

/-- The reading of a run of A keeps every recovery invariant A's crash images keep. -/
theorem agree_crashConsistent {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    CrashConsistent (readX dom dR ua run) decl.recover hw.persistAtomic8 := by
  intro k hk img himg
  rcases hk with hk | hk
  · exact hR.guar.crashImages k (Or.inl ((crash_reading (dR := dR) (dom := dom)).mpr hk)) img
      (image_BA hR hw.persistAtomic8 (Or.inl hk) himg)
  · exact hR.guar.crashImages k (Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mpr hk)) img
      (image_BA hR hw.persistAtomic8 (Or.inr hk) himg)

end Gabbro.Core.AB
