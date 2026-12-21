module

public import Core.Trusted.Proofs.AB.Agree.Erasure
public import Core.Trusted.Proofs.AB.Run.Read.BypassRead
public import Core.Trusted.Proofs.AB.Agree.Crash

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem ctx_of_ofHw {r : Step} (h : r.ofHw = true) : r.ctx = 0 := by
  cases r <;> first | rfl | cases h

/-- In A a step of the hardware other than a crash happens after a step only across a crash between them:
    it is in no program order, and only a crash, or a spawn of context `0` (which confinement forbids),
    synchronises with it. -/
theorem stepHb_to_hw {run : Run} (hsp : ∀ (i : Nat) (c : Ctx) (d : Domain), run[i]? ≠ some (Step.spawn c 0 d))
    {u p : Nat}
    (h : StepHb run u p) : ∀ {r : Step}, run[p]? = some r → r.ofHw = true → r ≠ .crash → r ≠ .crashWarm →
      (∀ l, r ≠ .drainDev l) → (∀ c via ev val, r ≠ .drainDevTo c via ev val) →
      ∃ k, u ≤ k ∧ k < p ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) := by
  induction h with
  | po _ _ hb _ _ hbf =>
    intro r hr hhw _ _ _ _
    rw [hb] at hr
    cases hr
    rw [hbf] at hhw
    cases hhw
  | @sync i j hs =>
    intro r hr hhw hnc hncw hnd hndTo
    obtain ⟨hij, hd⟩ := hs
    rcases hd with ⟨c, c', l, rk, hI, hJ, _⟩ | ⟨c, c', d, s, hI, hJ, hs⟩ | ⟨c, c', _shp, hI, hJ, _⟩ | ⟨_, hJ⟩ |
      ⟨hI, _⟩ | ⟨c, q, m, hI, hJ, _⟩ | ⟨c, cap, d, shp, b, sz, a, asz, hI, hJ, _⟩ | ⟨c, c', l, hI, hJ⟩ |
      ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hI, hJ, _⟩ | ⟨c, c', s, _shp, hJ, _, _, _⟩ | ⟨c, c', c'', _shp, hI, hJ, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hJ, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨c, v, e, l, hI, hJ, hloc, hlatest, hnodrain, hnoc⟩ | ⟨c, v, e, val, hI, hJ, _⟩
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr
      cases hr
      have h0 := ctx_of_ofHw hhw
      rw [hs] at h0
      subst h0
      exact absurd hI (hsp i c d)
    · rw [hJ] at hr; cases hr; cases hhw
    · rcases hJ with hJ | hJ
      · rw [hJ] at hr; cases hr; exact absurd rfl hnc
      · rw [hJ] at hr; cases hr; exact absurd rfl hncw
    · exact ⟨i, Nat.le_refl _, hij, hI⟩
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hr] at hJ
      cases r <;> first | (cases hJ; done) | (cases hhw; done)
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; exact absurd rfl (hnd _)
    · rw [hJ] at hr; cases hr; exact absurd rfl (hndTo c v e val)
  | trans h1 _ _ ih2 =>
    intro r hr hhw hnc hncw hnd hndTo
    obtain ⟨k, hk1, hk2, hk3⟩ := ih2 hr hhw hnc hncw hnd hndTo
    exact ⟨k, Nat.le_trans (Nat.le_of_lt (stepHb_lt h1)) hk1, hk2, hk3⟩

/-- The value of a step of A that is not a drain is the value of its reading in B. -/
theorem value_AB {dom : Ctx → Domain} {run : Run} {u v : Nat} {r : Step} (hr : run[u]? = some r)
    (hnd : ∀ l', r ≠ Step.drainDev l') (hnrd : ∀ d, r ≠ Step.resetDev d)
    (hndTo : ∀ c via ev val, r ≠ Step.drainDevTo c via ev val)
    (h : Step.updateValue ((State.empty dom dR).after (run.take u)) r v) :
    (readX dom dR run).UpdateValue u v := by
  have hev := ev_of_run (dR := dR) (dom := dom) hr
  unfold Execution.UpdateValue
  cases r with
  | access c via ev a d =>
    exact Or.inl ⟨_, _, _, _, hev, h⟩
  | alloc c base size label kind purpose dur layout exec shp =>
    exact Or.inr (Or.inl ⟨Or.inl ⟨c, base, size, _, _, label, _, purpose, dur, layout, shp, hev⟩, h⟩)
  | erase c via =>
    exact Or.inr (Or.inl ⟨Or.inr ⟨c, toHandle via, hev⟩, h⟩)
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    obtain ⟨l, hl1, hl2, hl3⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨c, base, size, _, _, label, _, purpose, dur, layout, shp, content, l,
      hev, hl1, hl2, hl3⟩))
  | fault l' v' =>
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l', hev⟩))))
  | drainDevTo c via ev val =>
    exact (hndTo c via ev val rfl).elim
  | undWrite l' v' =>
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l', v', hev, rfl⟩))))))
  | drainDev l' =>
    exact (hnd l' rfl).elim
  | resetDev d =>
    exact (hnrd d rfl).elim
  | _ => cases h

/-- Every image B allows at a crash of the reading is one A's crash images allow, at either
    word atomicity: with `atomic = false` a torn value's bytes come from B's candidate values,
    which are candidate values on A (the seed is the initial durable contents), except across a
    certainly durable word-setting update, transferred by `must` and `sets_iff` exactly as A
    blocks it. Sources before the crash only: Hb on B becomes the index bound on A. -/
theorem image_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (atomic : Bool) {k : Nat} (hk : (readX dom dR run).event k = some .crash ∨
      (readX dom dR run).event k = some .crashWarm) {img : Nat → Nat}
    (h : (readX dom dR run).DurableImage k img atomic) :
    DurableImageStep (State.empty dom dR) run k img atomic := by
  have hkS : ((readRun (State.empty dom dR) [] run)[k]?).isSome = true := by
    rcases hk with hk | hk <;> exact isSome_of_event hk
  have hkr : (readRun (State.empty dom dR) [] run)[k]? = some .crash ∨
      (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
    rcases hk with hk | hk
    · exact Or.inl hk
    · exact Or.inr hk
  have must : ∀ u l, UpdatesStep (State.empty dom dR) run u l → u < k → MustPersistStep (State.empty dom dR) run u l k →
      (readX dom dR run).MustPersist u l k := by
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
        fun i c d he => (agree_spawnOnce hR.guar.confinement (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)).1 i c d (ev_of_run (dR := dR) (dom := dom) he)
      obtain ⟨k', hk1, hk2, hk3⟩ := stepHb_to_hw hsp hup (run_writeBack_of hwb) rfl (fun e => by cases e)
        (fun e => by cases e) (fun l e => by cases e) (fun c via ev val he => by cases he)
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        obtain ⟨r', hr', hw'⟩ := hu
        rcases hk3 with hk3 | hk3 <;> rw [hk3] at hr' <;> cases hr' <;> rcases hw' with h' | h' <;> cases h'
      · exact hnc k' hk3 e hk2
  have mayBA : ∀ u' l, (readX dom dR run).Updates u' l → (readX dom dR run).MayPersist u' l k →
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
        fun hs => by have h1 := hR.hb _ _ (stepHb_read hR hs); have h2 := hR.hb _ _ hpu; omega, hR.hb _ _ hpk,
        (noCrash_iff hR huS (isSome_of_run hrp)).mp hnc, hR.hb _ _ hpu⟩)
    · have hr2 := run_undWrite_of he
      have hlt : u' < run.length := (List.getElem?_eq_some_iff.mp hr2).1
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [List.getElem?_eq_getElem hlt] at hr2
      rw [Option.some.inj hr2] at hms
      exact (hms : False).elim
  have must' : ∀ u l r, run[u]? = some r → r ≠ Step.crash → r ≠ Step.crashWarm → u < k →
      MustPersistStep (State.empty dom dR) run u l k → (readX dom dR run).MustPersist u l k := by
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
        fun i c d he => (agree_spawnOnce hR.guar.confinement
          (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)).1 i c d
          (ev_of_run (dR := dR) (dom := dom) he)
      obtain ⟨k', hk1, hk2, hk3⟩ := stepHb_to_hw hsp hup (run_writeBack_of hwb) rfl (fun e => by cases e)
        (fun e => by cases e) (fun l e => by cases e) (fun c via ev val he => by cases he)
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e
        rcases hk3 with hk3 | hk3
        · rw [hk3] at hr; cases hr; exact hnc rfl
        · rw [hk3] at hr; cases hr; exact hncw rfl
      · exact hnc' k' hk3 e hk2
  have hd0 : ∀ l, (readX dom dR run).seedVal l = (State.empty dom dR).durable l := fun l => by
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
      have hd0 : (readX dom dR run).seedVal l = (State.empty dom dR).durable l := by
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
          have hvB : (readX dom dR run).UpdateValue us vs := by
            by_cases hrd : ∃ d, rs = Step.resetDev d
            · obtain ⟨d, rfl⟩ := hrd
              have hres := (sets_iff hR us l).mpr ⟨Step.resetDev d, hrs, hset⟩
              rcases hres with (hcase | hf) | hund
              · rcases hcase with hz | hfr
                · rcases hz with ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, -, -, -⟩ |
                    ⟨c, hh, he, -⟩
                  · have hev2 : (readX dom dR run).event us = some (.resetDev d) :=
                      ev_of_run (dR := dR) (dom := dom) hrs
                    rw [he] at hev2
                    cases hev2
                  · have hev2 : (readX dom dR run).event us = some (.resetDev d) :=
                      ev_of_run (dR := dR) (dom := dom) hrs
                    rw [he] at hev2
                    cases hev2
                · rcases hfr with hfresh | hreset
                  · obtain ⟨c', base', size', gen', o', lb', kd', p', du', ly', shp', content', he',
                      -, -, -⟩ := hfresh
                    have hev2 : (readX dom dR run).event us = some (.resetDev d) :=
                      ev_of_run (dR := dR) (dom := dom) hrs
                    rw [he'] at hev2
                    cases hev2
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hreset, hvalA⟩)))
              · obtain ⟨v, he⟩ := hf
                have hev2 : (readX dom dR run).event us = some (.resetDev d) :=
                  ev_of_run (dR := dR) (dom := dom) hrs
                rw [he] at hev2
                cases hev2
              · obtain ⟨l', v, he, -⟩ := hund
                have hev2 : (readX dom dR run).event us = some (.resetDev d) :=
                  ev_of_run (dR := dR) (dom := dom) hrs
                rw [he] at hev2
                cases hev2
            · have hnrd : ∀ d, rs ≠ Step.resetDev d := fun d hd => hrd ⟨d, hd⟩
              have hndTo : ∀ c via ev val, rs ≠ Step.drainDevTo c via ev val := by
                intro c via ev val hce
                subst hce
                cases hset
              exact value_AB hrs hnd hnrd hndTo hvalA
          have hsetB : (readX dom dR run).SetsWord us l := (sets_iff hR us l).mpr ⟨rs, hrs, hset⟩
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
    CrashConsistent (readX dom dR run) decl.recover hw.persistAtomic8 := by
  intro k hk img himg
  rcases hk with hk | hk
  · exact hR.guar.crashImages k (Or.inl ((crash_reading (dR := dR) (dom := dom)).mpr hk)) img
      (image_BA hR hw.persistAtomic8 (Or.inl hk) himg)
  · exact hR.guar.crashImages k (Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mpr hk)) img
      (image_BA hR hw.persistAtomic8 (Or.inr hk) himg)

theorem run_access_cap_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (he : (readX dom dR run).event k = some (.access h e a d)) :
    ∃ c v E a' d', run[k]? = some (.access c v E a' d') ∧ toHandle v = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | access c v E a' d' =>
    injection hs with hh _ _ _
    exact ⟨c, v, E, a', d', rfl, hh.symm⟩
  | _ => cases hs

theorem readsMem_read {s : State} {evs : List Ev} {r : Step} {l : Loc} :
    (readStep s evs r).ReadsMem l ↔ r.ReadsMem l := by
  cases r with
  | crypto c key nonce p al d => cases nonce <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem writesMem_read {s : State} {evs : List Ev} {r : Step} {l : Loc} :
    (readStep s evs r).WritesMem l ↔ r.WritesMem l := by
  cases r <;> exact Iff.rfl

/-- The reading of a run of A orders every access with every erasure of its cell, and every word a comparison, a
    nonce or a wrap touches with every access or such step that writes it. -/
theorem agree_erasesOrdered {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ErasesOrdered (readX dom dR run) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h e a d c h' hi hj hb hg
    obtain ⟨c1, v, E, a', d', hri, hv⟩ := run_access_cap_of hi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    refine Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c1, v, E, a', d', c, via, hri, hrj, ?_, ?_, fun hs => hno (Or.inl (stepHb_read hR hs)),
        fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))
    · rw [← hvia, ← hv] at hb
      exact hb
    · rw [← hvia, ← hv] at hg
      exact hg
  · intro i j e l h2 e2 a2 d2 hi htouch hj hloc hcond
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    subst hsi
    obtain ⟨c2, v2, E2, a2', d2', hrj, hl2, _, hk2, _⟩ := run_access_of hj
    have htouch' : run[i].ReadsMem l ∨ run[i].WritesMem l := by
      rcases htouch with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    have hcond' : E2.kind.writes = true ∨ run[i].WritesMem l := by
      rcases hcond with hw | hw
      · left
        rw [← hk2]
        exact hw
      · exact Or.inr (writesMem_read.mp hw)
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨run[i], l, c2, v2, E2, a2', d2', List.getElem?_eq_getElem hki, htouch', hrj, hl2 ▸ hloc, hcond',
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))
  · intro i j e e' l hi hj hw ht hne
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    subst hsi hsj
    have ht' : run[j].ReadsMem l ∨ run[j].WritesMem l := by
      rcases ht with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨run[i], run[j], l, List.getElem?_eq_getElem hki, List.getElem?_eq_getElem hkj,
        writesMem_read.mp hw, ht', hne, fun hs => hno (Or.inl (stepHb_read hR hs)),
        fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))
  · intro i j e l c h hi htouch hj hl
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    subst hsi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    have htouch' : run[i].ReadsMem l ∨ run[i].WritesMem l := by
      rcases htouch with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR run).Covers (toHandle via) l := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase]; exact h1
      · rw [show (toHandle via).base = h.base from hbase]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl l).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨run[i], l, c, via, List.getElem?_eq_getElem hki, htouch', hrj, hr1,
        by rw [hcell]; exact hr2,
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))))))
  · intro i j h e c h' hi hj hb hg
    obtain ⟨c1, v1, E1, hri, hh1, hl1, hc1, hk1, ho1⟩ := run_devWrite_of hi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, v1, E1, c, via, hri, hrj,
        (congrArg Handle.base hvia).trans (hb.trans (congrArg Handle.base hh1).symm),
        (congrArg Handle.gen hvia).trans (hg.trans (congrArg Handle.gen hh1).symm),
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))))))))
  · intro i j l w h' e' c h hi hj hnew hl
    obtain ⟨hev', hw'w, hloc', hwlt, hlatest, hnodrain, hnocrash, hnoR, hnodTo2⟩ := hnew
    have hri : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    obtain ⟨c2, v2, E2, hrw, hh2, hl2, hc2, hk2, ho2⟩ := run_devWrite_of hev'
    have hlatest' : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l := by
      intro k hk1 hk2 c v e hk3
      have hklen : k < run.length := (List.getElem?_eq_some_iff.mp hk3).1
      have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms
      exact hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms.1]; rfl)
    have hpend : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hrw (hl2.symm.trans hloc') hwlt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR k hk1 hk2 d (ev_of_run hk3)) hlatest'
        (fun k hk1 hk2 c' v' e' val' => (hnodTo2 k hk1 hk2 (toHandle v') e' val').elim
          (fun hne => Or.inl fun hstep => hne (ev_of_run hstep)) Or.inr)
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR run).Covers (toHandle via) l := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase]; exact h1
      · rw [show (toHandle via).base = h.base from hbase]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl l).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨l, c2, v2, E2, c, via, hri, hrj, hpend,
        hl2.symm.trans hloc', by rw [hbase]; exact h1,
        by rw [hcell]; exact hr2,
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))))))))))
  · intro i j h' e' v w c h hi hj hp hl
    obtain ⟨hev', hw'w, -, hwlt, hint⟩ := hp
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    obtain ⟨hk, hs⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    obtain ⟨c2, v2, E2, val, hri', hh2, hh1⟩ : ∃ c2 v2 E2 val,
        run[i] = .drainDevTo c2 v2 E2 val ∧ E2 = e' ∧ toHandle v2 = h' := by
      cases hst : run[i] with
      | drainDevTo c2 v2 E2 val =>
        rw [hst] at hs
        dsimp only [readStep] at hs
        injection hs with h1 h2 h3
        exact ⟨c2, v2, E2, val, rfl, h2.symm, h1.symm⟩
      | _ =>
        rw [hst] at hs
        simp only [readStep, ↓reduceCtorEq] at hs
    have hri : run[i]? = some (.drainDevTo c2 v2 E2 val) := by
      rw [List.getElem?_eq_getElem hk, hri']
    have hms := allSteps_at hR.guar.memorySafe hk
    rw [hri'] at hms
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR run).Covers (toHandle via) E2.loc := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase, hh2]; exact h1
      · rw [show (toHandle via).base = h.base from hbase, hh2]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl E2.loc).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c2, v2, E2, val, c, via, hri, hrj, hms.1,
      by rw [hbase, hh2]; exact h1,
      by rw [hcell]; exact hr2,
      fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))))))))))))

end Gabbro.Core.AB
