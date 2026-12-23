module

public import Core.Trusted.Proofs.AB.Inv.Recv

/-
  The domain A gives a running context is the domain B finds for it at its events (`DomainAt`): the domain of
  its last switch since the last crash, or else the domain it started in, that of its one spawn or its starting
  domain. A crash puts every context back into the domain it started in; a context of the program is spawned at
  most once and switches only after its spawn.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Whether a step sets the domain of context `c`: its spawn, a switch of it, or a crash. -/
def isDomStep (c : Ctx) : Step → Bool
  | .spawn _ c' _ => Nat.beq c' c
  | .switchDomain c' _ shp => Nat.beq c' c
  | .crash => true
  | _ => false

theorem apply_dom_other (s : State) (r : Step) (c : Ctx) (h : isDomStep c r = false)
    (hrw : r ≠ .crashWarm) (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).dom c = s.dom c := by
  cases r with
  | spawn c0 c' d =>
    have hne : c ≠ c' := fun he => by subst he; rw [show isDomStep c (.spawn c0 c d) = true from Nat.beq_refl c] at h; cases h
    show (if c = c' then d else s.dom c) = s.dom c
    rw [if_neg hne]
  | switchDomain c' d shp =>
    have hne : c ≠ c' := fun he => by subst he; rw [show isDomStep c (.switchDomain c d shp) = true from Nat.beq_refl c] at h; cases h
    show (if c = c' then d else s.dom c) = s.dom c
    rw [if_neg hne]
  | crash => cases h
  | crashWarm => exact absurd rfl hrw
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

/-- Only a spawn of `c` sets the domain `c` starts in. -/
theorem apply_startDom_other (s : State) (r : Step) (c : Ctx) (h : ∀ c0 d, r ≠ .spawn c0 c d)
    (hr : ∀ snap : Snap, r ≠ .restore snap) :
    (Step.apply s r).startDom c = s.startDom c := by
  cases r with
  | spawn c0 c' d =>
    have hne : c ≠ c' := fun he => by subst he; exact h c0 d rfl
    show (if c = c' then d else s.startDom c) = s.startDom c
    rw [if_neg hne]
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

theorem isDomStep_true {c : Ctx} {r : Step} (h : isDomStep c r = true) :
    (∃ c0 d, r = .spawn c0 c d) ∨ (∃ d shp, r = .switchDomain c d shp) ∨ r = .crash := by
  cases r with
  | spawn c0 c' d =>
    have he : c' = c := Nat.eq_of_beq_eq_true h
    subst he
    exact Or.inl ⟨c0, d, rfl⟩
  | switchDomain c' d shp =>
    have he : c' = c := Nat.eq_of_beq_eq_true h
    subst he
    exact Or.inr (Or.inl ⟨d, shp, rfl⟩)
  | crash => exact Or.inr (Or.inr rfl)
  | _ => cases h

theorem isDomStep_spawn (c0 c : Ctx) (d : Nat) : isDomStep c (.spawn c0 c d) = true := Nat.beq_refl c

theorem isDomStep_switch (c : Ctx) (d shp : Nat) : isDomStep c (.switchDomain c d shp) = true := Nat.beq_refl c

/-- The domain of `c` is its starting domain and no step set it, or the last step that set it names it: a spawn
    or switch with that domain, or a crash, after which it is the domain `c` started in. -/
def DomCase (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (τ : Nat) (c : Ctx) : Prop :=
  ((∀ s (hs : s < run.length), s < τ → isDomStep c run[s] = false ∧ run[s]? ≠ some .crashWarm) ∧
      ((State.empty dom dR).after (run.take τ)).dom c = dom c) ∨
  ∃ s, s < τ ∧ ((∃ c0, run[s]? = some (.spawn c0 c (((State.empty dom dR).after (run.take τ)).dom c))) ∨
      (∃ shp, run[s]? = some (.switchDomain c (((State.empty dom dR).after (run.take τ)).dom c) shp)) ∨
      ((run[s]? = some .crash ∨ run[s]? = some .crashWarm) ∧
        ((State.empty dom dR).after (run.take τ)).dom c = ((State.empty dom dR).after (run.take τ)).startDom c)) ∧
    ∀ s' (hs' : s' < run.length), s < s' → s' < τ → isDomStep c run[s'] = false ∧ run[s']? ≠ some .crashWarm

theorem domCase (dom : Ctx → Domain) (run : Run) (c : Ctx)
    (hres : ∀ snap : Snap, .restore snap ∉ run) : ∀ τ, τ ≤ run.length → DomCase dom dR run τ c := by
  intro τ
  induction τ with
  | zero => intro _; exact Or.inl ⟨fun s _ h => absurd h (Nat.not_lt_zero s), rfl⟩
  | succ τ ih =>
    intro hτ
    have hl : τ < run.length := by omega
    unfold DomCase
    rw [after_succ _ run hl]
    cases hd : isDomStep c run[τ] with
    | true =>
      right
      refine ⟨τ, by omega, ?_, fun s' _ h1 h2 => absurd h2 (by omega)⟩
      rcases isDomStep_true hd with ⟨c0, d, hr⟩ | ⟨d, shp, hr⟩ | hr
      · left
        refine ⟨c0, ?_⟩
        rw [List.getElem?_eq_getElem hl, hr]
        show some (Step.spawn c0 c d) = some (Step.spawn c0 c (if c = c then d else _))
        rw [if_pos rfl]
      · right
        left
        refine ⟨shp, ?_⟩
        rw [List.getElem?_eq_getElem hl, hr]
        show some (Step.switchDomain c d shp) = some (Step.switchDomain c (if c = c then d else _) shp)
        rw [if_pos rfl]
      · right
        right
        refine ⟨Or.inl (by rw [List.getElem?_eq_getElem hl, hr]), ?_⟩
        rw [hr]
        rfl
    | false =>
      by_cases hwarm : run[τ] = .crashWarm
      · refine Or.inr ⟨τ, by omega, Or.inr (Or.inr ⟨Or.inr (by rw [List.getElem?_eq_getElem hl, hwarm]), ?_⟩),
          fun s' _ h1 h2 => absurd h2 (by omega)⟩
        rw [hwarm]
        rfl
      · have hns : ∀ c0 d, run[τ] ≠ .spawn c0 c d := fun c0 d h => by rw [h, isDomStep_spawn] at hd; cases hd
        rw [apply_dom_other _ _ c hd hwarm (fun snap heq => hres snap (heq ▸ List.getElem_mem hl)), apply_startDom_other _ _ c hns (fun snap heq => hres snap (heq ▸ List.getElem_mem hl))]
        rcases ih (by omega) with ⟨hnone, hdom⟩ | ⟨s, hs, hset, hlast⟩
        · refine Or.inl ⟨fun s hs' h => ?_, hdom⟩
          by_cases hsτ : s = τ
          · subst hsτ
            exact ⟨hd, fun hc => hwarm (Option.some.inj (by rwa [List.getElem?_eq_getElem hl] at hc))⟩
          · exact hnone s hs' (by omega)
        · refine Or.inr ⟨s, by omega, hset, fun s' hs' h1 h2 => ?_⟩
          by_cases hsτ : s' = τ
          · subst hsτ
            exact ⟨hd, fun hc => hwarm (Option.some.inj (by rwa [List.getElem?_eq_getElem hl] at hc))⟩
          · exact hlast s' hs' h1 (by omega)

/-- The domain `c` starts in is its starting domain and it was never spawned, or the domain of its last spawn. -/
def StartCase (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (τ : Nat) (c : Ctx) : Prop :=
  ((∀ s c0 d, s < τ → run[s]? ≠ some (.spawn c0 c d)) ∧
      ((State.empty dom dR).after (run.take τ)).startDom c = dom c) ∨
  ∃ s c0, s < τ ∧ run[s]? = some (.spawn c0 c (((State.empty dom dR).after (run.take τ)).startDom c)) ∧
    ∀ s' c1 d, s < s' → s' < τ → run[s']? ≠ some (.spawn c1 c d)

theorem startCase (dom : Ctx → Domain) (run : Run) (c : Ctx)
    (hres : ∀ snap : Snap, .restore snap ∉ run) : ∀ τ, τ ≤ run.length → StartCase dom dR run τ c := by
  intro τ
  induction τ with
  | zero => intro _; exact Or.inl ⟨fun s _ _ h => absurd h (Nat.not_lt_zero s), rfl⟩
  | succ τ ih =>
    intro hτ
    have hl : τ < run.length := by omega
    unfold StartCase
    rw [after_succ _ run hl]
    by_cases hsp : ∃ c0 d, run[τ] = .spawn c0 c d
    · obtain ⟨c0, d, hr⟩ := hsp
      right
      refine ⟨τ, c0, by omega, ?_, fun s' c1 d' h1 h2 => absurd h2 (by omega)⟩
      rw [List.getElem?_eq_getElem hl, hr]
      show some (Step.spawn c0 c d) = some (Step.spawn c0 c (if c = c then d else _))
      rw [if_pos rfl]
    · have hns : ∀ c0 d, run[τ] ≠ .spawn c0 c d := fun c0 d h => hsp ⟨c0, d, h⟩
      have hns' : ∀ c0 d, run[τ]? ≠ some (.spawn c0 c d) := fun c0 d h => by
        rw [List.getElem?_eq_getElem hl] at h
        exact hns c0 d (Option.some.inj h)
      rw [apply_startDom_other _ _ c hns (fun snap heq => hres snap (heq ▸ List.getElem_mem hl))]
      rcases ih (by omega) with ⟨hnone, hdom⟩ | ⟨s, c0, hs, hset, hlast⟩
      · refine Or.inl ⟨fun s c0 d h => ?_, hdom⟩
        by_cases hsτ : s = τ
        · subst hsτ
          exact hns' c0 d
        · exact hnone s c0 d (by omega)
      · refine Or.inr ⟨s, c0, by omega, hset, fun s' c1 d' h1 h2 => ?_⟩
        by_cases hsτ : s' = τ
        · subst hsτ
          exact hns' c1 d'
        · exact hlast s' c1 d' h1 (by omega)

theorem apply_spawn_started (s : State) (c0 c : Ctx) (d : Nat) : (Step.apply s (.spawn c0 c d)).started c = true := by
  show (if c = c then true else s.started c) = true
  rw [if_pos rfl]

/-- A switch event of the reading is a switch step of the run. -/
theorem run_switch {dom : Ctx → Domain} {run : Run} {s : Nat} {c : Ctx} {d : Nat} (hs : s < run.length)
    (hev : (readRun (State.empty dom dR) [] run)[s]? = some (.switchDomain c d shp)) : run[s] = .switchDomain c d shp := by
  have hre := reading_lock_event hs hev
  cases hrun : run[s] with
  | switchDomain a b => rw [hrun] at hre; cases hre; rfl
  | _ => rw [hrun] at hre; cases hre

/-- The domain A gives a running context of the program at an event of it is the domain B finds there. -/
theorem domainAt_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) (hconf : Confinement (State.empty dom dR) run)
    (hout : OutsideCleared decl hw (State.empty dom dR) run)
    (hf : Faithful (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {c : Ctx} {τ : Nat} {e : Ev}
    (he : (readRun (State.empty dom dR) [] run)[τ]? = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false)
    (hst : ((State.empty dom dR).after (run.take τ)).started c = true) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).DomainAt c τ
      (((State.empty dom dR).after (run.take τ)).dom c) := by
  have hsw := reading_sw_forward (ua := ua) (dR := dR) dom horig rfl hconf hout hf
  have hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j :=
    fun _ _ hb => hb_forward_of (ofList_po_forward _ dom) hsw hb
  have hτl : τ < run.length := (reading_at he).1
  have heR : ((readRun (State.empty dom dR) [] run)[τ]?).isSome = true := by rw [he]; rfl
  -- the last spawn of `c` before `τ` gives the domain it starts in
  have hspawn : ∀ s c0 d, s < τ → run[s]? = some (.spawn c0 c d) →
      (∀ s' c1 d', s < s' → s' < τ → run[s']? ≠ some (.spawn c1 c d')) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).StartDomainAt c τ d := by
    intro s c0 d hs hsp hlastsp
    have hes := reading_at_step (s₀ := State.empty dom dR) hsp
    have hhb : Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) s τ := by
      by_cases hcr : ∃ k, s < k ∧ k < τ ∧ run[k]? = some .crash
      · obtain ⟨k, hsk, hkτ, hk⟩ := hcr
        have hkB : (readRun (State.empty dom dR) [] run)[k]? = some .crash := reading_at_step hk
        have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
          fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
        exact Hb.trans (hb_to_crash hsk (hsome s (by omega)) hkB) (hb_from_crash hkτ hkB (hsome τ hτl))
      · exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨c0, c, _, e, hs, hes, he, hctx, hhw⟩)))
    refine Or.inl ⟨s, c0, hes, hhb, fun t c1 d' hev hb1 hb2 => ?_⟩
    have hlt := hfwd _ _ hb1
    have htτ := hfwd _ _ hb2
    have htl : t < run.length := by omega
    have hre := reading_lock_event htl hev
    have hr : run[t] = .spawn c1 c d' := readStep_spawn hre.symm
    exact hlastsp t c1 d' hlt htτ (by rw [List.getElem?_eq_getElem htl, hr])
  -- the domain `c` starts in, at `τ`
  have hstart : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).StartDomainAt c τ
      (((State.empty dom dR).after (run.take τ)).startDom c) := by
    rcases startCase dom run c hres τ (Nat.le_of_lt hτl) with ⟨hnone, hsd⟩ | ⟨s, c0, hs, hset, hlastsp⟩
    · refine Or.inr ⟨fun s c0 d' hev hb => ?_, hsd.symm⟩
      have hlt := hfwd _ _ hb
      have hsl : s < run.length := by omega
      have hre := reading_lock_event hsl hev
      have hr : run[s] = .spawn c0 c d' := readStep_spawn hre.symm
      exact hnone s c0 d' hlt (by rw [List.getElem?_eq_getElem hsl, hr])
    · exact hspawn s c0 _ hs hset hlastsp
  -- a switch of `c` before a spawn of it lies before a crash that comes before the spawn
  have hnoearly : ∀ s c0 d s' d', s' < s → run[s]? = some (.spawn c0 c d) → ∀ (hs'l : s' < run.length) shp,
      run[s'] = .switchDomain c d' shp → ∃ k, s' < k ∧ k < s ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) := by
    intro s c0 d s' d' hlt' hsp hs'l shp hr
    have hsl : s < run.length := (List.getElem?_eq_some_iff.mp hsp).1
    have ho := allSteps_at horig hs'l
    rw [hr] at ho
    have hst' : ((State.empty dom dR).after (run.take s')).started c = true := by
      rcases ho with ⟨c', hs1, _, _, hc', _⟩ | ho | ⟨hTk, _⟩
      · have : c = c' := hc'
        rw [this]
        exact hs1
      · exact (ho : False).elim
      · cases hTk
    have hcs := allSteps_at hconf hsl
    rw [List.getElem?_eq_getElem hsl] at hsp
    rw [Option.some.inj hsp] at hcs
    have hcs' : ((State.empty dom dR).after (run.take s)).started c = false := hcs
    rcases started_until hres hst' s (Nat.le_of_lt hlt') (Nat.le_of_lt hsl) with hs1 | ⟨k, hk1, hk2, hk3⟩
    · rw [hcs'] at hs1
      cases hs1
    · refine ⟨k, ?_, hk2, hk3⟩
      rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
      · subst heq
        rcases hk3 with hk3 | hk3 <;> rw [List.getElem?_eq_getElem hs'l, hr] at hk3 <;> cases hk3
      · exact hlt
  rcases domCase dom run c hres τ (Nat.le_of_lt hτl) with ⟨hnone, hdom⟩ | ⟨s, hs, hset, hlast⟩
  · refine Or.inr ⟨fun s d' _ hpo hev => ?_, ?_⟩
    · have hsl : s < run.length := by have := hpo.1; omega
      have := (hnone s hsl hpo.1).1
      rw [run_switch hsl hev, isDomStep_switch] at this
      cases this
    · rw [hdom]
      refine Or.inr ⟨fun s c0 d' hev hb => ?_, rfl⟩
      have hlt := hfwd _ _ hb
      have hsl : s < run.length := by omega
      have hre := reading_lock_event hsl hev
      have hr : run[s] = .spawn c0 c d' := readStep_spawn hre.symm
      have := (hnone s hsl hlt).1
      rw [hr, isDomStep_spawn] at this
      cases this
  · have hsl : s < run.length := by omega
    rcases hset with ⟨c0, hsp⟩ | ⟨shp, hswd⟩ | ⟨hcr, hdc⟩
    · -- the last setting step is a spawn of `c`; every switch of `c` before it lies before a crash
      have hlastsp : ∀ s' c1 d', s < s' → s' < τ → run[s']? ≠ some (.spawn c1 c d') := by
        intro s' c1 d' h1 h2 hsp'
        have hs'l : s' < run.length := by omega
        have := (hlast s' hs'l h1 h2).1
        rw [List.getElem?_eq_getElem hs'l] at hsp'
        rw [Option.some.inj hsp', isDomStep_spawn] at this
        cases this
      refine Or.inr ⟨fun s' d' shp hpo hev => ?_, hspawn s c0 _ hs hsp hlastsp⟩
      have hs'l : s' < run.length := by have := hpo.1; omega
      have hr := run_switch hs'l hev
      rcases Nat.lt_or_ge s s' with hss | hss
      · exfalso
        have := (hlast s' hs'l hss hpo.1).1
        rw [hr, isDomStep_switch] at this
        cases this
      · rcases Nat.eq_or_lt_of_le hss with heq | hlt'
        · exfalso
          subst heq
          rw [List.getElem?_eq_getElem hs'l, hr] at hsp
          cases hsp
        · obtain ⟨k, hk1, hk2, hk3⟩ := hnoearly s c0 _ s' d' hlt' hsp hs'l shp hr
          have hev' : (readRun (State.empty dom dR) [] run)[s']? = some (.switchDomain c d' shp) := hev
          have hs'R : ((readRun (State.empty dom dR) [] run)[s']?).isSome = true := by rw [hev']; rfl
          rcases hk3 with hk3 | hk3
          · have hkR : (readRun (State.empty dom dR) [] run)[k]? = some .crash := reading_at_step (s₀ := State.empty dom dR) hk3
            exact ⟨k, Or.inl hkR, hb_to_crash hk1 hs'R hkR, hb_from_crash (by omega) hkR heR⟩
          · have hkR : (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := reading_at_step (s₀ := State.empty dom dR) hk3
            exact ⟨k, Or.inr hkR, hb_to_crashWarm hk1 hs'R hkR, hb_from_crashWarm (by omega) hkR heR⟩
    · -- the last setting step is a switch of `c`, and no crash came after it
      have hes := reading_at_step (s₀ := State.empty dom dR) hswd
      refine Or.inl ⟨s, shp, ⟨hs, _, _, hes, he, hctx.symm, rfl, hhw⟩, hes, ?_, fun t d' _ hpo1 hpo2 hev => ?_⟩
      · rintro ⟨k, hk, h1, h2⟩
        have hsk := hfwd _ _ h1
        have hkτ := hfwd _ _ h2
        have hkl : k < run.length := by omega
        have hlastk := hlast k hkl hsk hkτ
        rcases hk with hk | hk
        · obtain ⟨_, hke⟩ := reading_at hk
          rw [readStep_crash_inv hke.symm] at hlastk
          cases hlastk.1
        · obtain ⟨_, hke⟩ := reading_at hk
          exact hlastk.2 (by rw [List.getElem?_eq_getElem hkl, readStep_crashWarm_inv hke.symm])
      · have htl : t < run.length := by have := hpo2.1; omega
        have := (hlast t htl hpo1.1 hpo2.1).1
        rw [run_switch htl hev, isDomStep_switch] at this
        cases this
    · -- the last setting step is a crash or warm restart: `c` is back in the domain it started in
      rcases hcr with hcr | hcr
      · have hcrR : (readRun (State.empty dom dR) [] run)[s]? = some .crash := reading_at_step (s₀ := State.empty dom dR) hcr
        rw [hdc]
        refine Or.inr ⟨fun s' d' shp hpo hev => ?_, hstart⟩
        have hs'l : s' < run.length := by have := hpo.1; omega
        have hr := run_switch hs'l hev
        have hs's : s' < s := by
          rcases Nat.lt_or_ge s' s with h | h
          · exact h
          · exfalso
            rcases Nat.eq_or_lt_of_le h with heq | hlt'
            · subst heq
              rw [List.getElem?_eq_getElem hs'l, hr] at hcr
              cases hcr
            · have := (hlast s' hs'l hlt' hpo.1).1
              rw [hr, isDomStep_switch] at this
              cases this
        have hev' : (readRun (State.empty dom dR) [] run)[s']? = some (.switchDomain c d' shp) := hev
        have hs'R : ((readRun (State.empty dom dR) [] run)[s']?).isSome = true := by rw [hev']; rfl
        exact ⟨s, Or.inl hcrR, hb_to_crash hs's hs'R hcrR, hb_from_crash hs hcrR heR⟩
      · have hcrR : (readRun (State.empty dom dR) [] run)[s]? = some .crashWarm := reading_at_step (s₀ := State.empty dom dR) hcr
        rw [hdc]
        refine Or.inr ⟨fun s' d' shp hpo hev => ?_, hstart⟩
        have hs'l : s' < run.length := by have := hpo.1; omega
        have hr := run_switch hs'l hev
        have hs's : s' < s := by
          rcases Nat.lt_or_ge s' s with h | h
          · exact h
          · exfalso
            rcases Nat.eq_or_lt_of_le h with heq | hlt'
            · subst heq
              rw [List.getElem?_eq_getElem hs'l, hr] at hcr
              cases hcr
            · have := (hlast s' hs'l hlt' hpo.1).1
              rw [hr, isDomStep_switch] at this
              cases this
        have hev' : (readRun (State.empty dom dR) [] run)[s']? = some (.switchDomain c d' shp) := hev
        have hs'R : ((readRun (State.empty dom dR) [] run)[s']?).isSome = true := by rw [hev']; rfl
        exact ⟨s, Or.inr hcrR, hb_to_crashWarm hs's hs'R hcrR, hb_from_crashWarm hs hcrR heR⟩

/-- The index domain of the reading is A's domain: `domainAtIdx` folds the events in index order
    (a grant to `c` at the index is judged by it though the event is another context's), and the
    fold steps exactly with `Step.apply`'s `dom`/`startDom` on the run's steps. -/
theorem domainAtIdx_readX {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ c, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domainAtIdx c τ =
      ((State.empty dom dR).after (run.take τ)).dom c := by
  have key : ∀ τ, τ ≤ run.length → ∀ c,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ =
        (((State.empty dom dR).after (run.take τ)).dom c,
          ((State.empty dom dR).after (run.take τ)).startDom c) := by
    intro τ
    induction τ with
    | zero =>
      intro _ c
      rfl
    | succ τ ih =>
      intro hτ c
      have hl : τ < run.length := by omega
      have ih' := ih (by omega) c
      have hevX : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event τ = some
          (readStep ((State.empty dom dR).after (run.take τ))
            (readRun (State.empty dom dR) [] (run.take τ)) run[τ]) :=
        reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem hl)
      have hfold : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) (τ + 1) =
          (match (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event τ with
          | some (.switchDomain c' d _) =>
              if c' == c then (d, ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ).2)
              else (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ
          | some (.spawn _ c' d) =>
              if c' == c then (d, d) else (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ
          | some .crash =>
              (((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ).2,
                ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ).2)
          | some .crashWarm =>
              (((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ).2,
                ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ).2)
          | _ => (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domIdxFrom c (dom c) τ) :=
        rfl
      rw [after_succ _ run hl, hfold, ih']
      cases hst : run[τ] with
      | switchDomain c' d shp' =>
        rw [hst] at hevX
        rw [hevX]
        simp only [readStep]
        by_cases hcc : c' = c
        · rw [if_pos (beq_iff_eq.mpr hcc)]
          refine Prod.ext ?_ ?_
          · show d = (if c = c' then d else ((State.empty dom dR).after (run.take τ)).dom c)
            rw [if_pos hcc.symm]
          · show ((State.empty dom dR).after (run.take τ)).startDom c =
              (Step.apply ((State.empty dom dR).after (run.take τ)) (.switchDomain c' d shp')).startDom c
            apply Eq.symm
            apply apply_startDom_other
            · intro c0 dd hc; cases hc
            · intro snap heq; cases heq
        · rw [if_neg (fun hb => hcc (beq_iff_eq.mp hb))]
          refine Prod.ext ?_ ?_
          · show ((State.empty dom dR).after (run.take τ)).dom c =
              (if c = c' then d else ((State.empty dom dR).after (run.take τ)).dom c)
            rw [if_neg (fun h => hcc h.symm)]
          · show ((State.empty dom dR).after (run.take τ)).startDom c =
              (Step.apply ((State.empty dom dR).after (run.take τ)) (.switchDomain c' d shp')).startDom c
            apply Eq.symm
            apply apply_startDom_other
            · intro c0 dd hc; cases hc
            · intro snap heq; cases heq
      | spawn c0 c' d =>
        rw [hst] at hevX
        rw [hevX]
        simp only [readStep]
        by_cases hcc : c' = c
        · rw [if_pos (beq_iff_eq.mpr hcc)]
          refine Prod.ext ?_ ?_
          · show d = (if c = c' then d else ((State.empty dom dR).after (run.take τ)).dom c)
            rw [if_pos hcc.symm]
          · show d = (if c = c' then d else ((State.empty dom dR).after (run.take τ)).startDom c)
            rw [if_pos hcc.symm]
        · rw [if_neg (fun hb => hcc (beq_iff_eq.mp hb))]
          refine Prod.ext ?_ ?_
          · show ((State.empty dom dR).after (run.take τ)).dom c =
              (if c = c' then d else ((State.empty dom dR).after (run.take τ)).dom c)
            rw [if_neg (fun h => hcc h.symm)]
          · show ((State.empty dom dR).after (run.take τ)).startDom c =
              (if c = c' then d else ((State.empty dom dR).after (run.take τ)).startDom c)
            rw [if_neg (fun h => hcc h.symm)]
      | crash =>
        rw [hst] at hevX
        rw [hevX]
        simp only [readStep]
        refine Prod.ext ?_ ?_
        · rfl
        · show ((State.empty dom dR).after (run.take τ)).startDom c =
            (Step.apply ((State.empty dom dR).after (run.take τ)) .crash).startDom c
          apply Eq.symm
          apply apply_startDom_other
          · intro c0 dd hc; cases hc
          · intro snap heq; cases heq
      | crashWarm =>
        rw [hst] at hevX
        rw [hevX]
        simp only [readStep]
        refine Prod.ext ?_ ?_
        · rfl
        · show ((State.empty dom dR).after (run.take τ)).startDom c =
            (Step.apply ((State.empty dom dR).after (run.take τ)) .crashWarm).startDom c
          apply Eq.symm
          apply apply_startDom_other
          · intro c0 dd hc; cases hc
          · intro snap heq; cases heq
      | restore snap =>
        exact absurd (hst ▸ List.getElem_mem hl) (hres snap)
      | _ =>
        rw [hst] at hevX
        rw [hevX]
        simp only [readStep]
        refine Prod.ext ?_ ?_
        · dsimp only []
          apply Eq.symm
          apply apply_dom_other
          · rfl
          · intro hc; cases hc
          · intro snap heq; cases heq
        · dsimp only []
          apply Eq.symm
          apply apply_startDom_other
          · intro c0 dd hc; cases hc
          · intro snap heq; cases heq
  intro τ hτ c
  exact congrArg Prod.fst (key τ hτ c)

end Gabbro.Core.AB
