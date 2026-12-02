module

public import Core.Trusted.Proofs.AB.Inv.Recv

/-
  The domain A gives a running context is the domain B finds for it at its events (`DomainAt`): the domain of
  its last switch, or of its one spawn, or its starting domain. A context of the program runs once, so it is
  spawned at most once and switches only after its spawn.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Whether a step sets the domain of context `c`. -/
def isDomStep (c : Ctx) : Step → Bool
  | .spawn _ c' _ => Nat.beq c' c
  | .switchDomain c' _ => Nat.beq c' c
  | _ => false

theorem apply_dom_other (s : State) (r : Step) (c : Ctx) (h : isDomStep c r = false) :
    (Step.apply s r).dom c = s.dom c := by
  cases r with
  | spawn c0 c' d =>
    have hne : c ≠ c' := fun he => by subst he; rw [show isDomStep c (.spawn c0 c d) = true from Nat.beq_refl c] at h; cases h
    show (if c = c' then d else s.dom c) = s.dom c
    rw [if_neg hne]
  | switchDomain c' d =>
    have hne : c ≠ c' := fun he => by subst he; rw [show isDomStep c (.switchDomain c d) = true from Nat.beq_refl c] at h; cases h
    show (if c = c' then d else s.dom c) = s.dom c
    rw [if_neg hne]
  | _ => rfl

theorem isDomStep_true {c : Ctx} {r : Step} (h : isDomStep c r = true) :
    (∃ c0 d, r = .spawn c0 c d) ∨ ∃ d, r = .switchDomain c d := by
  cases r with
  | spawn c0 c' d =>
    have he : c' = c := Nat.eq_of_beq_eq_true h
    subst he
    exact Or.inl ⟨c0, d, rfl⟩
  | switchDomain c' d =>
    have he : c' = c := Nat.eq_of_beq_eq_true h
    subst he
    exact Or.inr ⟨d, rfl⟩
  | _ => cases h

/-- The domain of `c` is its starting domain and no step set it, or the last step that set it names it. -/
def DomCase (dom : Ctx → Domain) (run : Run) (τ : Nat) (c : Ctx) : Prop :=
  ((∀ s (hs : s < run.length), s < τ → isDomStep c run[s] = false) ∧
      ((State.empty dom).after (run.take τ)).dom c = dom c) ∨
  ∃ s, s < τ ∧ ((∃ c0, run[s]? = some (.spawn c0 c (((State.empty dom).after (run.take τ)).dom c))) ∨
      run[s]? = some (.switchDomain c (((State.empty dom).after (run.take τ)).dom c))) ∧
    ∀ s' (hs' : s' < run.length), s < s' → s' < τ → isDomStep c run[s'] = false

theorem domCase (dom : Ctx → Domain) (run : Run) (c : Ctx) : ∀ τ, τ ≤ run.length → DomCase dom run τ c := by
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
      rcases isDomStep_true hd with ⟨c0, d, hr⟩ | ⟨d, hr⟩
      · left
        refine ⟨c0, ?_⟩
        rw [List.getElem?_eq_getElem hl, hr]
        show some (Step.spawn c0 c d) = some (Step.spawn c0 c (if c = c then d else _))
        rw [if_pos rfl]
      · right
        rw [List.getElem?_eq_getElem hl, hr]
        show some (Step.switchDomain c d) = some (Step.switchDomain c (if c = c then d else _))
        rw [if_pos rfl]
    | false =>
      rw [apply_dom_other _ _ c hd]
      rcases ih (by omega) with ⟨hnone, hdom⟩ | ⟨s, hs, hset, hlast⟩
      · refine Or.inl ⟨fun s hs' h => ?_, hdom⟩
        by_cases hsτ : s = τ
        · subst hsτ
          exact hd
        · exact hnone s hs' (by omega)
      · refine Or.inr ⟨s, by omega, hset, fun s' hs' h1 h2 => ?_⟩
        by_cases hsτ : s' = τ
        · subst hsτ
          exact hd
        · exact hlast s' hs' h1 (by omega)

theorem apply_spawn_started (s : State) (c0 c : Ctx) (d : Nat) : (Step.apply s (.spawn c0 c d)).started c = true := by
  show (if c = c then true else s.started c) = true
  rw [if_pos rfl]

/-- The domain A gives a running context of the program at an event of it is the domain B finds there. -/
theorem domainAt_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) (hconf : Confinement (State.empty dom) run)
    (hnc : ∀ r ∈ run, r ≠ .crash) (hout : OutsideCleared decl (State.empty dom) run)
    (hf : Faithful (State.empty dom) run) {c : Ctx} {τ : Nat} {e : Ev}
    (he : (readRun (State.empty dom) [] run)[τ]? = some e) (hctx : e.ctx = c)
    (hst : ((State.empty dom).after (run.take τ)).started c = true) :
    (Execution.ofList (readRun (State.empty dom) [] run) dom).DomainAt c τ
      (((State.empty dom).after (run.take τ)).dom c) := by
  have hsw := reading_sw_forward dom horig hnc hconf hout hf
  have hτl : τ < run.length := (reading_at he).1
  rcases domCase dom run c τ (Nat.le_of_lt hτl) with ⟨hnone, hdom⟩ | ⟨s, hs, hset, hlast⟩
  · refine Or.inr ⟨fun s d' hpo hev => ?_, Or.inr ⟨fun s c0 d' hev hb => ?_, hdom.symm⟩⟩
    · have hsl : s < run.length := by have := hpo.1; omega
      have hre := reading_lock_event hsl hev
      have hr : run[s] = .switchDomain c d' := by
        cases hrun : run[s] with
        | switchDomain a b => rw [hrun] at hre; cases hre; rfl
        | _ => rw [hrun] at hre; cases hre
      have := hnone s hsl hpo.1
      rw [hr] at this
      rw [show isDomStep c (.switchDomain c d') = true from Nat.beq_refl c] at this
      cases this
    · have hlt := hb_forward_of (ofList_po_forward _ dom) hsw hb
      have hsl : s < run.length := by omega
      have hre := reading_lock_event hsl hev
      have hr : run[s] = .spawn c0 c d' := readStep_spawn hre.symm
      have := hnone s hsl hlt
      rw [hr] at this
      rw [show isDomStep c (.spawn c0 c d') = true from Nat.beq_refl c] at this
      cases this
  · have hsl : s < run.length := by omega
    rcases hset with ⟨c0, hsp⟩ | hswd
    · -- the last setting step is the one spawn of `c`
      have hes := reading_at_step (s₀ := State.empty dom) hsp
      have hstarted : ((State.empty dom).after (run.take (s + 1))).started c = true := by
        rw [after_succ _ run hsl]
        rw [List.getElem?_eq_getElem hsl] at hsp
        rw [Option.some.inj hsp]
        exact apply_spawn_started _ _ _ _
      refine Or.inr ⟨fun s' d' hpo hev => ?_, Or.inl ⟨s, c0, hes, ?_, fun t c1 d' hev hb1 hb2 => ?_⟩⟩
      · have hs'l : s' < run.length := by have := hpo.1; omega
        have hre := reading_lock_event hs'l hev
        have hr : run[s'] = .switchDomain c d' := by
          cases hrun : run[s'] with
          | switchDomain a b => rw [hrun] at hre; cases hre; rfl
          | _ => rw [hrun] at hre; cases hre
        rcases Nat.lt_or_ge s s' with hss | hss
        · have := hlast s' hs'l hss hpo.1
          rw [hr, show isDomStep c (.switchDomain c d') = true from Nat.beq_refl c] at this
          cases this
        · rcases Nat.eq_or_lt_of_le hss with heq | hlt'
          · subst heq
            rw [List.getElem?_eq_getElem hs'l, hr] at hsp
            cases hsp
          · -- a switch of `c` before its spawn: `c` ran before it was started
            have ho := allSteps_at horig hs'l
            rw [hr] at ho
            have hst' : ((State.empty dom).after (run.take s')).started c = true := by
              rcases ho with ⟨c', hs1, _, _, hc', _⟩ | ho
              · have : c = c' := hc'
                rw [this]
                exact hs1
              · exact (ho : False).elim
            have hmono := after_take_mono (Q := fun st => st.started c = true)
              (fun st r h => apply_started r h) (State.empty dom) run (Nat.le_of_lt hlt') hst'
            have hcs := allSteps_at hconf hsl
            rw [List.getElem?_eq_getElem hsl] at hsp
            rw [Option.some.inj hsp] at hcs
            have hcs' : ((State.empty dom).after (run.take s)).started c = false := hcs
            rw [hmono] at hcs'
            cases hcs'
      · exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨c0, c, _, e, hes, he, hctx⟩)))
      · -- a second spawn of `c` would find it started
        have hlt := hb_forward_of (ofList_po_forward _ dom) hsw hb1
        have htl : t < run.length := by
          have := hb_forward_of (ofList_po_forward _ dom) hsw hb2
          omega
        have hre := reading_lock_event htl hev
        have hr : run[t] = .spawn c1 c d' := readStep_spawn hre.symm
        have hct := allSteps_at hconf htl
        rw [hr] at hct
        have hct' : ((State.empty dom).after (run.take t)).started c = false := hct
        have hmono := after_take_mono (Q := fun st => st.started c = true)
          (fun st r h => apply_started r h) (State.empty dom) run (by omega : s + 1 ≤ t) hstarted
        rw [hmono] at hct'
        cases hct'
    · -- the last setting step is a switch of `c`
      have hes := reading_at_step (s₀ := State.empty dom) hswd
      refine Or.inl ⟨s, ⟨hs, _, _, hes, he, hctx.symm⟩, hes, fun t d' hpo1 hpo2 hev => ?_⟩
      have htl : t < run.length := by have := hpo2.1; omega
      have hre := reading_lock_event htl hev
      have hr : run[t] = .switchDomain c d' := by
        cases hrun : run[t] with
        | switchDomain a b => rw [hrun] at hre; cases hre; rfl
        | _ => rw [hrun] at hre; cases hre
      have := hlast t htl hpo1.1 hpo2.1
      rw [hr, show isDomStep c (.switchDomain c d') = true from Nat.beq_refl c] at this
      cases this

end Gabbro.Core.AB
