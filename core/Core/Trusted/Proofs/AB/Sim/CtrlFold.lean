module

public import Core.Trusted.Proofs.AB.Sim.Upto

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Concatenating two forward readings. -/
theorem ctrlFold_append {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t₁ t₂ t₃ : TCtl}
    {evs₁ evs₂ : List (Nat × Ev)} (h₁ : CtrlFold x code hw c t₁ evs₁ t₂)
    (h₂ : CtrlFold x code hw c t₂ evs₂ t₃) : CtrlFold x code hw c t₁ (evs₁ ++ evs₂) t₃ := by
  induction h₁ with
  | nil => exact h₂
  | silent hown hins hsil hdm _ ih => exact CtrlFold.silent hown hins hsil hdm (ih h₂)
  | cons hstep _ ih => exact CtrlFold.cons hstep (ih h₂)

/-- Reading forward over a stop tail: the stop's tick and touch, the answers after it, and a
    final step (crash, warm restart or partial reset) from the cleared control. -/
theorem ctrlFold_stopTail {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {τs τ : Nat}
    {t t' t₀ : TCtl} {L : List (Nat × Ev)} {eFin : Ev} {evs0 : List (Nat × Ev)}
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) (dm : Nat)
    (hown : t.owed = none) (hins : code.instr t.pc = some .stop) (hdm : x.DomainAt c τs dm)
    (hsz : τs + 2 < x.size)
    (hend : x.event τs = some (.endCtx c (t.atJoin code.joinAt).ctlLab))
    (htick : x.event (τs + 1) =
      some (.tick c (hw.dur .stop (x.uarchAt τs (hw.timingCell dm)) (t.view x τs .stop)) false))
    (htouch : x.event (τs + 1 + 1) =
      some (.touch c (hw.timingCell dm)
        (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf x τs t.cleared .stop))))
    (hsplit : evsFrom x c (τs + 1 + 1 + 1) = L ++ evsFrom x c τ)
    (hL : ∀ p ∈ L, ∃ m, p.2 = .recv c m) (hτ : τ < x.size)
    (hev : x.event τ = some eFin) (hfin : CtrlStep x code hw c τ t.cleared eFin t')
    (hcondFin : (eFin.ctx = c ∧ eFin.ofHw = false) ∨ eFin = .crash ∨ eFin = .crashWarm)
    (hfold0 : CtrlFold x code hw c t₀ evs0 t)
    (hmem0 : ∀ p ∈ evs0, p.1 < τs ∧ x.event p.1 = some p.2 ∧
      ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm))
    (hcomp0 : ∀ j e, x.event j = some e →
      ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τs → (j, e) ∈ evs0) :
    ∃ evs, CtrlFold x code hw c t₀ evs t' ∧
      (∀ p ∈ evs, p.1 < τ + 1 ∧ x.event p.1 = some p.2 ∧
        ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, x.event j = some e →
        ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ + 1 → (j, e) ∈ evs) := by
  have hMine : ∀ {e : Ev}, Mine c e →
      (e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm := by
    intro e h
    rcases h with ⟨h1, h2⟩ | hcr
    · exact Or.inl ⟨h1, h2⟩
    · cases e with
      | crash => exact Or.inr (Or.inl rfl)
      | crashWarm => exact Or.inr (Or.inr rfl)
      | _ => cases hcr
  have hCond : ∀ {e : Ev}, ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) →
      Mine c e := by
    intro e h
    rcases h with ⟨h1, h2⟩ | rfl | rfl
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hMineFin : Mine c eFin := by
    rcases hcondFin with ⟨h1, h2⟩ | rfl | rfl
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hτ3 : τs + 1 + 1 < τ := by
    by_contra hle
    push_neg at hle
    have hmem : (τs + 1 + 1, .touch c (hw.timingCell dm)
        (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf x τs t.cleared .stop)))
        ∈ evsFrom x c τ :=
      (mem_evsFrom hdom _ _ rfl _).mpr ⟨hle, htouch, Or.inl ⟨rfl, rfl⟩⟩
    have hmem' : (τs + 1 + 1, .touch c (hw.timingCell dm)
        (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf x τs t.cleared .stop)))
        ∈ evsFrom x c (τs + 1 + 1 + 1) := by
      rw [hsplit]
      exact List.mem_append_right _ hmem
    have hge := (evsFrom_sorted x c (x.size - (τs + 1 + 1 + 1)) (τs + 1 + 1 + 1) rfl).2 _ hmem'
    change τs + 1 + 1 + 1 ≤ τs + 1 + 1 at hge
    omega
  have hLfold : ∀ (L : List (Nat × Ev)) (t : TCtl), (∀ p ∈ L, ∃ m, p.2 = .recv c m) →
      CtrlFold x code hw c t L t := by
    intro L
    induction L with
    | nil => intro t _; exact CtrlFold.nil
    | cons p L ihL =>
      intro t hL
      obtain ⟨m, hm⟩ := hL p (List.mem_cons_self ..)
      obtain ⟨j, e⟩ := p
      subst hm
      exact CtrlFold.cons (CtrlStep.recv (t := t) (j := j) m)
        (ihL t (fun q hq => hL q (List.mem_cons_of_mem _ hq)))
  refine ⟨evs0 ++ [(τs, .endCtx c (t.atJoin code.joinAt).ctlLab), (τs + 1, .tick c (hw.dur .stop (x.uarchAt τs (hw.timingCell dm)) (t.view x τs .stop)) false), (τs + 1 + 1, .touch c (hw.timingCell dm) (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf x τs t.cleared .stop)))] ++
    L ++ [(τ, eFin)], ?_, ?_, ?_⟩
  · exact ctrlFold_append (ctrlFold_append (ctrlFold_append hfold0 (CtrlFold.cons (CtrlStep.endCtx hins rfl)
        (CtrlFold.cons (CtrlStep.tickAny) (CtrlFold.cons (CtrlStep.touchAny) CtrlFold.nil))))
      (hLfold _ _ hL)) (CtrlFold.cons (hfin) CtrlFold.nil)
  · have hmem : ∀ q ∈ evs0 ++ [(τs, .endCtx c (t.atJoin code.joinAt).ctlLab), (τs + 1, .tick c (hw.dur .stop (x.uarchAt τs (hw.timingCell dm)) (t.view x τs .stop)) false), (τs + 1 + 1, .touch c (hw.timingCell dm) (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf x τs t.cleared .stop)))] ++
        L ++ [(τ, eFin)],
        q.1 < τ + 1 ∧ x.event q.1 = some q.2 ∧
        ((q.2.ctx = c ∧ q.2.ofHw = false) ∨ q.2 = .crash ∨ q.2 = .crashWarm) := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨h1, h2, h3⟩ := hmem0 q hq
            exact ⟨by omega, h2, h3⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨by omega, hend, Or.inl ⟨rfl, rfl⟩⟩
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨by omega, htick, Or.inl ⟨rfl, rfl⟩⟩
              · rw [List.mem_singleton.mp hq]
                exact ⟨by omega, htouch, Or.inl ⟨rfl, rfl⟩⟩
        · have hqL : q ∈ evsFrom x c (τs + 1 + 1 + 1) := by
            rw [hsplit]
            exact List.mem_append_left _ hq
          have hmemL := (mem_evsFrom hdom _ _ rfl q).mp hqL
          have hτmem : (τ, eFin) ∈ evsFrom x c τ :=
            (mem_evsFrom hdom _ _ rfl _).mpr ⟨Nat.le_refl τ, hev, hMineFin⟩
          have hpair := (evsFrom_sorted x c (x.size - (τs + 1 + 1 + 1)) (τs + 1 + 1 + 1) rfl).1
          rw [hsplit] at hpair
          have hlt : q.1 < τ := (List.pairwise_append.mp hpair).2.2 q hq (τ, eFin) hτmem
          exact ⟨by omega, hmemL.2.1, hMine hmemL.2.2⟩
      · rw [List.mem_singleton.mp hq]
        exact ⟨by omega, hev, hcondFin⟩
    exact fun p hp => hmem p hp
  · intro j e' he' hcond hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hτslt : j < τs ∨ (τs ≤ j ∧ j < τs + 1 + 1 + 1) ∨ (τs + 1 + 1 + 1 ≤ j ∧ j < τ) := by omega
      rcases hτslt with hj | ⟨hge, hlt⟩ | ⟨hge, hlt⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hcomp0 j e' he' hcond hj)))
      · rcases (show j = τs ∨ j = τs + 1 ∨ j = τs + 1 + 1 from by omega) with rfl | rfl | rfl
        · have hee : e' = .endCtx c (t.atJoin code.joinAt).ctlLab := Option.some.inj (he'.symm.trans hend)
          subst hee
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_self)))
        · have hee : e' = .tick c (hw.dur .stop (x.uarchAt τs (hw.timingCell dm)) (t.view x τs .stop)) false :=
            Option.some.inj (he'.symm.trans htick)
          subst hee
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
        · have hee : e' = .touch c (hw.timingCell dm)
              (hw.touch (x.uarchAt (τs + 1 + 1) (hw.timingCell dm)) .stop (t.touchOf x τs t.cleared .stop)) :=
            Option.some.inj (he'.symm.trans htouch)
          subst hee
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
      · have hmem_ev : (j, e') ∈ evsFrom x c (τs + 1 + 1 + 1) :=
          (mem_evsFrom hdom _ _ rfl (j, e')).mpr ⟨hge, he', hCond hcond⟩
        rw [hsplit] at hmem_ev
        rcases List.mem_append.mp hmem_ev with hLmem | hmemτ
        · exact List.mem_append_left _ (List.mem_append_right _ hLmem)
        · have hgeτ := (evsFrom_sorted x c (x.size - τ) τ rfl).2 (j, e') hmemτ
          omega
    · have hee : e' = eFin := Option.some.inj (he'.symm.trans hev)
      subst hee
      exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Reading a context's forward derivation forward: the events before `τ` it follows, each of the
    context or a crash, are exactly those before `τ` (the reconstruction a transient
    `regSample` or `divStale` of that context reads). -/
theorem upto_ctrlFold {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t₀ : TCtl}
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size)
    {τ : Nat} {t : TCtl} (h : Upto x code hw c t₀ τ t) :
    ∃ evs, CtrlFold x code hw c t₀ evs t ∧
      (∀ p ∈ evs, p.1 < τ ∧ x.event p.1 = some p.2 ∧
        ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
      (∀ j e, x.event j = some e →
        ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs) := by
  have hMine : ∀ {e : Ev}, Mine c e →
      (e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm := by
    intro e h
    rcases h with ⟨h1, h2⟩ | hcr
    · exact Or.inl ⟨h1, h2⟩
    · cases e with
      | crash => exact Or.inr (Or.inl rfl)
      | crashWarm => exact Or.inr (Or.inr rfl)
      | _ => cases hcr
  have hCond : ∀ {e : Ev}, ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) →
      Mine c e := by
    intro e h
    rcases h with ⟨h1, h2⟩ | rfl | rfl
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
  induction h with
  | start =>
    refine ⟨[], CtrlFold.nil, fun p hp => absurd hp List.not_mem_nil, ?_⟩
    intro j e _ _ hj
    omega
  | @silent τ t t' ins dm w _ hown hins hs hdm hw ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs, ?_, hmem, hcomp⟩
    have hf := ctrlFold_append hfold (CtrlFold.silent (w := w) hown hins hs hdm CtrlFold.nil)
    unfold TCtl.view TCtl.touchOf at hf ⊢
    rw [List.append_nil, silent_cellBases hs t (nextIndex x (evsFrom x c τ)) τ] at hf
    exact hf
  | @emit τ t t' ins e dm w hup hown hins hem hdm hw hτ he hc ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, e)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.emit hown hins hem hdm) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨hc, emits_ofHw hem⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = e := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @tick τ t p hup hown htk hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .tick c (hw.dur _ _ _) _)],
      ctrlFold_append hfold (CtrlFold.cons (CtrlStep.tickOwed hown htk) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .tick c (hw.dur _ _ _) _ := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @touch τ t p hup hown htk hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .touch c _ _)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.touchOwed hown htk) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .touch c _ _ := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @spec τ t pc n w ds sc dm hup hown hdm hfc hbound htr hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .spec c pc n (hw.timingCell dm) w sc ds)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.specStep hown hfc) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .spec c pc n (hw.timingCell dm) w sc ds := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @answer τ t m hup hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .recv c m)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.recv m) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .recv c m := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @other τ t hup hno ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs, hfold, fun p hp => ⟨by have h1 := (hmem p hp).1; omega, (hmem p hp).2.1, (hmem p hp).2.2⟩, ?_⟩
    intro j e' he' hcond hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hcomp j e' he' hcond hj
    · exact absurd (hCond hcond) (hno e' he')
  | @crash τ t t' hup hτ he hr ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .crash)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.crash hr) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inr (Or.inl rfl)⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .crash := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @resetDev τ t hup hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .resetDev c)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.resetDev) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .resetDev c := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @glitch τ t r v h hup hg hown hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .glitch c _ _ _ _)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.glitch hown) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .glitch c _ _ _ _ := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @glitchPc τ t r v h npc hup hg hown hn hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .glitchPc c _ _ _ _ _)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.glitchPc hown hn) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .glitchPc c _ _ _ _ _ := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @undSet τ t r v h npc hup hnd hown hτ he ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .undSet c _ _ _ _ _)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.undSet hnd hown) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inl ⟨rfl, rfl⟩⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .undSet c _ _ _ _ _ := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @crashWarm τ t t' hup hτ he hr ih =>
    obtain ⟨evs, hfold, hmem, hcomp⟩ := ih
    refine ⟨evs ++ [(τ, .crashWarm)], ctrlFold_append hfold (CtrlFold.cons (CtrlStep.crashWarm hr) CtrlFold.nil), ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨Nat.lt_succ_self τ, he, Or.inr (Or.inr rfl)⟩
    · intro j e' he' hcond hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact List.mem_append_left _ (hcomp j e' he' hcond hj)
      · have hee : e' = .crashWarm := Option.some.inj (he'.symm.trans he)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
  | @restart τs τ t t' L dm hup hown hins hdm hsz hend htick htouch hsplit hL hτ hev hr ih =>
    obtain ⟨evs0, hfold0, hmem0, hcomp0⟩ := ih
    exact ctrlFold_stopTail hdom dm hown hins hdm hsz hend htick htouch hsplit hL hτ hev
      (CtrlStep.crash hr) (Or.inr (Or.inl rfl)) hfold0 hmem0 hcomp0
  | @stopResetDev τs τ t L dm hup hown hins hdm hsz hend htick htouch hsplit hL hτ hev ih =>
    obtain ⟨evs0, hfold0, hmem0, hcomp0⟩ := ih
    exact ctrlFold_stopTail hdom dm hown hins hdm hsz hend htick htouch hsplit hL hτ hev
      (CtrlStep.resetDev) (Or.inl ⟨rfl, rfl⟩) hfold0 hmem0 hcomp0
  | @stopCrashWarm τs τ t t' L dm hup hown hins hdm hsz hend htick htouch hsplit hL hτ hev hr ih =>
    obtain ⟨evs0, hfold0, hmem0, hcomp0⟩ := ih
    exact ctrlFold_stopTail hdom dm hown hins hdm hsz hend htick htouch hsplit hL hτ hev
      (CtrlStep.crashWarm hr) (Or.inr (Or.inr rfl)) hfold0 hmem0 hcomp0

end Gabbro.Core.AB
