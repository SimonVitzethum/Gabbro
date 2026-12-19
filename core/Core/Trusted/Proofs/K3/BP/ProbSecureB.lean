module

public import Core.Trusted.Proofs.K3.BP.CanonB
public import Core.Trusted.Proofs.K3.B.RunsB
public import Core.Trusted.Proofs.K3.BP.ProbB
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic noninterference over machine B for `p0` (assignment K3-B4): nothing draws at
  `p0`, two valid adversaries deciding from the same observation add observationally
  equivalent executions (the coupling of `CoupleB` and the determinacy of `HeadB` make their
  new events agree wherever their picks match), and observationally equivalent chains have
  the same observation by `EqvB`; hence their observation probabilities agree at every depth.
-/

/-- Pairwise-ness passes to sublists. -/
theorem pairwise_of_sublist {α : Type} {R : α → α → Prop} {l l' : List α}
    (hsub : List.Sublist l' l) (h : l.Pairwise R) : l'.Pairwise R := by
  revert h
  induction hsub with
  | slnil =>
      intro _
      exact List.Pairwise.nil
  | cons a hsub ih =>
      intro h
      rw [List.pairwise_cons] at h
      exact ih h.2
  | cons_cons a hsub ih =>
      intro h
      rw [List.pairwise_cons] at h ⊢
      exact ⟨fun x hx => h.1 x (hsub.subset hx), ih h.2⟩

/-- Some fill of a pick is the pick itself: fill with the payload the pick already carries
    (and nothing at all when the new event is no received answer). -/
theorem fillB_self (dom0 : Ctx → Nat) (hh : List Execution) (x : Execution) :
    ∃ d, fillB dom0 hh x d = x := by
  cases hne : newEvent dom0 hh x with
  | none => exact ⟨0, by simp only [fillB, hne]⟩
  | some e =>
      cases e with
      | recv c m =>
          have hlt : (lastExec dom0 hh).size < x.size := by
            by_contra hc
            have hne2 := hne
            simp only [newEvent, hc, ↓reduceIte, ↓reduceCtorEq] at hne2
          have hlast : x.event (x.size - 1) = some (Ev.recv c m) := by
            have hne2 := hne
            simp only [newEvent, hlt, ↓reduceIte] at hne2
            exact hne2
          refine ⟨m.payload, ?_⟩
          have hfun : (fun i => if i = x.size - 1 then
              some (Ev.recv c { m with payload := m.payload }) else x.event i) = x.event := by
            funext i
            by_cases hi2 : i = x.size - 1
            · subst hi2
              rw [if_pos rfl, hlast]
            · simp only [hi2, ↓reduceIte]
          simp only [fillB, hne]
          cases x
          simp only [hfun]
      | _ => exact ⟨0, by simp only [fillB, hne]⟩

/-- A valid adversary's pick at a reached chain extends the last execution by one event and
    is itself an execution of `p0` (its fill at its own payload). -/
theorem valid_pick_execsB {hw : Hw} {A : AdversaryB} {fresh : Bool}
    (hvalid : A.ValidF fresh (M0.execsB p0 hw) (M0.decl p0) (M0.initDom p0))
    {hs : List Execution} (hr : ReachedBF fresh (M0.decl p0) (M0.initDom p0) A hs) :
    (lastExec (M0.initDom p0) hs).Extends (A hs) ∧
      (A hs).size = (lastExec (M0.initDom p0) hs).size + 1 ∧ M0.execsB p0 hw (A hs) := by
  obtain ⟨d, hd⟩ := fillB_self (M0.initDom p0) hs (A hs)
  have hdraw : Drawable (rndBF fresh (M0.decl p0) (M0.initDom p0) hs (A hs)) d := by
    intro ws hw2
    cases fresh with
    | false =>
      simp only [rndBF] at hw2
      cases hw2
    | true =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_true, rndB_none_p0 (M0.initDom p0) hs (A hs)] at hw2
      cases hw2
  obtain ⟨h1, h2, h3⟩ := hvalid hs d hr hdraw
  have hfill : fillBF fresh (M0.initDom p0) hs (A hs) d = A hs := by
    cases fresh with
    | false => rfl
    | true =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.fillBF_true]
      exact hd
  rw [hfill] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Below the size every index carries an event. -/
theorem exists_event_some_of_lt_size {x : Execution} (hx : x.WellFormed) {i : Nat}
    (hi : i < x.size) : ∃ e, x.event i = some e := by
  have hd := (hx.domain i).mpr hi
  cases h : x.event i with
  | none => simp only [h, Option.isSome_none, ↓reduceCtorEq] at hd
  | some e => exact ⟨e, rfl⟩

/-- At or above the size no index carries an event. -/
theorem event_none_of_le_size {x : Execution} (hx : x.WellFormed) {i : Nat}
    (hi : x.size ≤ i) : x.event i = none := by
  cases h : x.event i with
  | none => rfl
  | some e =>
      have hd := (hx.domain i).mp (by simp only [h, Option.isSome_some])
      exact absurd hd (by omega)

/-- The classified events of `p0` have the weaker form `EqvB` reads. -/
theorem p0EventForm_of_bEventForm {e : Ev} (h : BEventForm e) : P0EventForm e := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨d, _rd, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))))

/-- No classified event of `p0` is a register glitch. -/
theorem glitchOfB_none_of_bEventForm {e : Ev} (h : BEventForm e) : glitchOfB e = none := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- The thread of context `0` of an execution of `p0`, with its well-formedness facts. -/
theorem thread_of_execsB_p0 {hw : Hw} {x : Execution} (hx : M0.execsB p0 hw x) :
    ∃ evs, x.EventsOf 0 evs ∧ Thread x (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0) evs ∧
      x.WellFormed ∧ x.handoff = canonicalHandoff x.event ∧
      x.domain0 = M0.initDom p0 ∧ x.durRegion = durableOfText p0 ∧
      evs.Pairwise (fun p q => p.1 < q.1) := by
  obtain ⟨hEx, hdur, -, -, -, -⟩ := hx
  obtain ⟨hwf, hdom, -, -, -, -, -, -, -, -, hctxs, hho⟩ := hEx
  obtain ⟨evs, hevOf, hinfo⟩ := hctxs 0
  have hout : (M0.decl p0).outside 0 = false := p0_declAt.1 0
  obtain ⟨hth, -, -, -⟩ := hinfo.1 hout
  exact ⟨evs, hevOf, hth, hwf, hho, hdom, hdur, eventsOf_pairwise_lt hwf hevOf⟩

/-- Program order below the size of two executions of `p0` with the same events agrees:
    it is index order within a context among non-hardware events. -/
theorem execsB_po_agree {hw : Hw} {x x' : Execution} (hx : M0.execsB p0 hw x)
    (hx' : M0.execsB p0 hw x') (hev : ∀ i, x.event i = x'.event i) {i j : Nat}
    (hi : i < x.size) (hj : j < x.size) (hsize : x.size = x'.size) : x.po i j ↔ x'.po i j := by
  obtain ⟨e, he⟩ := exists_event_some_of_lt_size hx.1.1 hi
  obtain ⟨f, hf⟩ := exists_event_some_of_lt_size hx.1.1 hj
  have he' : x'.event i = some e := by
    rw [← hev i]
    exact he
  have hf' : x'.event j = some f := by
    rw [← hev j]
    exact hf
  have key : ∀ {y : Execution}, y.WellFormed → y.event i = some e → y.event j = some f →
      (y.po i j ↔ i < j ∧ e.ctx = f.ctx ∧ e.ofHw = false ∧ f.ofHw = false) := by
    intro y hyw hey hfy
    constructor
    · intro hpo
      exact ⟨hyw.hbForward i j (Hb.po hpo), hyw.poSameCtx i j e f hpo hey hfy,
        (hyw.poProgram i j e f hpo hey hfy).1, (hyw.poProgram i j e f hpo hey hfy).2⟩
    · rintro ⟨hlt, hctx, hof1, hof2⟩
      rcases hyw.poTotal i j e f (by omega) hey hfy hctx hof1 hof2 with h | h
      · exact h
      · have hback := hyw.hbForward j i (Hb.po h)
        omega
  exact (key hx.1.1 he hf).trans (key hx'.1.1 he' hf').symm

/-- Two chains are coupled when their last executions up to every prefix are observationally
    equivalent. -/
def ChainEqv (hs hs' : List Execution) : Prop :=
  hs.length = hs'.length ∧ ∀ j,
    ExecEqv (lastExec (M0.initDom p0) (hs.take j)) (lastExec (M0.initDom p0) (hs'.take j))

/-- Coupled chains end in observationally equivalent executions. -/
theorem ChainEqv.lastExec {hs hs' : List Execution} (h : ChainEqv hs hs') :
    ExecEqv (lastExec (M0.initDom p0) hs) (lastExec (M0.initDom p0) hs') := by
  have h2 := h.2 hs.length
  rwa [List.take_of_length_le (le_refl _), List.take_of_length_le (le_of_eq h.1.symm)] at h2

/-- The last execution of a nonempty reached chain is an execution of `p0`. -/
theorem execsB_lastExec_of_reached {hw : Hw} {A : AdversaryB} {fresh : Bool}
    (hvalid : A.ValidF fresh (M0.execsB p0 hw) (M0.decl p0) (M0.initDom p0))
    {hs : List Execution} (hr : ReachedBF fresh (M0.decl p0) (M0.initDom p0) A hs) (hne : hs ≠ []) :
    M0.execsB p0 hw (lastExec (M0.initDom p0) hs) := by
  have hrG : ReachedG (rndBF fresh (M0.decl p0) (M0.initDom p0)) (fillBF fresh (M0.initDom p0)) A hs := hr
  cases hrG with
  | nil => exact (hne rfl).elim
  | step d hd hpre =>
      simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of p0_decl_probB.2.2.1, lastExec,
        List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
      exact (valid_pick_execsB hvalid hpre).2.2

/-- Coupled reached chains have the same observation at every level. -/
theorem lowObsB_eq_of_chainEqv {hw : Hw} {fresh : Bool} (hrows : M0.rowsHold p0 hw) {ℓ : Nat}
    {A A' : AdversaryB}
    (hvalid : A.ValidF fresh (M0.execsB p0 hw) (M0.decl p0) (M0.initDom p0))
    (hvalid' : A'.ValidF fresh (M0.execsB p0 hw) (M0.decl p0) (M0.initDom p0))
    {hs hs' : List Execution} (hr : ReachedBF fresh (M0.decl p0) (M0.initDom p0) A hs)
    (hr' : ReachedBF fresh (M0.decl p0) (M0.initDom p0) A' hs') (hchain : ChainEqv hs hs') :
    M0.lowObsB p0 hw ℓ hs = M0.lowObsB p0 hw ℓ hs' := by
  have hlen := hchain.1
  have hlastEqv := hchain.lastExec
  have hform : ∀ i e, (lastExec (M0.initDom p0) hs).event i = some e → P0EventForm e := by
    intro i e hi
    by_cases hne : hs = []
    · subst hne
      have hempty : (lastExec (M0.initDom p0) ([] : List Execution)).event i = none := rfl
      rw [hempty] at hi
      simp only [↓reduceCtorEq] at hi
    · exact p0EventForm_of_bEventForm
        (b_class hrows (execsB_lastExec_of_reached hvalid hr hne) i e hi)
  have h1 : (lastExec (M0.initDom p0) hs).lowOutputs hw (M0.decl p0).outside hw.confined
        (M0.decl p0).clearance (M0.decl p0).release (M0.decl p0).level hw.isolated ℓ =
      (lastExec (M0.initDom p0) hs').lowOutputs hw (M0.decl p0).outside hw.confined
        (M0.decl p0).clearance (M0.decl p0).release (M0.decl p0).level hw.isolated ℓ :=
    lowOutputs_agree_p0 hlastEqv hform
  have h2 := sharedSeen_agree hlastEqv hw.outsideTouches hw.wall
  have h4 : (lastExec (M0.initDom p0) hs).lowInputs (M0.decl p0).outside (M0.decl p0).clearance hw.wall hw.isolated ℓ =
      (lastExec (M0.initDom p0) hs').lowInputs (M0.decl p0).outside (M0.decl p0).clearance hw.wall hw.isolated ℓ :=
    lowInputs_agree_p0 hlastEqv hform
  have hseen : enabledSeenB (M0.execsB p0 hw) (M0.decl p0) hw.wall hw.isolated ℓ
        (M0.initDom p0) hs =
      enabledSeenB (M0.execsB p0 hw) (M0.decl p0) hw.wall hw.isolated ℓ (M0.initDom p0) hs' := by
    simp only [enabledSeenB, hlen]
    apply List.map_congr_left
    intro j _
    have heqvj := hchain.2 j
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · funext c
      exact propext (enabledB_agree heqvj)
    · simp only [Execution.obsTime, timelineBefore_agree heqvj.2.1, heqvj.1]
  have h3 : enabledChangesB (M0.execsB p0 hw) (M0.decl p0) hw.wall hw.isolated ℓ
        (M0.initDom p0) hs =
      enabledChangesB (M0.execsB p0 hw) (M0.decl p0) hw.wall hw.isolated ℓ
        (M0.initDom p0) hs' := by
    simp only [enabledChangesB, hseen]
  simp only [CodeModel.lowObsB, h1, h2, h3, h4]

/-- A classified event at the coupling bound survives in the coupled remainder, unless it is
    a hardware event. -/
theorem mem_coupled_of_bEventForm {x : Execution} {evs eh : List (Nat × Ev)} {N : Nat}
    (hevOf : x.EventsOf 0 evs) (hpres : ∀ p ∈ evs, N ≤ p.1 → p ∈ eh) {e : Ev}
    (he : x.event N = some e) (hform : BEventForm e) : (N, e) ∈ eh ∨ e.ofHw = true := by
  by_cases hof : e.ofHw = true
  · exact Or.inr hof
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    refine Or.inl (hpres (N, e) ?_ (le_refl N))
    refine hevOf.1 N e he (Or.inl ⟨?_, hofF⟩)
    rcases hform with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
      ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hofF
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hofF
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hofF

/-- The step of the coupling: on coupled reached chains, two valid adversaries that add the
    same events at level `ℓ` add observationally equivalent executions, and the extended
    chains stay coupled. -/
theorem pick_couple_p0 {hw : Hw} {fresh : Bool} (hrows : M0.rowsHold p0 hw) {ℓ : Nat} {A A' : AdversaryB}
    (hvalid : A.ValidF fresh (M0.execsB p0 hw) (M0.decl p0) (M0.initDom p0))
    (hvalid' : A'.ValidF fresh (M0.execsB p0 hw) (M0.decl p0) (M0.initDom p0))
    (hsame : A.SameLowF fresh (M0.decl p0) (M0.initDom p0) ℓ (M0.lowObsB p0 hw ℓ) A')
    {hs hs' : List Execution} (hr : ReachedBF fresh (M0.decl p0) (M0.initDom p0) A hs)
    (hr' : ReachedBF fresh (M0.decl p0) (M0.initDom p0) A' hs') (hchain : ChainEqv hs hs') :
    ExecEqv (A hs) (A' hs') ∧ ChainEqv (hs ++ [A hs]) (hs' ++ [A' hs']) := by
  obtain ⟨hfaults, hcpu⟩ := p0_rowsHold_faultfree hrows
  obtain ⟨hExt, hsizeA, hpickE⟩ := valid_pick_execsB hvalid hr
  obtain ⟨hExt', hsizeA', hpickE'⟩ := valid_pick_execsB hvalid' hr'
  have hlen := hchain.1
  have hobs := lowObsB_eq_of_chainEqv (ℓ := ℓ) hrows hvalid hvalid' hr hr' hchain
  have hpm := hsame hs hs' hr hr' hobs
  have hlastEqv := hchain.lastExec
  have hsizeLast := hlastEqv.1
  set N := (lastExec (M0.initDom p0) hs).size with hN
  have hevBelow : ∀ i, i < N → (A hs).event i = (A' hs').event i := by
    intro i hi
    exact (hExt.2.2.1 i hi).trans ((hlastEqv.2.1 i).trans (hExt'.2.2.1 i (by omega)).symm)
  obtain ⟨evs, hevOf, hth, hwf, hho, hdom0, hdur, hpair⟩ := thread_of_execsB_p0 hpickE
  obtain ⟨evs', hevOf', hth', hwf', hho', hdom0', hdur', hpair'⟩ :=
    thread_of_execsB_p0 hpickE'
  have hDom : ∀ i d, (A hs).DomainAt 0 i d → d = 0 := domainAt_zero_of_execsB hrows hpickE
  have hDom' : ∀ i d, (A' hs').DomainAt 0 i d → d = 0 :=
    domainAt_zero_of_execsB hrows hpickE'
  obtain ⟨th, th2, eh, eh', hth1, hth2, ht1, ht2, hrel, hmin1, hmin2, hpres1, hpres2,
      hsub1, hsub2⟩ :=
    thread_couple hcpu hDom hDom' hth hth' (bInvD_init hw 0) (bInvD_init hw 0) (Or.inl rfl)
      hpair hpair'
      (by
        intro p hp hi
        obtain ⟨i, e⟩ := p
        exact hevOf'.1 i e ((hevBelow i hi).symm.trans (hevOf.2.1 (i, e) hp).1)
          (hevOf.2.1 (i, e) hp).2)
      (by
        intro p hp hi
        obtain ⟨i, e⟩ := p
        exact hevOf.1 i e ((hevBelow i hi).trans (hevOf'.2.1 (i, e) hp).1)
          (hevOf'.2.1 (i, e) hp).2)
  obtain ⟨e, he⟩ := exists_event_some_of_lt_size hwf (show N < (A hs).size by omega)
  obtain ⟨e', he'⟩ := exists_event_some_of_lt_size hwf' (show N < (A' hs').size by omega)
  have hformE : BEventForm e := b_class hrows hpickE N e he
  have hformE' : BEventForm e' := b_class hrows hpickE' N e' he'
  have hmem : (N, e) ∈ eh ∨ e.ofHw = true :=
    mem_coupled_of_bEventForm hevOf hpres1 he hformE
  have hmem' : (N, e') ∈ eh' ∨ e'.ofHw = true :=
    mem_coupled_of_bEventForm hevOf' hpres2 he' hformE'
  have hltA : (lastExec (M0.initDom p0) hs).size < (A hs).size := by omega
  have hltA' : (lastExec (M0.initDom p0) hs').size < (A' hs').size := by omega
  have ha : newEvent (M0.initDom p0) hs (A hs) = some e := by
    have h1 : (A hs).size - 1 = N := by omega
    simp only [newEvent, hltA, ↓reduceIte, h1]
    exact he
  have hb : newEvent (M0.initDom p0) hs' (A' hs') = some e' := by
    have h1 : (A' hs').size - 1 = N := by omega
    simp only [newEvent, hltA', ↓reduceIte, h1]
    exact he'
  have hprog : progCtx (M0.decl p0) e = progCtx (M0.decl p0) e' := by
    have h1 := hpm.1
    rw [ha, hb] at h1
    simp only [Option.bind_some] at h1
    exact h1
  have hpick : progCtx (M0.decl p0) e = none →
      pickB (M0.decl p0) ℓ (A hs) e = pickB (M0.decl p0) ℓ (A' hs') e' := by
    intro hnone
    have ha1 : (newEvent (M0.initDom p0) hs (A hs)).bind (progCtx (M0.decl p0)) = none := by
      rw [ha]
      exact hnone
    have ha2 : (newEvent (M0.initDom p0) hs (A hs)).bind glitchOfB = none := by
      rw [ha]
      exact glitchOfB_none_of_bEventForm hformE
    have h5 := hpm.2.2.2.2.1 ha1 ha2
    rw [ha, hb] at h5
    simp only [Option.map_some] at h5
    exact Option.some.inj h5
  have hee : e = e' := head_det_p0 hcpu hDom hDom' hevBelow hth1 hth2 ht1 ht2 hrel
    (pairwise_of_sublist hsub1 hpair) (pairwise_of_sublist hsub2 hpair') hmin1 hmin2
    he he' hformE hformE' hmem hmem' hprog hpick
  have hevents : ∀ i, (A hs).event i = (A' hs').event i := by
    intro i
    by_cases hlt : i < N
    · exact hevBelow i hlt
    · by_cases heq : i = N
      · subst heq
        rw [he, he', hee]
      · have hbig : (A hs).size ≤ i := by omega
        have hbig' : (A' hs').size ≤ i := by omega
        rw [event_none_of_le_size hwf hbig, event_none_of_le_size hwf' hbig']
  have heqvPicks : ExecEqv (A hs) (A' hs') := by
    refine ⟨by omega, hevents, by rw [hdom0, hdom0'], by rw [hdur, hdur'], ?_, ?_⟩
    · intro i j hi hj
      exact execsB_po_agree hpickE hpickE' hevents hi hj (by omega)
    · intro i j
      rw [hho, hho', funext hevents]
  have hchain' : ChainEqv (hs ++ [A hs]) (hs' ++ [A' hs']) := by
    refine ⟨by simp only [List.length_append, List.length_singleton, hlen], ?_⟩
    intro j
    by_cases hj : j ≤ hs.length
    · have hj' : j ≤ hs'.length := by omega
      rw [List.take_append_of_le_length hj, List.take_append_of_le_length hj']
      exact hchain.2 j
    · have hj1 : (hs ++ [A hs]).length ≤ j := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hj1' : (hs' ++ [A' hs']).length ≤ j := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [List.take_of_length_le hj1, List.take_of_length_le hj1']
      simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some]
      exact heqvPicks
  exact ⟨heqvPicks, hchain'⟩

/-- Probabilistic noninterference over B for `p0`: nothing draws, and on coupled reached
    chains the two adversaries add observationally equivalent executions with the same
    observation, so their expectations over the observation agree at every depth. -/
theorem k3_probNoninterferentB {hw : Hw} (hrows : M0.rowsHold p0 hw) (ℓ : Nat) :
    ProbNoninterferentB (M0.execsB p0 hw) (M0.decl p0) (M0.initDom p0) ℓ
      (M0.lowObsB p0 hw ℓ) hw.freshRandom := by
  classical
  have hrandom : ∀ q, (M0.decl p0).random q = [] := p0_decl_probB.2.2.1
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    exact absurd hws.symm hne
  · intro A A' hvalid hvalid' _ _ _ _ hsame k T
    have key : ∀ (n : Nat) (hs hs' : List Execution),
        ReachedBF hw.freshRandom (M0.decl p0) (M0.initDom p0) A hs →
        ReachedBF hw.freshRandom (M0.decl p0) (M0.initDom p0) A' hs' → ChainEqv hs hs' →
        expOfG (rndB (M0.decl p0) (M0.initDom p0)) (fillB (M0.initDom p0)) A
            (fun hh => if T (M0.lowObsB p0 hw ℓ hh) then 1 else 0) n hs =
          expOfG (rndB (M0.decl p0) (M0.initDom p0)) (fillB (M0.initDom p0)) A'
            (fun hh => if T (M0.lowObsB p0 hw ℓ hh) then 1 else 0) n hs' := by
      intro n
      induction n with
      | zero =>
          intro hs hs' hr hr' hchain
          have hobs := lowObsB_eq_of_chainEqv (ℓ := ℓ) hrows hvalid hvalid' hr hr' hchain
          show (if T (M0.lowObsB p0 hw ℓ hs) then (1 : ℚ) else 0) =
            (if T (M0.lowObsB p0 hw ℓ hs') then (1 : ℚ) else 0)
          rw [hobs]
      | succ n ih =>
          intro hs hs' hr hr' hchain
          obtain ⟨-, hchain'⟩ := pick_couple_p0 hrows hvalid hvalid' hsame hr hr' hchain
          have hrnd := rndB_none_p0 (M0.initDom p0) hs (A hs)
          have hrnd' := rndB_none_p0 (M0.initDom p0) hs' (A' hs')
          have hdraw : Drawable (rndBF hw.freshRandom (M0.decl p0) (M0.initDom p0) hs (A hs)) 0 := by
            intro ws hw2
            rw [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom] at hw2
            simp only [↓reduceCtorEq] at hw2
          have hdraw' : Drawable (rndBF hw.freshRandom (M0.decl p0) (M0.initDom p0) hs' (A' hs')) 0 := by
            intro ws hw2
            rw [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom] at hw2
            simp only [↓reduceCtorEq] at hw2
          have hreach1 : ReachedBF hw.freshRandom (M0.decl p0) (M0.initDom p0) A (hs ++ [A hs]) := by
            have h1 : (hs ++ [match rndBF hw.freshRandom (M0.decl p0) (M0.initDom p0) hs (A hs) with
                | some _ => fillBF hw.freshRandom (M0.initDom p0) hs (A hs) 0 | none => A hs]) = hs ++ [A hs] := by
              simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom]
            rw [← h1]
            exact ReachedG.step 0 hdraw hr
          have hreach1' : ReachedBF hw.freshRandom (M0.decl p0) (M0.initDom p0) A' (hs' ++ [A' hs']) := by
            have h1 : (hs' ++ [match rndBF hw.freshRandom (M0.decl p0) (M0.initDom p0) hs' (A' hs') with
                | some _ => fillBF hw.freshRandom (M0.initDom p0) hs' (A' hs') 0 | none => A' hs']) =
                hs' ++ [A' hs'] := by
              simp only [Gabbro.Core.Goal.M1.ProbFresh.rndBF_none_of hrandom]
            rw [← h1]
            exact ReachedG.step 0 hdraw' hr'
          simp only [expOfG, hrnd, hrnd']
          exact ih _ _ hreach1 hreach1' hchain'
    have hrandom : ∀ q, (M0.decl p0).random q = [] := p0_decl_probB.2.2.1
    simp only [Gabbro.Core.Goal.M1.ProbFresh.probBF_eq_probB_of_noRandom hrandom]
    refine key k [] [] ReachedG.nil ReachedG.nil ⟨rfl, ?_⟩
    intro j
    exact ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end Gabbro.Core.Goal
