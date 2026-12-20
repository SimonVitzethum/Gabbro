module

public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableStepB
public import Core.Trusted.Proofs.K3.B.PortableB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  Portability over machine B for a family program: every execution under one hardware choice
  satisfying its rows replays under every other such choice agreeing on crashes, by the
  simulation of `f1_simThread` over a fresh list of events (the send, the tick with the new
  duration, the touch with the new touch, answers and crashes), whose untimed threads are
  those of the original: transient runs are dropped, which no thread reads, and ticks survive
  untimed whatever their duration. This is `B/PortableB.lean` with code, head address, send
  label, channel and answer labels as parameters.
-/

/-- A built event that is no crash acts for context `0` and is no hardware event. -/
theorem f1_ctx0_of_yform_ne {lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1YEvForm lbl ch qlab e) (hne : e ≠ .crash) :
    e.ctx = 0 ∧ e.ofHw = false := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (hne rfl).elim

/-- The indexed events of a suffix of a built execution are pairwise in happens-before. -/
theorem f1_idxList_pairwise_hb {lbl ch : Nat} {qlab : Nat → Nat} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, f1YEvForm lbl ch qlab e) →
      (idxList pre.length evs).Pairwise
        (fun p q => Hb (Execution.ofList (pre ++ evs) dom dur) p.1 q.1) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _
    exact List.Pairwise.nil
  | cons e evs ih =>
    intro hforms
    apply List.Pairwise.cons
    · intro p hp
      obtain ⟨j, eb⟩ := p
      obtain ⟨k, hj, hk2⟩ := mem_idxList.mp hp
      have hevHead : (pre ++ e :: evs)[pre.length]? = some e := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
      have hevP : (pre ++ e :: evs)[j]? = some eb := by
        rw [hj, List.getElem?_append_right (by omega)]
        have hsub : pre.length + 1 + k - pre.length = k + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
        exact hk2
      have hlt : pre.length < j := by omega
      by_cases hcrashE : e = .crash
      · subst hcrashE
        exact hb_crash_left hlt hevHead ⟨eb, hevP⟩
      by_cases hcrashP : eb = .crash
      · subst hcrashP
        exact hb_crash_right hlt ⟨e, hevHead⟩ hevP
      · have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
        have hformP := hforms eb (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_of_getElem? hk2)))
        obtain ⟨hctxE, hofE⟩ := f1_ctx0_of_yform_ne hformE hcrashE
        obtain ⟨hctxP, hofP⟩ := f1_ctx0_of_yform_ne hformP hcrashP
        exact Hb.po ⟨hlt, e, eb, hevHead, hevP, by rw [hctxE, hctxP], hofE, hofP⟩
    · have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      exact ih'

/-- The indexed events of a built execution are its events of context `0`. -/
theorem f1_eventsOf_zero_forms {lbl ch : Nat} {qlab : Nat → Nat} {evs : List Ev}
    {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, f1YEvForm lbl ch qlab e) :
    (Execution.ofList evs dom dur).EventsOf 0 (idxList 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    have hi' : evs[i]? = some e := hi
    exact mem_idxList.mpr ⟨i, by omega, hi'⟩
  · intro p hp
    obtain ⟨k, hik, hk⟩ := mem_idxList.mp hp
    refine ⟨?_, ?_⟩
    · show (Execution.ofList evs dom dur).event p.1 = some p.2
      rw [hik]
      simp only [Nat.zero_add, ofList_event]
      exact hk
    · have hform := hforms p.2 (List.mem_of_getElem? hk)
      by_cases hcrash : p.2 = .crash
      · exact Or.inr hcrash
      · exact Or.inl (f1_ctx0_of_yform_ne hform hcrash)
  · exact f1_idxList_pairwise_hb (pre := ([] : List Ev)) hforms

/-- The crash events of a built execution are the events of any other context. -/
theorem f1_eventsOf_ne_forms {lbl ch : Nat} {qlab : Nat → Nat} {evs : List Ev}
    {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} (hc : c ≠ 0) (hforms : ∀ e ∈ evs, f1YEvForm lbl ch qlab e) :
    (Execution.ofList evs dom dur).EventsOf c (crashPairs 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi' : evs[i]? = some e := hi
    have hform := hforms e (List.mem_of_getElem? hi')
    rcases hdisj with ⟨hctx, -⟩ | hcrash
    · by_cases hcr : e = .crash
      · subst hcr
        exact List.mem_filter.mpr ⟨mem_idxList.mpr ⟨i, by omega, hi'⟩, rfl⟩
      · have hctx0 := (f1_ctx0_of_yform_ne hform hcr).1
        exact absurd (hctx0.symm.trans hctx) (Ne.symm hc)
    · subst hcrash
      exact List.mem_filter.mpr ⟨mem_idxList.mpr ⟨i, by omega, hi'⟩, rfl⟩
  · intro p hp
    obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
    obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
    have hcrash : p.2 = .crash := match_crash_eq_true.mp hpBeq
    refine ⟨?_, Or.inr hcrash⟩
    show (Execution.ofList evs dom dur).event p.1 = some p.2
    rw [hik]
    simp only [Nat.zero_add, ofList_event]
    exact hk
  · exact (f1_idxList_pairwise_hb (pre := ([] : List Ev)) hforms).filter _

/-- A context does nothing but crash in a built execution: its thread is its crashes. -/
theorem f1_thread_crashPairs {C : Code} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {h' : Hw} :
    ∀ {pre evs : List Ev} {lbl ch : Nat} {qlab : Nat → Nat},
      (∀ e ∈ pre ++ evs, f1YEvForm lbl ch qlab e) → ∀ (t : TCtl) (c : Ctx),
        Thread (Execution.ofList (pre ++ evs) dom dur) C h' c t
          (crashPairs pre.length evs) := by
  intro pre evs lbl ch qlab
  induction evs generalizing pre with
  | nil =>
    intro _ t _
    exact Thread.done t
  | cons e evs ih =>
    intro hforms t c
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) (TCtl.init C c) c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      show Thread (Execution.ofList (pre ++ .crash :: evs) dom dur) C h' c t
        (crashPairs pre.length (.crash :: evs))
      rw [hfilter]
      exact Thread.crash ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | hcase
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hcase hcrash
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) t c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) = crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, Bool.false_eq_true,
          ite_false]
      show Thread (Execution.ofList (pre ++ e :: evs) dom dur) C h' c t
        (crashPairs pre.length (e :: evs))
      rw [hfilter]
      exact ih'

/-- No event of a family execution in B survives for a context other than `0`. -/
theorem f1_threadSurvEv_none_of_bform {head lbl ch : Nat} {qlab : Nat → Nat} {c : Ctx}
    (hc : c ≠ 0) {e : Ev} (h : f1BEventForm head lbl ch qlab e) :
    threadSurvEv c e = none := by
  have hne0 : ¬ ((0 : Nat) = c) := fun hh => hc hh.symm
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
    simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, hne0, Bool.true_eq_false,
      and_false, false_and, ↓reduceIte, ite_false]

/-- The surviving list of a family execution in B for a context other than `0` is empty. -/
theorem f1_survListX_ne_zero {head lbl ch : Nat} {qlab : Nat → Nat} {x : Execution}
    (hx : x.WellFormed)
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    {c : Ctx} (hc : c ≠ 0) :
    survListX x c = [] := by
  have hfilterNil : ∀ i ∈ List.range x.size,
      ¬ (((x.event i).bind (threadSurvEv c)).isSome = true) := by
    intro i hi hisSome
    have hlen : i < x.size := List.mem_range.mp hi
    have hsome : (x.event i).isSome = true := (hx.domain i).mpr hlen
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hnone : threadSurvEv c e = none := f1_threadSurvEv_none_of_bform hc (hform i e he)
    simp only [he, Option.bind_some, hnone, Option.isSome_none] at hisSome
    cases hisSome
  have hEq : survListX x c = ((List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv c)).isSome)).map
        (fun i => ((x.event i).bind (threadSurvEv c)).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  rw [hEq]
  have hnil : (List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv c)).isSome) = [] := by
    rw [List.filter_eq_nil_iff]
    exact hfilterNil
  rw [hnil]
  rfl

/-- No built event survives for a context other than `0`. -/
theorem f1_threadSurvEv_none_of_yform {lbl ch : Nat} {qlab : Nat → Nat} {c : Ctx}
    (hc : c ≠ 0) {e : Ev} (h : f1YEvForm lbl ch qlab e) :
    threadSurvEv c e = none := by
  have hne0 : ¬ ((0 : Nat) = c) := fun hh => hc hh.symm
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl <;>
    simp only [threadSurvEv, f1SendEv, Ev.ctx, Ev.ofHw, Ev.timing, hne0, Bool.true_eq_false,
      and_false, false_and, ↓reduceIte, ite_false]

/-- The surviving list of a built execution for a context other than `0` is empty. -/
theorem f1_threadSurvEvs_ne_zero {lbl ch : Nat} {qlab : Nat → Nat} {c : Ctx} (hc : c ≠ 0) :
    ∀ {l : List Ev}, (∀ e ∈ l, f1YEvForm lbl ch qlab e) → threadSurvEvs l c = [] := by
  intro l
  induction l with
  | nil =>
    intro _
    rfl
  | cons e l ih =>
    intro hforms
    simp only [threadSurvEvs, List.filterMap_cons,
      f1_threadSurvEv_none_of_yform hc (hforms e List.mem_cons_self), Option.toList_none,
      List.nil_append]
    exact ih (fun e' he' => hforms e' (List.mem_cons_of_mem _ he'))

/-- Portability over B for a family program. -/
theorem f1_portableB {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hlabel : ∀ q, labelOfText p q = qlab q)
    (hdomains : ∀ c, domainsOfText p c = 0) (hdurable : durableOfText p = none)
    {h h' : Hw} (hc : h.cpuFaults = false) (hcrashEq : h.crashes = h'.crashes) :
    ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y := by
  intro x hx
  have hxB := hx
  obtain ⟨hexec, -, hrecvExec, -, -, -⟩ := hx
  have hcrashCl := hexec.2.2.2.2.1
  have hctxs := hexec.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨evs0, hev0, hres0⟩ := hctxs 0
  have hth0 : Thread x (M.code p) h 0 (TCtl.init (M.code p) 0) evs0 :=
    (hres0.1 (hout 0)).1
  have hdom0 : (M.initDom p) 0 = 0 := hdomains 0
  have hrecv : ∀ m : Message, (∃ i, x.event i = some (.recv 0 m)) →
      m.label = qlab m.qid ∧ m.payload < 2 ^ 64 := by
    intro m ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := hrecvExec i 0 m hi
    exact ⟨by rw [h1, hlabel], h2⟩
  have hxWF : x.WellFormed := hexec.1
  obtain ⟨tail, tu'', tEnd, hth', hforms', -, -, -, -, hsurv, hcrashCorr⟩ :=
    f1_simThread hInstrF hInstr hentry hdom0 hc hrecv hth0 (f1BInv_init hentry 0)
      (fun p hp => (hev0.2.1 p hp).1) (TCtl.init (M.code p) 0) []
      (f1BInv_init hentry 0) rfl (fun e he => absurd he List.not_mem_nil) (Or.inl ⟨rfl, rfl⟩)
  have hpre : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)) shp,
      (Execution.ofList tail (M.initDom p) none).event j =
        some (.preempt c₀ c hs shp) → ∀ q ∈ l, j < q.1 →
      (∃ m, q.2 = .recv c m) ∨ q.2 = .crash ∨ ∃ k, j < k ∧ k < q.1 ∧
        (Execution.ofList tail (M.initDom p) none).event k = some .crash :=
    fun c j c₀ hs l shp hj => (f1_forms_no_preempt hforms' hj).elim
  have hpre2 : ∀ (c : Ctx) (j : Nat) (c₀ : Ctx) (hs : List Handle) (l : List (Nat × Ev)) shp,
      (Execution.ofList tail (M.initDom p) none).event j =
        some (.preempt c₀ c hs shp) → ∀ q ∈ l, q.1 < j →
      (∀ q' ∈ l, q.1 < q'.1 → q'.1 < j → ∃ m, q'.2 = .recv c m) →
      (∃ m, q.2 = .recv c m) ∨ q.2 = .crash ∨ (∃ cell w, q.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, q.2 = .spec c pc n cell w sc ds) ∨
        ∃ pc r v hh, q.2 = .glitch c pc r v hh :=
    fun c j c₀ hs l shp hj => (f1_forms_no_preempt hforms' hj).elim
  refine ⟨Execution.ofList tail (M.initDom p) none, ?_, ?_⟩
  · refine ⟨⟨f1_ofList_wellFormed_forms hforms', rfl, f1_forms_runtime hforms',
      fun i l v hi => (f1_forms_no_fault hforms' hi).elim, ?_,
      fun _ => f1_forms_mca hforms', ?_,
      fun i l hi => (f1_forms_no_writeBack hforms' hi).elim,
      fun i l hi => (f1_forms_no_drain hforms' hi).elim,
      fun i hh e hi => (f1_forms_no_devWrite hforms' hi).elim, ?_, rfl⟩,
      hdurable.symm, ?_,
      fun i hh e a d hi _ => (f1_forms_no_access hforms' hi).elim,
      fun i l v hi => (f1_forms_no_fault hforms' hi).elim,
      fun i c base size gen owner label kind purpose du ly shp hi =>
        (f1_forms_no_alloc hforms' hi).elim⟩
    · intro i hi
      have hi' : tail[i]? = some .crash := hi
      obtain ⟨p, hp, hp2⟩ := hcrashCorr .crash (List.mem_of_getElem? hi') rfl
      have hxcrash : x.event p.1 = some .crash := by
        have h1 := (hev0.2.1 p hp).1
        rw [hp2] at h1
        exact h1
      have hhcrash : h.crashes = true := hcrashCl p.1 hxcrash
      rw [← hcrashEq]
      exact hhcrash
    · intro i cell w hi
      have hi' : tail[i]? = some (.noise cell w) := hi
      have hcf := hforms' _ (List.mem_of_getElem? hi')
      rcases hcf with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell', w', hcase⟩ | ⟨m, hcase, -, -⟩ |
        hcase <;>
        simp only [f1SendEv, reduceCtorEq] at hcase
    · intro c
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨idxList 0 tail, f1_eventsOf_zero_forms hforms',
          fun _ => ⟨hth', fun hne => absurd rfl hne, fun j c₀ hs hj =>
            hpre 0 j c₀ hs (idxList 0 tail) hj,
            fun j c₀ hs hj => hpre2 0 j c₀ hs (idxList 0 tail) hj⟩,
          fun ht => absurd ht (by rw [hout 0]; exact Bool.false_ne_true)⟩
      · refine ⟨crashPairs 0 tail, f1_eventsOf_ne_forms hc0 hforms',
          fun _ => ⟨f1_thread_crashPairs (pre := ([] : List Ev)) (evs := tail) hforms'
            (TCtl.init (M.code p) c) c, ?_,
            fun j c₀ hs hj => hpre c j c₀ hs (crashPairs 0 tail) hj,
            fun j c₀ hs hj => hpre2 c j c₀ hs (crashPairs 0 tail) hj⟩,
          fun ht => absurd ht (by rw [hout c]; exact Bool.false_ne_true)⟩
        intro _ p hp hne
        obtain ⟨-, hpBeq⟩ := List.mem_filter.mp hp
        exact (hne (match_crash_eq_true.mp hpBeq)).elim
    · intro i c m hi
      have hi' : tail[i]? = some (.recv c m) := hi
      have hcf := hforms' _ (List.mem_of_getElem? hi')
      rcases hcf with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m', hcase, hlab, hpay⟩ |
        hcase
      · simp only [f1SendEv, reduceCtorEq] at hcase
      · simp only [reduceCtorEq] at hcase
      · simp only [reduceCtorEq] at hcase
      · simp only [Ev.recv.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        exact ⟨hlab.trans (hlabel m.qid).symm, hpay⟩
      · simp only [reduceCtorEq] at hcase
  · intro c es
    by_cases hc0 : c = 0
    · subst hc0
      have hsurv' : threadSurvEvs tail 0 =
          evs0.filterMap (fun p => threadSurvEv 0 p.2) := by
        have h1 := hsurv
        simp only [threadSurvEvs, List.filterMap_append, List.filterMap_nil, List.nil_append] at h1
        exact h1
      constructor
      · intro hthr
        have e1 : es = survListX x 0 := (threadIs_iff_survList hxWF).mp hthr
        rw [threadIs_ofList_iff, e1, survListX_eq_filterMap hxWF hev0, ← hsurv']
      · intro hthr
        rw [threadIs_ofList_iff] at hthr
        rw [threadIs_iff_survList hxWF, survListX_eq_filterMap hxWF hev0, ← hsurv']
        exact hthr
    · constructor
      · intro hthr
        have e1 : es = survListX x c := (threadIs_iff_survList hxWF).mp hthr
        have e2 : survListX x c = [] :=
          f1_survListX_ne_zero hxWF (f1_b_class hInstr hentry hout (fun q => hlabel q) hc hxB) hc0
        rw [threadIs_ofList_iff, e1, e2, f1_threadSurvEvs_ne_zero hc0 hforms']
      · intro hthr
        rw [threadIs_ofList_iff] at hthr
        rw [threadIs_iff_survList hxWF, hthr, f1_threadSurvEvs_ne_zero hc0 hforms',
          f1_survListX_ne_zero hxWF (f1_b_class hInstr hentry hout (fun q => hlabel q) hc hxB) hc0]

end Gabbro.Core.Goal.M1.FamB4
