module

public import Core.Trusted.Proofs.K3.M1.FamB2.DetThreadB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB2

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  The course of a family execution read off its thread (assignment K3-W1c, part 2):
  the start of an event is the number of crashes before it in the thread list, the
  course in a start is the patterned segment of that list, and the input view of the
  course is the course with blanks blanked. Hence two executions whose input views
  agree up to a prefix have prefix-related courses, which is determinism over B.
-/

/-- The range list is strictly increasing. -/
theorem range_pairwise_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact List.mem_range.mp ha

/-- The index list of a filtered event list mapped to first components is strictly
    increasing when the event list is happens-before ordered. -/
theorem pairwise_filterMap_fst {x : Execution} (hwf : x.WellFormed) :
    ∀ {l : List (Nat × Ev)}, l.Pairwise (fun p q => Hb x p.1 q.1) →
      (l.filterMap (fun p => (courseEv p.2).map (fun _ => p.1))).Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a l ih =>
    intro hpair
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hpair
    simp only [List.filterMap_cons]
    cases hce : courseEv a.2 with
    | none =>
      simp only [hce, Option.map_none, Option.toList_none, List.nil_append]
      exact ih hl
    | some e' =>
      simp only [hce, Option.map_some, Option.toList_some, List.pairwise_cons]
      refine ⟨?_, ih hl⟩
      intro b hb
      obtain ⟨q, hq, hqeq⟩ := List.mem_filterMap.mp hb
      obtain ⟨e0, -, rfl⟩ := Option.map_eq_some_iff.mp hqeq
      exact hwf.hbForward a.1 q.1 (ha q hq)

/-- A family execution carries its patterned thread segments. -/
theorem exists_thread_pattern {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) :
    ∃ evs, x.EventsOf 0 evs ∧ Thread x (M.code p) h 0 (TCtl.init (M.code p) 0) evs ∧
      evs.Pairwise (fun p q => Hb x p.1 q.1) ∧
      ∀ n, PatternFrom head lbl ch 0 (courseSeg evs n) := by
  obtain ⟨hEx, -, -, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, -, -, -, -, hctxs, -⟩ := hEx
  obtain ⟨evs, hevOf, hinfo⟩ := hctxs 0
  obtain ⟨hth, -, -, -⟩ := hinfo.1 (hout 0)
  refine ⟨evs, hevOf, hth, hevOf.2.2, fun n => ?_⟩
  have hinit : PhaseInv head lbl ch 0 (TCtl.init (M.code p) 0) := by
    refine ⟨f1BInv_init hentry 0, ?_⟩
    simp only [f1Phase, TCtl.init, hentry, ↓reduceIte]
  have hpat := patternFrom_thread hInstr hentry hcpu hwf hth hevOf.2.2 0 hinit n
  by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte] at hpat ⊢ <;> exact hpat

/-- The start of a thread event is the number of crashes before it in the thread list. -/
theorem startOf_eq {x : Execution} {evs : List (Nat × Ev)}
    (hevOf : x.EventsOf 0 evs) (hwf : x.WellFormed) {i : Nat} {e : Ev}
    (hi : (i, e) ∈ evs) : x.startOf i = crashCountBefore evs i := by
  classical
  have hpairF : ((List.range x.size).filter
      (fun k => decide (x.event k = some .crash ∧ Hb x k i))).Pairwise (· < ·) :=
    (range_pairwise_lt x.size).filter _
  have hpairR : ((evs.filter (fun p => p.2.ctorIdx = Ev.crash.ctorIdx ∧ p.1 < i)).map
      Prod.fst).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact (hevOf.2.2.filter _).imp (fun h => hwf.hbForward _ _ h)
  have hlist : (List.range x.size).filter
        (fun k => decide (x.event k = some .crash ∧ Hb x k i)) =
      (evs.filter (fun p => p.2.ctorIdx = Ev.crash.ctorIdx ∧ p.1 < i)).map Prod.fst := by
    apply eq_of_pairwise_lt_mem hpairF hpairR
    intro k
    simp only [List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨hk1, hk2⟩
      obtain ⟨hkev, hkhb⟩ := of_decide_eq_true hk2
      have hmem : (k, Ev.crash) ∈ evs :=
        hevOf.1 k .crash hkev (Or.inr rfl)
      refine ⟨(k, Ev.crash), ?_, rfl⟩
      refine ⟨hmem, ?_⟩
      simp only [decide_eq_true_eq]
      refine ⟨?_, hwf.hbForward k i hkhb⟩
      rw [ctorIdx_eq_crash]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hqev, hqpred⟩ := hq
      obtain ⟨hqcr, hqlt⟩ := of_decide_eq_true hqpred
      have hkev : x.event q.1 = some .crash := by
        have h2 := (hevOf.2.1 q hqev).1
        rw [h2, ctorIdx_eq_crash.mp hqcr]
      have hksize : (x.event q.1).isSome = true := by
        rw [hkev]
        exact Option.isSome_some
      refine ⟨(hwf.domain q.1).mp hksize, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨hkev, hwf.crashOut q.1 i hkev ⟨e, (hevOf.2.1 (i, e) hi).1⟩ hqlt⟩
  simp only [Execution.startOf, crashCountBefore, hlist, List.length_map]


/-- The course in a start is the threaded segment: the course indices are exactly the
    segment indices carrying a course event, by happens-before order. -/
theorem courseIn_eq_courseSeg {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) {evs : List (Nat × Ev)} (hevOf : x.EventsOf 0 evs)
    {n : Nat} {es : List Ev} (hc : x.CourseIn (M.decl p).outside 0 n es) :
    es = courseSeg evs n := by
  have hwf : x.WellFormed := hx.1.1
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  obtain ⟨is, hpairIs, hmemIs, hmapIs⟩ := hc
  have hnoend : ∀ (j : Nat), x.event j = some (.endCtx 0) → False := by
    intro j hj
    rcases hform j _ hj with heq | ⟨dd, rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n0, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hinc : ∀ i, x.InCourse (M.decl p).outside 0 n i ↔ x.CourseCand (M.decl p).outside 0 n i := by
    intro i
    constructor
    · intro h
      exact h.1
    · intro h
      refine ⟨h, ?_⟩
      intro j _ _ hj
      exact (hnoend j hj).elim
  have hpairSeg : ((segPairs evs n).filterMap
      (fun p => (courseEv p.2).map (fun _ => p.1))).Pairwise (· < ·) :=
    pairwise_filterMap_fst hwf (hevOf.2.2.filter _)
  have his : is = (segPairs evs n).filterMap (fun p => (courseEv p.2).map (fun _ => p.1)) := by
    apply eq_of_pairwise_lt_mem hpairIs hpairSeg
    intro i
    rw [hmemIs i, hinc i]
    constructor
    · rintro ⟨e, hev, hctx, hof, htim, hstart⟩
      have hctx0 : e.ctx = 0 := by
        rcases hctx with h1 | ⟨h1, -⟩
        · exact h1
        · rw [hout e.ctx] at h1
          cases h1
      have hmem : (i, e) ∈ evs := hevOf.1 i e hev (Or.inl ⟨hctx0, hof⟩)
      have hseg : (i, e) ∈ segPairs evs n := by
        simp only [segPairs, List.mem_filter]
        refine ⟨hmem, ?_⟩
        simp only [decide_eq_true_eq]
        refine ⟨?_, ?_⟩
        · simp only [Prod.snd, ctorIdx_eq_crash]
          intro hcr
          rcases hform i e hev with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m2, rfl, -, -⟩ |
            rfl | ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
          · cases hcr
          · cases hcr
          · cases hcr
          · cases hcr
          · cases hcr
          · cases hcr
          · cases hcr
          · cases hcr
          · cases hcr
        · rw [← startOf_eq hevOf hwf hmem]
          exact hstart
      refine List.mem_filterMap.mpr ⟨(i, e), hseg, ?_⟩
      rcases hform i e hev with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m2, rfl, -, -⟩ | rfl |
        ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
      · simp only [courseEv_send, Option.map_some]
      · simp only [courseEv_tick, Option.map_some]
      · simp only [Ev.timing, ↓reduceCtorEq] at htim
      · simp only [courseEv_recv, Option.map_some]
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
      · simp only [Ev.timing, ↓reduceCtorEq] at htim
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
    · intro hi
      obtain ⟨q, hqseg, hqeq⟩ := List.mem_filterMap.mp hi
      obtain ⟨hqevs, hqcr, hqcnt⟩ := List.mem_filter.mp hqseg
      obtain ⟨e0, hc0, rfl⟩ : ∃ e0, courseEv q.2 = some e0 ∧ q.1 = i := by
        cases hce : courseEv q.2 with
        | none =>
          rw [hce] at hqeq
          simp only [Option.map_none] at hqeq
          cases hqeq
        | some e0 =>
          rw [hce] at hqeq
          simp only [Option.map_some] at hqeq
          exact ⟨e0, rfl, hqeq.symm⟩
      have hqev : x.event q.1 = some q.2 := (hevOf.2.1 q hqevs).1
      have hq2 := (hevOf.2.1 q hqevs).2
      refine ⟨q.2, hqev, Or.inl ?_, ?_, ?_, ?_⟩
      · rcases hform q.1 q.2 hqev with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m2, rfl, -, -⟩ |
          rfl | ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rw [ctorIdx_eq_crash] at hqcr
          exact (hqcr rfl).elim
        · rfl
        · rfl
        · rfl
        · rfl
      · rcases hform q.1 q.2 hqev with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m2, rfl, -, -⟩ |
          rfl | ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rw [ctorIdx_eq_crash] at hqcr
          exact (hqcr rfl).elim
        · rfl
        · rfl
        · rfl
        · rfl
      · rcases hform q.1 q.2 hqev with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m2, rfl, -, -⟩ |
          rfl | ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rw [courseEv_touch] at hc0
          cases hc0
        · rfl
        · rw [ctorIdx_eq_crash] at hqcr
          exact (hqcr rfl).elim
        · rw [courseEv_spec] at hc0
          cases hc0
        · simp only [courseEv, Ev.ofHw, ↓reduceCtorEq, and_false, false_and, ↓reduceIte] at hc0
        · simp only [courseEv, Ev.ofHw, ↓reduceCtorEq, and_false, false_and, ↓reduceIte] at hc0
        · simp only [courseEv, Ev.ofHw, ↓reduceCtorEq, and_false, false_and, ↓reduceIte] at hc0
      · rw [startOf_eq hevOf hwf hqevs]
        exact hqcnt
  have hmap : es.map some = (courseSeg evs n).map some := by
    rw [← hmapIs, his]
    simp only [courseSeg, List.map_filterMap, Option.map_map]
    apply filterMap_congr_mem
    intro p hp
    have hpseg : p ∈ segPairs evs n := hp
    obtain ⟨hpev, -, -⟩ := List.mem_filter.mp hpseg
    have hpev2 : x.event p.1 = some p.2 := (hevOf.2.1 p hpev).1
    cases hce : courseEv p.2 with
    | none => rfl
    | some e0 =>
      have hformp := hform p.1 p.2 hpev2
      rcases hformp with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m2, rfl, -, -⟩ | rfl |
        ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
      · rw [courseEv_send] at hce
        cases hce
        rw [hpev2]
        rfl
      · rw [courseEv_tick] at hce
        cases hce
        rw [hpev2]
        rfl
      · rw [courseEv_touch] at hce
        cases hce
      · rw [courseEv_recv] at hce
        cases hce
        rw [hpev2]
        rfl
      · rw [ctorIdx_eq_crash] at hpseg
        exact (hpseg.2.1 rfl).elim
      · rw [courseEv_spec] at hce
        cases hce
      · have : courseEv (.fault l v) = none := by
          simp only [courseEv, Ev.ofHw, ↓reduceCtorEq, and_false, false_and, ↓reduceIte]
        rw [this] at hce
        cases hce
      · have : courseEv (.noise cell w) = none := by
          simp only [courseEv, Ev.ofHw, ↓reduceCtorEq, and_false, false_and, ↓reduceIte]
        rw [this] at hce
        cases hce
      · have : courseEv (.writeBack l) = none := by
          simp only [courseEv, Ev.ofHw, ↓reduceCtorEq, and_false, false_and, ↓reduceIte]
        rw [this] at hce
        cases hce
  apply List.ext_getElem?
  intro k
  have hk := congrArg (fun l : List Ev => l[k]?.map some) (by exact hmap)
  simp only [List.getElem?_map] at hk ⊢
  cases hk1 : es[k]? with
  | none =>
    rw [hk1] at hk
    simp only [Option.map_none] at hk
    rw [hk1]
    cases hk2 : (courseSeg evs n)[k]? with
    | none => rfl
    | some e2 =>
      rw [hk2] at hk
      cases hk
  | some e1 =>
    rw [hk1] at hk
    simp only [Option.map_some] at hk
    rw [hk1]
    cases hk2 : (courseSeg evs n)[k]? with
    | none =>
      rw [hk2] at hk
      cases hk
    | some e2 =>
      rw [hk2] at hk
      cases hk
      rfl

/-- The input view of a course is the course with blanks blanked. -/
theorem inputView_eq_blanksMap {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) {evs : List (Nat × Ev)} (hevOf : x.EventsOf 0 evs)
    {n : Nat} {es : List Ev} (hc : x.CourseIn (M.decl p).outside 0 n es) :
    ∃ vs, x.InputViewIn (M.decl p).outside 0 n vs ∧ vs = es.map blanksMap := by
  classical
  have hwf : x.WellFormed := hx.1.1
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  obtain ⟨is, hpair, hmem, hmap⟩ := hc
  have hnoend : ∀ (j : Nat), x.event j ≠ some (.endCtx 0) := by
    intro j hj
    rcases hform j _ hj with heq | ⟨dd, rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n0, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hinc : ∀ i, x.InCourse (M.decl p).outside 0 n i ↔ x.CourseCand (M.decl p).outside 0 n i := by
    intro i
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, fun j _ _ hj => (hnoend j hj).elim⟩
  refine ⟨is.map (fun i => if x.InputAt (M.decl p).outside i then (x.event i).map Ev.untimed
    else none), ⟨is, hpair, ?_, rfl⟩, ?_⟩
  · intro i
    rw [hmem i, hinc i]
    constructor
    · intro h
      exact ⟨h, Or.inl h⟩
    · rintro ⟨h, (h2 | h2)⟩
      · exact h
      · exact h
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < is.length
    · have hk1 : k < (is.map (fun i => if x.InputAt (M.decl p).outside i then
          (x.event i).map Ev.untimed else none)).length := by
        simp only [List.length_map]
        exact hk
      have hk2 : k < (es.map blanksMap).length := by
        have hlen : es.length = is.length := by
          have := congrArg List.length hmap
          simp only [List.length_map] at this
          exact this
        simp only [List.length_map, hlen]
        exact hk
      have hget : (es.map some)[k]? = (is.map (fun i => (x.event i).map Ev.untimed))[k]? := by
        rw [hmap]
      have hmain : ((es.map blanksMap)[k]?) = (es[k]?).map blanksMap := by
        rw [List.getElem?_map]
      have hmain2 : ((is.map (fun i => if x.InputAt (M.decl p).outside i then
            (x.event i).map Ev.untimed else none))[k]?) =
          (if x.InputAt (M.decl p).outside (is[k]'hk) then (x.event (is[k]'hk)).map Ev.untimed
            else none) := by
        rw [List.getElem?_map]
        simp only [List.getElem?_eq_getElem hk]
        rfl
      have hcan : x.CourseCand (M.decl p).outside 0 n (is[k]'hk) := (hinc _).mp ((hmem _).mp (by
        exact List.getElem_mem hk))
      obtain ⟨e, hev, hctx, hof, htim, -⟩ := hcan
      have hctx0 : e.ctx = 0 := by
        rcases hctx with h1 | ⟨h1, -⟩
        · exact h1
        · rw [hout e.ctx] at h1
          cases h1
      have heseq : es[k]? = some e.untimed := by
        have h2 := hget
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk] at h2
        rw [hev] at h2
        simp only [Option.map_some] at h2
        cases hk3 : es[k]? with
        | none =>
          rw [hk3] at h2
          cases h2
        | some e' =>
          rw [hk3] at h2
          cases h2
          exact hk3
      rw [hmain2, hmain, heseq]
      rcases hform (is[k]'hk) e hev with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
        rfl | ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
      · have hnot : ¬ x.InputAt (M.decl p).outside (is[k]'hk) := by
          intro h
          rcases h with ⟨c0, m0, hm⟩ | ⟨c0, v, hm⟩ |
            ⟨c0, base, size, gen, o, l, kk, pp, d, ly, hm, -⟩ |
            ⟨c0, size, l, kk, pp, d, ly, ex, hm, -⟩ | ⟨e', hm, hout', -⟩ | ⟨e', j, hm, hr, -⟩
          · rw [hev] at hm; cases hm
          · rw [hev] at hm; cases hm
          · rw [hev] at hm; cases hm
          · rw [hev] at hm; cases hm
          · rw [hout e'.ctx] at hout'
            cases hout'
          · rw [hev] at hm
            cases hm
            simp only [Ev.ReadsFrom] at hr
        simp only [hnot, ↓reduceIte, Ev.untimed, blanksMap]
      · have hnot : ¬ x.InputAt (M.decl p).outside (is[k]'hk) := by
          intro h
          rcases h with ⟨c0, m0, hm⟩ | ⟨c0, v, hm⟩ |
            ⟨c0, base, size, gen, o, l, kk, pp, d, ly, hm, -⟩ |
            ⟨c0, size, l, kk, pp, d, ly, ex, hm, -⟩ | ⟨e', hm, hout', -⟩ | ⟨e', j, hm, hr, -⟩
          · rw [hev] at hm; cases hm
          · rw [hev] at hm; cases hm
          · rw [hev] at hm; cases hm
          · rw [hev] at hm; cases hm
          · rw [hout e'.ctx] at hout'
            cases hout'
          · rw [hev] at hm
            cases hm
            simp only [Ev.ReadsFrom] at hr
        simp only [hnot, ↓reduceIte, Ev.untimed, blanksMap]
      · simp only [Ev.timing] at htim
      · have hyes : x.InputAt (M.decl p).outside (is[k]'hk) := Or.inl ⟨0, m, hev⟩
        simp only [hyes, ↓reduceIte, Ev.untimed, blanksMap]
      · simp only [Ev.ofHw] at hof
      · simp only [Ev.timing] at htim
      · simp only [Ev.ofHw] at hof
      · simp only [Ev.ofHw] at hof
      · simp only [Ev.ofHw] at hof
    · have hlen1 : (es.map blanksMap).length = is.length := by
        have hlen : es.length = is.length := by
          have := congrArg List.length hmap
          simp only [List.length_map] at this
          exact this
        simp only [List.length_map, hlen]
      rw [List.getElem?_eq_none_iff.mpr (by simp only [List.length_map]; exact hk),
        List.getElem?_eq_none_iff.mpr (by rw [hlen1]; exact hk)]

end Gabbro.Core.Goal.M1.FamB2
