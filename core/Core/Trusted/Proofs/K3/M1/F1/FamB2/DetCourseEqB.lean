module

public import Core.Trusted.Proofs.K3.M1.F1.FamB2.DetCourseB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB2

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-- The course data of a family execution: its thread list, the patterned and crash-free
    course segments, the course and input view of every context read off the thread list
    (context `0` only), and the absence of endings and preemptions. -/
theorem f1_course_eq {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) :
    ∃ evs, x.EventsOf 0 evs ∧ Thread x (M.code p) h 0 (TCtl.init (M.code p) 0) evs ∧
      (∀ n, PatternFrom head lbl ch 0 (courseSeg evs n)) ∧
      (∀ n, ∀ e ∈ courseSeg evs n, e ≠ .crash) ∧
      (∀ n, ∀ e ∈ courseSeg evs n, Ev.renamed id e = e) ∧
      (∀ c n es, x.CourseIn (M.decl p).outside c n es →
        es = if c = 0 then courseSeg evs n else []) ∧
      (∀ c n vs, x.InputViewIn (M.decl p).outside c n vs →
        vs = if c = 0 then (courseSeg evs n).map blanksMap else []) ∧
      (∀ n, x.InputViewIn (M.decl p).outside 0 n ((courseSeg evs n).map blanksMap)) ∧
      (∀ i c shp, x.event i ≠ some (.endCtx c shp)) ∧
      ∀ i c₀ c hs shp, x.event i ≠ some (.preempt c₀ c hs shp) := by
  have hx0 := hx
  obtain ⟨hEx, -, -, -, -, -⟩ := hx
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hEx
  obtain ⟨evs, hevOf, hinfo⟩ := hctxs 0
  obtain ⟨hth, -, -, -⟩ := hinfo.1 (hout 0)
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx0
  have hallowed : ∀ q ∈ evs, f1AllowedBEv head lbl ch 0 q.2 :=
    fun q hq => thread_f1_class hInstr hentry hcpu hth (f1BInv_init hentry 0) q hq
  have hseg_ev : ∀ {n : Nat} {q : Nat × Ev}, q ∈ segPairs evs n → q ∈ evs :=
    fun hq => (mem_segPairs.mp hq).1
  have hseg_ne : ∀ {n : Nat} {q : Nat × Ev}, q ∈ segPairs evs n → q.2 ≠ .crash :=
    fun hq hcon => (mem_segPairs.mp hq).2.1 (congrArg Ev.ctorIdx hcon)
  have hnoend : ∀ i c shp, x.event i ≠ some (.endCtx c shp) := by
    intro i c shp hi
    have hf := hform i _ hi
    rcases hf with heq | ⟨dd, rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n0, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
      cases heq
  have hnopre : ∀ i c₀ c hs shp, x.event i ≠ some (.preempt c₀ c hs shp) := by
    intro i c₀ c hs shp hi
    have hf := hform i _ hi
    rcases hf with heq | ⟨dd, rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n0, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
      cases heq
  have hnocand : ∀ {c : Ctx}, c ≠ 0 → ∀ (n i : Nat),
      ¬ x.CourseCand (M.decl p).outside c n i := by
    intro c hc0 n i hcand
    obtain ⟨e, hi, hctx, hof, -, -⟩ := hcand
    have hctx0 : e.ctx = c := by
      rcases hctx with h1 | ⟨houtEq, -⟩
      · exact h1
      · rw [hout e.ctx] at houtEq
        cases houtEq
    have hf := hform i e hi
    rcases hf with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
      ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · simp only [Ev.ctx] at hctx0
      exact hc0 hctx0.symm
    · simp only [Ev.ctx] at hctx0
      exact hc0 hctx0.symm
    · simp only [Ev.ctx] at hctx0
      exact hc0 hctx0.symm
    · simp only [Ev.ctx] at hctx0
      exact hc0 hctx0.symm
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
    · simp only [Ev.ctx] at hctx0
      exact hc0 hctx0.symm
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
    · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
  have hcourseCand_to_in : ∀ {n i : Nat},
      x.CourseCand (M.decl p).outside 0 n i → x.InCourse (M.decl p).outside 0 n i :=
    fun hcand => ⟨hcand, fun j shp _ _ => hnoend j 0 shp⟩
  have hinCourse_iff : ∀ n i, x.InCourse (M.decl p).outside 0 n i ↔
      i ∈ courseIdx evs n := by
    intro n i
    constructor
    · intro hinc
      obtain ⟨⟨e, hi, hctx, hof, htm, hstart⟩, -⟩ := hinc
      have hctx0 : e.ctx = 0 := by
        rcases hctx with h1 | ⟨houtEq, -⟩
        · exact h1
        · rw [hout e.ctx] at houtEq
          cases houtEq
      have hne : e ≠ .crash := by
        intro he
        rw [he] at hof
        simp only [Ev.ofHw, ↓reduceCtorEq] at hof
      have hcount : crashCountBefore evs i = n := by
        rw [← startOf_eq_crashCountBefore hwf hevOf hi hne]
        exact hstart
      have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨hctx0, hof⟩)
      have hseg : (i, e) ∈ segPairs evs n :=
        mem_segPairs.mpr ⟨hmem, fun hcon => hne (ctorIdx_eq_crash.mp hcon), hcount⟩
      have hf := hform i e hi
      rcases hf with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact mem_courseIdx.mpr ⟨_, hseg, by simp only [courseEv_send, Option.isSome_some]⟩
      · exact mem_courseIdx.mpr ⟨_, hseg, by simp only [courseEv_tick, Option.isSome_some]⟩
      · simp only [Ev.timing, ↓reduceCtorEq] at htm
      · exact mem_courseIdx.mpr ⟨_, hseg, by simp only [courseEv_recv, Option.isSome_some]⟩
      · exact (hne rfl).elim
      · simp only [Ev.timing, ↓reduceCtorEq] at htm
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
      · simp only [Ev.ofHw, ↓reduceCtorEq] at hof
    · intro hi
      obtain ⟨e, hseg, hce⟩ := mem_courseIdx.mp hi
      obtain ⟨hevev, hctor, hcount⟩ := mem_segPairs.mp hseg
      have hev2 := hevOf.2.1 (i, e) hevev
      have hi_eq : x.event i = some e := hev2.1
      have hcand_of : ∀ {e0 : Ev}, x.event i = some e0 → e0.ctx = 0 → e0.ofHw = false →
          e0.timing = false → e0 ≠ .crash → x.CourseCand (M.decl p).outside 0 n i :=
        fun hi2 hctx hof htm hne => ⟨_, hi2, Or.inl hctx, hof, htm,
          (startOf_eq_crashCountBefore hwf hevOf hi2 hne).trans hcount⟩
      have hf := hform i e hi_eq
      rcases hf with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨pc, n0, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact hcourseCand_to_in (hcand_of hi_eq rfl rfl rfl (fun hcon => by cases hcon))
      · exact hcourseCand_to_in (hcand_of hi_eq rfl rfl rfl (fun hcon => by cases hcon))
      · rw [courseEv_touch] at hce
        simp only [Option.isSome_none, Bool.false_eq_true] at hce
      · exact hcourseCand_to_in (hcand_of hi_eq rfl rfl rfl (fun hcon => by cases hcon))
      · exact (hctor rfl).elim
      · rw [courseEv_spec] at hce
        simp only [Option.isSome_none, Bool.false_eq_true] at hce
      · rcases hev2.2 with ⟨-, hof2⟩ | hcr2
        · simp only [Ev.ofHw, ↓reduceCtorEq] at hof2
        · cases hcr2
      · rcases hev2.2 with ⟨-, hof2⟩ | hcr2
        · simp only [Ev.ofHw, ↓reduceCtorEq] at hof2
        · cases hcr2
      · rcases hev2.2 with ⟨-, hof2⟩ | hcr2
        · simp only [Ev.ofHw, ↓reduceCtorEq] at hof2
        · cases hcr2
      · rcases hev2.2 with ⟨-, hof2⟩ | hcr2
        · simp only [Ev.ofHw, ↓reduceCtorEq] at hof2
        · cases hcr2
  have hseg_hyp : ∀ {n : Nat} {q : Nat × Ev}, q ∈ segPairs evs n →
      x.event q.1 = some q.2 ∧
      (courseEv q.2 = some q.2.untimed ∨ courseEv q.2 = none) ∧
      SegViewHyp x (M.decl p).outside q := by
    intro n q hq
    obtain ⟨i, e⟩ := q
    have hevev : (i, e) ∈ evs := (mem_segPairs.mp hq).1
    have hev : x.event i = some e := (hevOf.2.1 (i, e) hevev).1
    have hne : e ≠ .crash := hseg_ne hq
    have hall := hallowed (i, e) hevev
    have hc := courseEv_of_allowed hall hne
    refine ⟨hev, hc, hev, ?_⟩
    rcases hall with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl |
      ⟨pc, n0, cell, w, sc, ds, rfl, -⟩
    · refine Or.inr (Or.inl ⟨by simp only [courseEv_send, Ev.untimed], rfl, ?_⟩)
      exact not_inputAt_of_ne hev (fun c m hcon => by cases hcon)
        (fun c v hcon => by cases hcon)
        (fun c base size gen owner label kind purpose dur ly shp hcon => by cases hcon)
        (fun c size label kind purpose dur ly ex hcon => by cases hcon)
        (fun c hg => hg) (fun j hr => hr)
    · refine Or.inr (Or.inl ⟨by simp only [courseEv_tick, Ev.untimed], rfl, ?_⟩)
      exact not_inputAt_of_ne hev (fun c m hcon => by cases hcon)
        (fun c v hcon => by cases hcon)
        (fun c base size gen owner label kind purpose dur ly shp hcon => by cases hcon)
        (fun c size label kind purpose dur ly ex hcon => by cases hcon)
        (fun c hg => hg) (fun j hr => hr)
    · exact Or.inr (Or.inr courseEv_touch)
    · exact Or.inl ⟨⟨0, m, rfl⟩, courseEv_recv, inputAt_recv hev⟩
    · exact (hne rfl).elim
    · exact Or.inr (Or.inr courseEv_spec)
  refine ⟨evs, hevOf, hth, ?_, ?_, ?_, ?_, ?_, ?_, hnoend, hnopre⟩
  · intro n
    have hinit : PhaseInv head lbl ch 0 (TCtl.init (M.code p) 0) :=
      ⟨f1BInv_init hentry 0, by simp only [f1Phase, TCtl.init, hentry, ↓reduceIte]⟩
    have hpat := patternFrom_thread hInstr hentry hcpu hwf hth hevOf.2.2 0 hinit n
    by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte] at hpat ⊢ <;> exact hpat
  · intro n e he hcon
    have hex : ∃ q ∈ segPairs evs n, courseEv q.2 = some e := by
      simpa only [courseSeg, List.mem_filterMap] using he
    obtain ⟨q, hqseg, hce⟩ := hex
    exact hseg_ne hqseg (eq_crash_of_courseEv_crash (hallowed q (hseg_ev hqseg))
      (by rw [hce, hcon]))
  · intro n e he
    have hex : ∃ q ∈ segPairs evs n, courseEv q.2 = some e := by
      simpa only [courseSeg, List.mem_filterMap] using he
    obtain ⟨q, hqseg, hce⟩ := hex
    obtain ⟨i, e0⟩ := q
    have hall := hallowed (i, e0) (hseg_ev hqseg)
    have hne : e0 ≠ .crash := hseg_ne hqseg
    rcases hall with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl |
      ⟨pc, n0, cell, w, sc, ds, rfl, -⟩
    · rw [courseEv_send] at hce
      rw [(Option.some.inj hce).symm]
      rfl
    · rw [courseEv_tick] at hce
      rw [(Option.some.inj hce).symm]
      rfl
    · rw [courseEv_touch] at hce
      cases hce
    · rw [courseEv_recv] at hce
      rw [(Option.some.inj hce).symm]
      exact renamed_recv id 0 m
    · exact (hne rfl).elim
    · rw [courseEv_spec] at hce
      cases hce
  · intro c n es hcEs
    obtain ⟨is, hpair, hmem, hmap⟩ := hcEs
    by_cases hc0 : c = 0
    · subst hc0
      have his_eq : is = courseIdx evs n :=
        eq_of_pairwise_lt_mem hpair (pairwise_courseIdx (f1_eventsOf_pairwise_lt hwf hevOf) n)
          (fun i => (hmem i).trans (hinCourse_iff n i))
      have hmap2 : es.map some = (courseSeg evs n).map some := by
        rw [← hmap, his_eq]
        exact (courseSeg_map_some (fun q hq => (hseg_hyp hq).1)
          (fun q hq => (hseg_hyp hq).2.1)).symm
      rw [if_pos rfl]
      exact map_some_inj hmap2
    · have his_nil : is = [] := by
        cases is with
        | nil => rfl
        | cons a is => exact (hnocand hc0 n a ((hmem a).mp List.mem_cons_self).1).elim
      rw [his_nil] at hmap
      rw [if_neg hc0]
      cases es with
      | nil => rfl
      | cons e es =>
        simp only [List.map_nil, List.map_cons] at hmap
        cases hmap
  · intro c n vs hv
    obtain ⟨is, hpair, hmem, hmap⟩ := hv
    by_cases hc0 : c = 0
    · subst hc0
      have his_eq : is = courseIdx evs n := by
        refine eq_of_pairwise_lt_mem hpair
          (pairwise_courseIdx (f1_eventsOf_pairwise_lt hwf hevOf) n) (fun i => ?_)
        rw [hmem i]
        constructor
        · rintro ⟨hcand, -⟩
          exact (hinCourse_iff n i).mp (hcourseCand_to_in hcand)
        · intro hi
          exact ⟨((hinCourse_iff n i).mpr hi).1, Or.inl ((hinCourse_iff n i).mpr hi)⟩
      rw [if_pos rfl, ← hmap, his_eq]
      exact (courseSeg_blanks (fun q hq => (hseg_hyp hq).2.2)).symm
    · have his_nil : is = [] := by
        cases is with
        | nil => rfl
        | cons a is => exact (hnocand hc0 n a ((hmem a).mp List.mem_cons_self).1).elim
      rw [if_neg hc0, ← hmap, his_nil]
      rfl
  · intro n
    refine ⟨courseIdx evs n, pairwise_courseIdx (f1_eventsOf_pairwise_lt hwf hevOf) n,
      fun i => ?_, ?_⟩
    · constructor
      · intro hi
        have hinc := (hinCourse_iff n i).mpr hi
        exact ⟨hinc.1, Or.inl hinc⟩
      · rintro ⟨hcand, -⟩
        exact (hinCourse_iff n i).mp (hcourseCand_to_in hcand)
    · exact (courseSeg_blanks (fun q hq => (hseg_hyp hq).2.2)).symm


end Gabbro.Core.Goal.M1.FamB2
