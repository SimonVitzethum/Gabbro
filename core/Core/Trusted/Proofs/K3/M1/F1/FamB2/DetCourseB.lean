module

public import Core.Trusted.Proofs.K3.M1.F1.FamB2.DetThreadB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB2

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  The course and the input view of a family execution read off its context-`0` thread
  (assignment K3-W1d, part 1): the indices of the course of context `0` in start `n` are
  exactly the indices of its segment `courseSeg evs n` (the start of an event is the number
  of crashes before it in the thread list), there is no course of any other context, and
  the input view is the course with answers kept and blanks blanked. Also the patterned
  course, its crash-freedom and the absence of endings and preemptions.
-/

/-- The event indices of a pairwise-increasing pair list increase along their map. -/
theorem pairwise_map_fst_lt {l : List (Nat × Ev)}
    (h : l.Pairwise (fun p q => p.1 < q.1)) : (l.map Prod.fst).Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih h.2⟩
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact h.1 p hp

/-- The event indices of a context list increase: happens-before forwards to index order. -/
theorem f1_eventsOf_pairwise_lt {z : Execution} (hwf : z.WellFormed) {evs : List (Nat × Ev)}
    (h : z.EventsOf 0 evs) : evs.Pairwise (fun p q => p.1 < q.1) := by
  apply List.Pairwise.imp_of_mem _ h.2.2
  intro a b _ _ hab
  exact hwf.hbForward _ _ hab

/-- The start of a non-crash event is the number of crashes before it in its thread list:
    a crash happens-before it exactly when its index is smaller. -/
theorem startOf_eq_crashCountBefore {x : Execution} (hwf : x.WellFormed)
    {evs : List (Nat × Ev)} (hevOf : x.EventsOf 0 evs) {i : Nat} {e : Ev}
    (hi : x.event i = some e) (hcr : e ≠ .crash) :
    x.startOf i = crashCountBefore evs i := by
  classical
  have hisize : i < x.size := (hwf.domain i).mp (by simp only [hi, Option.isSome_some])
  have hcrashEv : ∀ k, x.event k = some .crash ↔ (k, Ev.crash) ∈ evs :=
    fun k => ⟨fun hk => hevOf.1 k _ hk (Or.inr rfl),
      fun hk => (hevOf.2.1 (k, Ev.crash) hk).1⟩
  have hb_iff : ∀ k, x.event k = some .crash → (Hb x k i ↔ k < i) :=
    fun k hk => ⟨fun h => hwf.hbForward _ _ h, fun h => hwf.crashOut k i hk ⟨e, hi⟩ h⟩
  have heq : (List.range x.size).filter
        (fun k => decide (x.event k = some .crash ∧ Hb x k i)) =
      (evs.filter (fun p => p.2.ctorIdx = Ev.crash.ctorIdx ∧ p.1 < i)).map Prod.fst := by
    refine eq_of_pairwise_lt_mem (List.pairwise_lt_range.filter _)
      (pairwise_map_fst_lt ((f1_eventsOf_pairwise_lt hwf hevOf).filter _)) (fun k => ?_)
    constructor
    · intro hk
      obtain ⟨hklt, hkdec⟩ := List.mem_filter.mp hk
      rw [List.mem_range] at hklt
      obtain ⟨hkev, hkHb⟩ := decide_eq_true_eq.mp hkdec
      refine List.mem_map.mpr ⟨(k, Ev.crash), ?_, rfl⟩
      refine List.mem_filter.mpr ⟨(hcrashEv k).mp hkev, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨True.intro, (hb_iff k hkev).mp hkHb⟩
    · intro hk
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hpev, hpred⟩ := List.mem_filter.mp hp
      obtain ⟨hctor, hplt⟩ := decide_eq_true_eq.mp hpred
      have hpe : p.2 = .crash := ctorIdx_eq_crash.mp hctor
      have hkev : x.event p.1 = some .crash := by
        have h1 := (hevOf.2.1 p hpev).1
        rw [hpe] at h1
        exact h1
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (lt_trans hplt hisize), ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨hkev, (hb_iff p.1 hkev).mpr hplt⟩
  simp only [Execution.startOf, crashCountBefore, heq, List.length_map]

/-- Membership in a segment: membership in the thread list, not a crash, and the right
    number of crashes before. -/
theorem mem_segPairs {evs : List (Nat × Ev)} {n : Nat} {p : Nat × Ev} :
    p ∈ segPairs evs n ↔ p ∈ evs ∧ p.2.ctorIdx ≠ Ev.crash.ctorIdx ∧
      crashCountBefore evs p.1 = n := by
  simp only [segPairs, List.mem_filter, decide_eq_true_eq]

/-- The indices of the course events of start `n`. -/
def courseIdx (evs : List (Nat × Ev)) (n : Nat) : List Nat :=
  ((segPairs evs n).filter (fun p => (courseEv p.2).isSome)).map Prod.fst

/-- Membership in the course indices. -/
theorem mem_courseIdx {evs : List (Nat × Ev)} {n i : Nat} :
    i ∈ courseIdx evs n ↔ ∃ e, (i, e) ∈ segPairs evs n ∧ (courseEv e).isSome := by
  simp only [courseIdx, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨j, e⟩, ⟨hmem, his⟩, rfl⟩
    exact ⟨e, hmem, his⟩
  · rintro ⟨e, hmem, his⟩
    exact ⟨(i, e), ⟨hmem, his⟩, rfl⟩

/-- The course indices increase. -/
theorem pairwise_courseIdx {evs : List (Nat × Ev)}
    (hpair : evs.Pairwise (fun p q => p.1 < q.1)) (n : Nat) :
    (courseIdx evs n).Pairwise (· < ·) := by
  simp only [courseIdx, segPairs]
  exact pairwise_map_fst_lt ((hpair.filter _).filter _)

/-- Equal lists of optional events come from equal lists. -/
theorem map_some_inj {l1 l2 : List Ev} (h : l1.map some = l2.map some) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b l2 => cases h
  | cons a l ih =>
    cases l2 with
    | nil => cases h
    | cons b l2 =>
      simp only [List.map_cons, Option.some.injEq, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      congr 1
      exact ih ht

/-- The course event of an allowed non-crash thread event is its untimed form or nothing. -/
theorem courseEv_of_allowed {head lbl ch : Nat} {e : Ev}
    (h : f1AllowedBEv head lbl ch 0 e) (hcr : e ≠ .crash) :
    courseEv e = some e.untimed ∨ courseEv e = none := by
  rcases h with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl |
    ⟨pc, n0, cell, w, sc, ds, rfl, -⟩
  · exact Or.inl (by simp only [courseEv_send, Ev.untimed])
  · exact Or.inl (by simp only [courseEv_tick, Ev.untimed])
  · exact Or.inr courseEv_touch
  · exact Or.inl (by simp only [courseEv_recv, Ev.untimed])
  · exact (hcr rfl).elim
  · exact Or.inr courseEv_spec

/-- The course event of an allowed thread event is a crash only for a crash. -/
theorem eq_crash_of_courseEv_crash {head lbl ch : Nat} {e : Ev}
    (h : f1AllowedBEv head lbl ch 0 e) (hc : courseEv e = some .crash) : e = .crash := by
  rcases h with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl |
    ⟨pc, n0, cell, w, sc, ds, rfl, -⟩
  · rw [courseEv_send] at hc
    cases hc
  · rw [courseEv_tick] at hc
    cases hc
  · rw [courseEv_touch] at hc
    cases hc
  · rw [courseEv_recv] at hc
    cases hc
  · rfl
  · rw [courseEv_spec] at hc
    cases hc

/-- An answer is an input. -/
theorem inputAt_recv {x : Execution} {outside : Ctx → Bool} {i c : Nat} {m : Message}
    (hi : x.event i = some (.recv c m)) : x.InputAt outside i :=
  Or.inl ⟨c, m, hi⟩

/-- A send, tick, touch or transient run is no input: no clause of `InputAt` matches. -/
theorem not_inputAt_of_ne {x : Execution} {outside : Ctx → Bool} {i : Nat} {e : Ev}
    (hi : x.event i = some e)
    (h1 : ∀ c m, e ≠ .recv c m) (h2 : ∀ c v, e ≠ .clockRead c v)
    (h3 : ∀ c base size gen owner label kind purpose dur ly shp,
      e ≠ .alloc c base size gen owner label kind purpose dur ly shp)
    (h4 : ∀ c size label kind purpose dur ly ex,
      e ≠ .allocFail c size label kind purpose dur ly ex)
    (h5 : ∀ c, ¬ e.GivesTo c) (h6 : ∀ j, ¬ e.ReadsFrom j) :
    ¬ x.InputAt outside i := by
  intro h
  rcases h with ⟨c, m, he⟩ | ⟨c, v, he⟩ | ⟨c, base, size, gen, owner, label, kind, purpose,
      dur, ly, shp, he⟩ | ⟨c, size, label, kind, purpose, dur, ly, ex, he⟩ |
    ⟨e0, he, -, c0, hg⟩ | ⟨e0, j, he, hr, -⟩
  · rw [hi] at he
    exact (h1 c m (Option.some.inj he)).elim
  · rw [hi] at he
    exact (h2 c v (Option.some.inj he)).elim
  · rw [hi] at he
    exact (h3 c base size gen owner label kind purpose dur ly shp (Option.some.inj he)).elim
  · rw [hi] at he
    exact (h4 c size label kind purpose dur ly ex (Option.some.inj he)).elim
  · rw [hi] at he
    cases he
    exact (h5 c0 hg).elim
  · rw [hi] at he
    cases he
    exact (h6 j hr).elim

/-- Renaming an answer by any renaming changes nothing; the other cases are used pointwise. -/
theorem renamed_recv (θ : Nat → Nat) (c : Ctx) (m : Message) :
    Ev.renamed θ (.recv c m) = .recv c m := rfl

/-- Mapping a course by blanks and then by a renaming is the blanks themselves. -/
theorem map_blanksMap_renamed (θ : Nat → Nat) (l : List Ev) :
    (l.map blanksMap).map (Option.map (Ev.renamed θ)) = l.map blanksMap := by
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  show Option.map (Ev.renamed θ) (blanksMap e) = blanksMap e
  cases e with
  | recv c m => rfl
  | _ => rfl

/-- The course segment mapped by `some` is the course indices mapped by events. -/
theorem courseSeg_map_some_aux {x : Execution} :
    ∀ {l : List (Nat × Ev)},
      (∀ p ∈ l, x.event p.1 = some p.2 ∧
        (courseEv p.2 = some p.2.untimed ∨ courseEv p.2 = none)) →
      (l.filterMap (fun p => courseEv p.2)).map some =
        ((l.filter (fun p => (courseEv p.2).isSome)).map Prod.fst).map
          (fun i => (x.event i).map Ev.untimed) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hall
    obtain ⟨haev, hac⟩ := hall a List.mem_cons_self
    have htail := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    rcases hac with h | h
    · simp only [List.filterMap_cons, h, Option.toList_some, List.map_cons, List.filter_cons,
        Option.isSome_some, ↓reduceIte, List.map_cons, haev, Option.map_some]
      exact congrArg _ (ih htail)
    · simp only [List.filterMap_cons, h, Option.toList_none, List.nil_append, List.map_nil,
        List.filter_cons]
      rw [if_neg (by intro hcon; cases hcon)]
      exact ih htail

/-- The course segment mapped by `some` is the course indices mapped by events. -/
theorem courseSeg_map_some {x : Execution} {evs : List (Nat × Ev)} {n : Nat}
    (hev : ∀ p ∈ segPairs evs n, x.event p.1 = some p.2)
    (hc : ∀ p ∈ segPairs evs n,
      courseEv p.2 = some p.2.untimed ∨ courseEv p.2 = none) :
    (courseSeg evs n).map some =
      (courseIdx evs n).map (fun i => (x.event i).map Ev.untimed) :=
  courseSeg_map_some_aux (fun p hp => ⟨hev p hp, hc p hp⟩)

/-- The per-event trichotomy for the input view of a segment. -/
def SegViewHyp (x : Execution) (outside : Ctx → Bool) (p : Nat × Ev) : Prop :=
  x.event p.1 = some p.2 ∧
    (((∃ c m, p.2 = .recv c m) ∧ courseEv p.2 = some p.2 ∧ x.InputAt outside p.1) ∨
     (courseEv p.2 = some p.2.untimed ∧ blanksMap p.2.untimed = none ∧
        ¬ x.InputAt outside p.1) ∨
     courseEv p.2 = none)

open Classical in
/-- The blanked course segment is the course indices mapped by input-view entries. -/
theorem courseSeg_blanks_aux {x : Execution} {outside : Ctx → Bool} :
    ∀ {l : List (Nat × Ev)}, (∀ p ∈ l, SegViewHyp x outside p) →
      (l.filterMap (fun p => courseEv p.2)).map blanksMap =
        ((l.filter (fun p => (courseEv p.2).isSome)).map Prod.fst).map
          (fun i => if x.InputAt outside i then (x.event i).map Ev.untimed else none) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hall
    obtain ⟨haev, hac⟩ := hall a List.mem_cons_self
    have htail := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    obtain ⟨i, e⟩ := a
    rcases hac with ⟨⟨c, m, rfl⟩, hce, hia⟩ | ⟨hce, hbl, hia⟩ | hce
    · simp only [List.filterMap_cons, hce, Option.toList_some, List.map_cons, List.filter_cons,
        Option.isSome_some, ↓reduceIte, List.map_cons, haev, hia, blanksMap]
      exact congrArg _ (ih htail)
    · simp only [List.filterMap_cons, hce, Option.toList_some, List.map_cons, List.filter_cons,
        Option.isSome_some, ↓reduceIte, List.map_cons, hbl]
      rw [if_neg hia]
      exact congrArg _ (ih htail)
    · simp only [List.filterMap_cons, hce, Option.toList_none, List.nil_append, List.map_nil,
        List.filter_cons]
      rw [if_neg (by intro hcon; cases hcon)]
      exact ih htail

open Classical in
/-- The blanked course segment is the course indices mapped by input-view entries. -/
theorem courseSeg_blanks {x : Execution} {outside : Ctx → Bool} {evs : List (Nat × Ev)}
    {n : Nat} (hseg : ∀ p ∈ segPairs evs n, SegViewHyp x outside p) :
    (courseSeg evs n).map blanksMap =
      (courseIdx evs n).map
        (fun i => if x.InputAt outside i then (x.event i).map Ev.untimed else none) :=
  courseSeg_blanks_aux hseg


end Gabbro.Core.Goal.M1.FamB2
