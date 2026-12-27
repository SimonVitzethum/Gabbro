module

public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Proofs.Ideal.Complete
public import Core.Trusted.Proofs.Ideal.Courses
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort

/- Satisfiability of the determinism premise bundle of `CodeModel.NonVacuous` at the
   measure of `Goal.OccurrenceSatisfiable`: two executions of an allocation and a send
   differing only in the allocator renaming of the allocation's base, with a non-empty
   course and `DeterministicRuns` on the two-run set — so the determinism leg is exercised
   on a pair meeting its premise with a real course (the model-bound form, an accepted
   deterministic text with `execsA` runs, is the concrete model's business). -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The allocation at base `0`. -/
def detAllocA : Ev := .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0

/-- The same allocation at base `100`. -/
def detAllocB : Ev := .alloc 0 100 1 0 0 0 .data 0 0 (fun _ => none) 0

/-- The send both executions carry. -/
def detSend : Ev := .send 0 ⟨0, 0, 0⟩ 0 false none

/-- The swapping renaming of the two allocation instances. -/
def detSwap : Nat → Nat := Equiv.swap (Nat.pair 0 0) (Nat.pair 100 0)

theorem detAllocA_renamed : detAllocA.renamed detSwap = detAllocB := by
  simp only [detAllocA, detAllocB, Ev.renamed, instBase, instGen, detSwap, Equiv.swap_apply_left, Nat.unpair_pair]

theorem detAllocB_renamed : detAllocB.renamed detSwap = detAllocA := by
  simp only [detAllocA, detAllocB, Ev.renamed, instBase, instGen, detSwap, Equiv.swap_apply_right, Nat.unpair_pair]

theorem detSend_renamed (θ : Nat → Nat) : detSend.renamed θ = detSend := rfl

theorem detAllocA_untimed : detAllocA.untimed = detAllocA := rfl
theorem detAllocB_untimed : detAllocB.untimed = detAllocB := rfl

theorem detAllocA_renamed_id : detAllocA.renamed id = detAllocA := by
  simp only [detAllocA, Ev.renamed, instBase, instGen, id_eq, Nat.unpair_pair]

theorem detAllocB_renamed_id : detAllocB.renamed id = detAllocB := by
  simp only [detAllocB, Ev.renamed, instBase, instGen, id_eq, Nat.unpair_pair]

/-- The two-event executions: course, inputs and input views of `[e0, e1]` with `e0` an
    allocation of context `0` and `e1` a send of context `0`. -/
theorem twoEvent_pre {e0 e1 : Ev} (h0ctx : e0.ctx = 0) (h1ctx : e1.ctx = 0)
    (ho0 : e0.ofHw = false) (ho1 : e1.ofHw = false) (ht0 : e0.timing = false) (ht1 : e1.timing = false)
    (halloc : ∃ c b s g o l k p d ly shp, e0 = .alloc c b s g o l k p d ly shp)
    (hsend : ∃ c m ch r a, e1 = .send c m ch r a) :
    (∀ c n i, (Execution.ofList [e0, e1] (fun _ => 0)).InCourse (fun _ => false) c n i ↔
      (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1))) ∧
    (∀ i, (Execution.ofList [e0, e1] (fun _ => 0)).InputAt (fun _ => false) i ↔ i = 0) ∧
    (∀ c n vs, (Execution.ofList [e0, e1] (fun _ => 0)).InputViewIn (fun _ => false) c n vs →
      vs = if c = 0 ∧ n = 0 then [some e0.untimed, none] else []) := by
  set x : Execution := Execution.ofList [e0, e1] (fun _ => 0) with hxdef
  have he0 : x.event 0 = some e0 := rfl
  have he1 : x.event 1 = some e1 := rfl
  have henv : ∀ i, 2 ≤ i → x.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  have hcrash : ∀ k, x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm := by
    intro k; constructor
    · intro hk
      by_cases hk2 : k < 2
      · interval_cases k
        · rw [he0] at hk
          have hrfl : e0 = .crash := Option.some.inj hk
          subst hrfl
          exact absurd ho0 (by decide)
        · rw [he1] at hk
          have hrfl : e1 = .crash := Option.some.inj hk
          subst hrfl
          exact absurd ho1 (by decide)
      · rw [henv k (by omega)] at hk; cases hk
    · intro hk
      by_cases hk2 : k < 2
      · interval_cases k
        · rw [he0] at hk
          have hrfl : e0 = .crashWarm := Option.some.inj hk
          subst hrfl
          exact absurd ho0 (by decide)
        · rw [he1] at hk
          have hrfl : e1 = .crashWarm := Option.some.inj hk
          subst hrfl
          exact absurd ho1 (by decide)
      · rw [henv k (by omega)] at hk; cases hk
  have hstart : ∀ i, x.startOf i = 0 := fun i => IdealRun.startOf_eq_zero hcrash i
  have hcand : ∀ c n i, x.CourseCand (fun _ => false) c n i ↔
      (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1)) := by
    intro c n i
    by_cases hi : i < 2
    · interval_cases i
      · constructor
        · rintro ⟨e, he, hctx, -, -, hs⟩
          rw [he0] at he
          have hrfl : e = e0 := Option.some.inj he.symm
          subst hrfl
          refine ⟨?_, ?_, Or.inl rfl⟩
          · rcases hctx with h | h
            · rw [h0ctx] at h; exact h.symm
            · cases h.1
          · rw [hstart 0] at hs; exact hs.symm
        · rintro ⟨rfl, rfl, -⟩
          exact ⟨e0, he0, Or.inl h0ctx, ho0, ht0, hstart 0⟩
      · constructor
        · rintro ⟨e, he, hctx, -, -, hs⟩
          rw [he1] at he
          have hrfl : e = e1 := Option.some.inj he.symm
          subst hrfl
          refine ⟨?_, ?_, Or.inr rfl⟩
          · rcases hctx with h | h
            · rw [h1ctx] at h; exact h.symm
            · cases h.1
          · rw [hstart 1] at hs; exact hs.symm
        · rintro ⟨rfl, rfl, -⟩
          exact ⟨e1, he1, Or.inl h1ctx, ho1, ht1, hstart 1⟩
    · constructor
      · rintro ⟨e, he, -⟩
        rw [henv i (by omega)] at he; cases he
      · rintro ⟨-, -, h⟩
        rcases h with rfl | rfl <;> omega
  have hnoend0 : ∀ shp, e0 ≠ .endCtx 0 shp := by
    obtain ⟨c, b, s, g, o, l, k, p, d, ly, shp, rfl⟩ := halloc
    intro shp heq
    cases heq
  have hnoend1 : ∀ shp, e1 ≠ .endCtx 0 shp := by
    obtain ⟨c, m, ch, r, a, rfl⟩ := hsend
    intro shp heq
    cases heq
  have hinc : ∀ c n i, x.InCourse (fun _ => false) c n i ↔
      (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1)) := by
    intro c n i
    constructor
    · rintro ⟨hcand', -⟩
      exact (hcand c n i).mp hcand'
    · rintro ⟨rfl, rfl, rfl | rfl⟩
      · exact ⟨(hcand 0 0 0).mpr ⟨rfl, rfl, Or.inl rfl⟩,
          fun j _ hj _ => absurd hj (Nat.not_lt_zero j)⟩
      · refine ⟨(hcand 0 0 1).mpr ⟨rfl, rfl, Or.inr rfl⟩, ?_⟩
        intro j shp hj _ hev
        interval_cases j
        · rw [he0] at hev
          exact hnoend0 shp (Option.some.inj hev)
  have hinput : ∀ i, x.InputAt (fun _ => false) i ↔ i = 0 := by
    intro i
    by_cases hi : i < 2
    · interval_cases i
      · constructor
        · intro _
          rfl
        · intro _
          obtain ⟨c, b, s, g, o, l, k, p, d, ly, shp, he0eq⟩ := halloc
          exact Or.inr (Or.inr (Or.inl
            ⟨b, s, g, o, l, k, p, Or.inl ⟨c, d, ly, shp, by rw [he0, he0eq]⟩⟩))
      · constructor
        · intro h
          obtain ⟨c, m, ch, r, a, he1eq⟩ := hsend
          rcases h with ⟨c', m', he⟩ | ⟨c', v, he⟩ |
            ⟨b, s, g, o, l, k, p, ⟨c', d, ly, shp, he⟩ | ⟨c', d, ly, shp, w, he⟩⟩ |
            ⟨c', s, l, k, p, d, ly, ex, o', shp, he⟩ | ⟨c', c'', d, he | he⟩ | ⟨h, e, a', d, he, -⟩ |
            ⟨e, he, ho, -⟩ | ⟨e, j, he, hread, -⟩
          iterate 8 · rw [he1, he1eq] at he; cases he
          · rw [he1, he1eq] at he
            have hrfl : e = .send c m ch r a := Option.some.inj he.symm
            subst hrfl
            cases ho
          · rw [he1, he1eq] at he
            have hrfl : e = .send c m ch r a := Option.some.inj he.symm
            subst hrfl
            simp only [Ev.ReadsFrom] at hread
        · intro h; omega
    · constructor
      · intro h
        rcases h with ⟨c, m, he⟩ | ⟨c, v, he⟩ |
          ⟨b, s, g, o, l, k, p, ⟨c, d, ly, shp, he⟩ | ⟨c, d, ly, shp, w, he⟩⟩ |
          ⟨c, s, l, k, p, d, ly, ex, o, shp, he⟩ | ⟨c, c', d, he | he⟩ | ⟨h, e, a, d, he, -⟩ | ⟨e, he, -, -⟩ |
              ⟨e, j, he, -, -⟩ <;>
          rw [henv i (by omega)] at he <;> cases he
      · intro h; omega
  have hview : ∀ c n vs, x.InputViewIn (fun _ => false) c n vs →
      vs = if c = 0 ∧ n = 0 then [some e0.untimed, none] else [] := by
    intro c n vs hv
    obtain ⟨is, hp, hm, hmap⟩ := hv
    by_cases hc : c = 0 ∧ n = 0
    · have his : is = [0, 1] := by
        apply hp.eq_of_mem_iff (List.pairwise_cons.mpr
          ⟨fun a ha => by simp only [List.mem_singleton] at ha; omega,
            List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil,
              List.Pairwise.nil⟩⟩)
        intro a
        have h1 := hm a
        constructor
        · intro ha
          have ha' := h1.mp ha
          rcases ha'.2 with hinc' | hinput'
          · have ha0 := ((hinc c n a).mp hinc').2.2
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
            exact ha0
          · have ha0 : a = 0 := (hinput a).mp hinput'
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact Or.inl ha0
        · intro ha
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
          apply h1.mpr
          rcases ha with rfl | rfl
          · exact ⟨(hcand c n 0).mpr ⟨hc.1, hc.2, Or.inl rfl⟩,
              Or.inl ((hinc c n 0).mpr ⟨hc.1, hc.2, Or.inl rfl⟩)⟩
          · exact ⟨(hcand c n 1).mpr ⟨hc.1, hc.2, Or.inr rfl⟩,
              Or.inl ((hinc c n 1).mpr ⟨hc.1, hc.2, Or.inr rfl⟩)⟩
      rw [if_pos hc]
      rw [his] at hmap
      rw [← hmap]
      simp only [List.map_cons, List.map_nil]
      rw [if_pos ((hinput 0).mpr rfl),
        if_neg (fun h => absurd ((hinput 1).mp h) (by omega)), he0]
      rfl
    · have his : is = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have ha' := (hm a).mp ha
        rcases ha'.2 with hinc' | hinput'
        · exact hc ⟨((hinc c n a).mp hinc').1, ((hinc c n a).mp hinc').2.1⟩
        · have ha0 : a = 0 := (hinput a).mp hinput'
          subst ha0
          exact hc ⟨((hcand c n 0).mp ha'.1).1, ((hcand c n 0).mp ha'.1).2.1⟩
      rw [if_neg hc]
      rw [his] at hmap
      exact hmap.symm
  exact ⟨hinc, hinput, hview⟩

/-- The two executions: the allocation and the send, at base `0` resp. `100`. -/
def detX : Execution := Execution.ofList [detAllocA, detSend] (fun _ => 0)

/-- The renamed execution. -/
def detY : Execution := Execution.ofList [detAllocB, detSend] (fun _ => 0)

/-- Neither two-event execution is complete: context `0` acted (the allocation) but no
    event ends or forces it out. -/
theorem notComplete_two {e0 e1 : Ev} (h0ctx : e0.ctx = 0) (ho0 : e0.ofHw = false)
    (hne0 : ∀ shp, e0 ≠ .endCtx 0 shp) (hnp0 : ∀ c0 hs shp, e0 ≠ .preempt c0 0 hs shp)
    (hne1 : ∀ shp, e1 ≠ .endCtx 0 shp) (hnp1 : ∀ c0 hs shp, e1 ≠ .preempt c0 0 hs shp) :
    ¬ (Execution.ofList [e0, e1] (fun _ => 0)).Complete (fun _ => false) := by
  intro hcomp
  obtain ⟨i, shp, h⟩ := hcomp 0 rfl ⟨0, e0, rfl, h0ctx, ho0⟩
  have hev0 : (Execution.ofList [e0, e1] (fun _ => 0)).event 0 = some e0 := rfl
  have hev1 : (Execution.ofList [e0, e1] (fun _ => 0)).event 1 = some e1 := rfl
  have henv : ∀ i, 2 ≤ i → (Execution.ofList [e0, e1] (fun _ => 0)).event i = none :=
    fun i hi => List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  by_cases hi : i < 2
  · interval_cases i
    · rcases h with h | ⟨c0, hs, shp', h⟩
      · rw [hev0] at h; exact hne0 shp (Option.some.inj h)
      · rw [hev0] at h; exact hnp0 c0 hs shp' (Option.some.inj h)
    · rcases h with h | ⟨c0, hs, shp', h⟩
      · rw [hev1] at h; exact hne1 shp (Option.some.inj h)
      · rw [hev1] at h; exact hnp1 c0 hs shp' (Option.some.inj h)
  · rw [henv i (by omega)] at h
    rcases h with h | ⟨c0, hs, shp', h⟩ <;> cases h

/-- Neither execution makes a key. -/
theorem det_keys {z : Execution} (hz : z = detX ∨ z = detY) {k k' : Nat → Nat → Nat} {θ : Nat → Nat} :
    KeysAgree z k k' θ := by
  intro i b size g o l p h
  exfalso
  rcases hz with rfl | rfl <;> rcases h with ⟨c, d, ly, shp, h⟩ | ⟨c, d, ly, shp, w, h⟩ <;>
  · match i, h with
    | 0, h => cases h
    | 1, h => cases h
    | n + 2, h => cases h

/-- Satisfiable: the determinism bundle with runs — two executions differing only by the
    allocator renaming `detSwap`, an allocation and a send occurring in them, a non-empty
    course, and `DeterministicRuns` on the two-run set. -/
theorem determinism_satisfiable : ∃ (x y : Execution) (θ : Nat → Nat),
    Function.Injective θ ∧ x ≠ y ∧ y.size = x.size ∧
    (∀ i, y.event i = (x.event i).map (Ev.renamed θ)) ∧ y.domain0 = x.domain0 ∧
    (∃ i c b s g o l k pu d ly shp, x.event i = some (.alloc c b s g o l k pu d ly shp)) ∧
    (∃ i c m ch r a, x.event i = some (.send c m ch r a)) ∧
    (∃ c n es, x.CourseIn (fun _ => false) c n es ∧ es ≠ []) ∧
    ∀ h h', DeterministicRuns (fun _ z => z = x ∨ z = y) (fun _ => false) h h' := by
  obtain ⟨hincX, -, hviewX⟩ := twoEvent_pre (e0 := detAllocA) (e1 := detSend)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨0, 0, 1, 0, 0, 0, .data, 0, 0, fun _ => none, 0, rfl⟩
    ⟨0, ⟨0, 0, 0⟩, 0, false, none, rfl⟩
  obtain ⟨hincY, -, hviewY⟩ := twoEvent_pre (e0 := detAllocB) (e1 := detSend)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨0, 100, 1, 0, 0, 0, .data, 0, 0, fun _ => none, 0, rfl⟩
    ⟨0, ⟨0, 0, 0⟩, 0, false, none, rfl⟩
  have hevX0 : detX.event 0 = some detAllocA := rfl
  have hevX1 : detX.event 1 = some detSend := rfl
  have hevY0 : detY.event 0 = some detAllocB := rfl
  have hevY1 : detY.event 1 = some detSend := rfl
  have henvX : ∀ i, 2 ≤ i → detX.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  have henvY : ∀ i, 2 ≤ i → detY.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  have hcourseX : detX.CourseIn (fun _ => false) 0 0 [detAllocA, detSend] := by
    refine ⟨[0, 1], List.pairwise_cons.mpr
      ⟨fun a ha => by simp only [List.mem_singleton] at ha; omega,
        List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil,
          List.Pairwise.nil⟩⟩, ?_, rfl⟩
    intro i
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    exact ⟨fun h => (hincX 0 0 i).mpr ⟨rfl, rfl, h⟩,
      fun h => ((hincX 0 0 i).mp h).2.2⟩
  have hcourseY : detY.CourseIn (fun _ => false) 0 0 [detAllocB, detSend] := by
    refine ⟨[0, 1], List.pairwise_cons.mpr
      ⟨fun a ha => by simp only [List.mem_singleton] at ha; omega,
        List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil,
          List.Pairwise.nil⟩⟩, ?_, rfl⟩
    intro i
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    exact ⟨fun h => (hincY 0 0 i).mpr ⟨rfl, rfl, h⟩,
      fun h => ((hincY 0 0 i).mp h).2.2⟩
  have hcourseEmpty : ∀ (z : Execution),
      (∀ c n i, z.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1))) →
      ∀ c n es, z.CourseIn (fun _ => false) c n es → ¬ (c = 0 ∧ n = 0) → es = [] := by
    intro z hz c n es hc hne
    obtain ⟨is, -, hm, hmap⟩ := hc
    have his : is = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact hne ⟨((hz c n a).mp ((hm a).mp ha)).1, ((hz c n a).mp ((hm a).mp ha)).2.1⟩
    rw [his] at hmap
    exact List.map_eq_nil_iff.mp hmap.symm
  have hnotcompX : ¬ detX.Complete (fun _ => false) :=
    notComplete_two (by decide) (by decide)
      (fun shp heq => by unfold detAllocA at heq; cases heq)
      (fun c0 hs shp heq => by unfold detAllocA at heq; cases heq)
      (fun shp heq => by unfold detSend at heq; cases heq)
      (fun c0 hs shp heq => by unfold detSend at heq; cases heq)
  have hnotcompY : ¬ detY.Complete (fun _ => false) :=
    notComplete_two (by decide) (by decide)
      (fun shp heq => by unfold detAllocB at heq; cases heq)
      (fun c0 hs shp heq => by unfold detAllocB at heq; cases heq)
      (fun shp heq => by unfold detSend at heq; cases heq)
      (fun c0 hs shp heq => by unfold detSend at heq; cases heq)
  have hdet : ∀ h h', DeterministicRuns (fun _ z => z = detX ∨ z = detY) (fun _ => false) h h' := by
    intro _ _ _ _ a b ha hb n _
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · refine ⟨id, ⟨Function.injective_id, ?_⟩, det_keys (by simp only [true_or, or_true]), ?_⟩
      · intro c vs vs' hv1 hv2
        rw [hviewX c n vs hv1, hviewX c n vs' hv2]
        by_cases hc : c = 0 ∧ n = 0
        · rw [if_pos hc]
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, Option.map_some,
            Option.map_none, detAllocA_untimed, detAllocA_renamed_id, List.append_nil]⟩
        · rw [if_neg hc]
          exact Or.inl ⟨[], List.append_nil _⟩
      · intro c _ es es' hc1 hc2
        have hnoEnd : ¬ (∃ shp, Ev.endCtx c shp ∈ es) ∧ ¬ (∃ shp, Ev.endCtx c shp ∈ es') := by
          by_cases hc : c = 0 ∧ n = 0
          · obtain ⟨rfl, rfl⟩ := hc
            have hes : es = [detAllocA, detSend] := IdealRun.courseIn_unique hc1 hcourseX
            have hes' : es' = [detAllocA, detSend] := IdealRun.courseIn_unique hc2 hcourseX
            rw [hes, hes']
            constructor <;> rintro ⟨shp, hm⟩ <;>
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm <;>
              rcases hm with h | h <;> cases h
          · rw [hcourseEmpty detX hincX c n es hc1 hc, hcourseEmpty detX hincX c n es' hc2 hc]
            constructor <;> rintro ⟨shp, hm⟩ <;> cases hm
        refine ⟨?_, fun hend => absurd hend hnoEnd.1, fun hend => absurd hend hnoEnd.1,
          fun hend => absurd hend hnoEnd.2⟩
        by_cases hc : c = 0 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := hc
          have hes : es = [detAllocA, detSend] := IdealRun.courseIn_unique hc1 hcourseX
          have hes' : es' = [detAllocA, detSend] := IdealRun.courseIn_unique hc2 hcourseX
          rw [hes, hes']
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, detAllocA_renamed_id,
            detSend_renamed, List.append_nil]⟩
        · rw [hcourseEmpty detX hincX c n es hc1 hc,
            hcourseEmpty detX hincX c n es' hc2 hc]
          exact Or.inl ⟨[], rfl⟩
    · refine ⟨detSwap, ⟨Equiv.injective _, ?_⟩, det_keys (by simp only [true_or, or_true]), ?_⟩
      · intro c vs vs' hv1 hv2
        rw [hviewX c n vs hv1, hviewY c n vs' hv2]
        by_cases hc : c = 0 ∧ n = 0
        · rw [if_pos hc, if_pos hc]
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, Option.map_some,
            Option.map_none, detAllocA_untimed, detAllocB_untimed, detAllocA_renamed,
            List.append_nil]⟩
        · rw [if_neg hc, if_neg hc]
          exact Or.inl ⟨[], List.append_nil _⟩
      · intro c _ es es' hc1 hc2
        have hnoEnd : ¬ (∃ shp, Ev.endCtx c shp ∈ es) ∧ ¬ (∃ shp, Ev.endCtx c shp ∈ es') := by
          by_cases hc : c = 0 ∧ n = 0
          · obtain ⟨rfl, rfl⟩ := hc
            have hes : es = [detAllocA, detSend] := IdealRun.courseIn_unique hc1 hcourseX
            have hes' : es' = [detAllocB, detSend] := IdealRun.courseIn_unique hc2 hcourseY
            rw [hes, hes']
            constructor <;> rintro ⟨shp, hm⟩ <;>
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm <;>
              rcases hm with h | h <;> cases h
          · rw [hcourseEmpty detX hincX c n es hc1 hc, hcourseEmpty detY hincY c n es' hc2 hc]
            constructor <;> rintro ⟨shp, hm⟩ <;> cases hm
        refine ⟨?_, fun hend => absurd hend hnoEnd.1, fun hend => absurd hend hnoEnd.1,
          fun hend => absurd hend hnoEnd.2⟩
        by_cases hc : c = 0 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := hc
          have hes : es = [detAllocA, detSend] := IdealRun.courseIn_unique hc1 hcourseX
          have hes' : es' = [detAllocB, detSend] := IdealRun.courseIn_unique hc2 hcourseY
          rw [hes, hes']
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, detAllocA_renamed,
            detSend_renamed, List.append_nil]⟩
        · rw [hcourseEmpty detX hincX c n es hc1 hc,
            hcourseEmpty detY hincY c n es' hc2 hc]
          exact Or.inl ⟨[], rfl⟩
    · refine ⟨detSwap, ⟨Equiv.injective _, ?_⟩, det_keys (by simp only [true_or, or_true]), ?_⟩
      · intro c vs vs' hv1 hv2
        rw [hviewY c n vs hv1, hviewX c n vs' hv2]
        by_cases hc : c = 0 ∧ n = 0
        · rw [if_pos hc, if_pos hc]
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, Option.map_some,
            Option.map_none, detAllocB_untimed, detAllocA_untimed, detAllocB_renamed,
            List.append_nil]⟩
        · rw [if_neg hc, if_neg hc]
          exact Or.inl ⟨[], List.append_nil _⟩
      · intro c _ es es' hc1 hc2
        have hnoEnd : ¬ (∃ shp, Ev.endCtx c shp ∈ es) ∧ ¬ (∃ shp, Ev.endCtx c shp ∈ es') := by
          by_cases hc : c = 0 ∧ n = 0
          · obtain ⟨rfl, rfl⟩ := hc
            have hes : es = [detAllocB, detSend] := IdealRun.courseIn_unique hc1 hcourseY
            have hes' : es' = [detAllocA, detSend] := IdealRun.courseIn_unique hc2 hcourseX
            rw [hes, hes']
            constructor <;> rintro ⟨shp, hm⟩ <;>
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm <;>
              rcases hm with h | h <;> cases h
          · rw [hcourseEmpty detY hincY c n es hc1 hc, hcourseEmpty detX hincX c n es' hc2 hc]
            constructor <;> rintro ⟨shp, hm⟩ <;> cases hm
        refine ⟨?_, fun hend => absurd hend hnoEnd.1, fun hend => absurd hend hnoEnd.1,
          fun hend => absurd hend hnoEnd.2⟩
        by_cases hc : c = 0 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := hc
          have hes : es = [detAllocB, detSend] := IdealRun.courseIn_unique hc1 hcourseY
          have hes' : es' = [detAllocA, detSend] := IdealRun.courseIn_unique hc2 hcourseX
          rw [hes, hes']
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, detAllocB_renamed,
            detSend_renamed, List.append_nil]⟩
        · rw [hcourseEmpty detY hincY c n es hc1 hc,
            hcourseEmpty detX hincX c n es' hc2 hc]
          exact Or.inl ⟨[], rfl⟩
    · refine ⟨id, ⟨Function.injective_id, ?_⟩, det_keys (by simp only [true_or, or_true]), ?_⟩
      · intro c vs vs' hv1 hv2
        rw [hviewY c n vs hv1, hviewY c n vs' hv2]
        by_cases hc : c = 0 ∧ n = 0
        · rw [if_pos hc]
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, Option.map_some,
            Option.map_none, detAllocB_untimed, detAllocB_renamed_id, List.append_nil]⟩
        · rw [if_neg hc]
          exact Or.inl ⟨[], List.append_nil _⟩
      · intro c _ es es' hc1 hc2
        have hnoEnd : ¬ (∃ shp, Ev.endCtx c shp ∈ es) ∧ ¬ (∃ shp, Ev.endCtx c shp ∈ es') := by
          by_cases hc : c = 0 ∧ n = 0
          · obtain ⟨rfl, rfl⟩ := hc
            have hes : es = [detAllocB, detSend] := IdealRun.courseIn_unique hc1 hcourseY
            have hes' : es' = [detAllocB, detSend] := IdealRun.courseIn_unique hc2 hcourseY
            rw [hes, hes']
            constructor <;> rintro ⟨shp, hm⟩ <;>
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm <;>
              rcases hm with h | h <;> cases h
          · rw [hcourseEmpty detY hincY c n es hc1 hc, hcourseEmpty detY hincY c n es' hc2 hc]
            constructor <;> rintro ⟨shp, hm⟩ <;> cases hm
        refine ⟨?_, fun hend => absurd hend hnoEnd.1, fun hend => absurd hend hnoEnd.1,
          fun hend => absurd hend hnoEnd.2⟩
        by_cases hc : c = 0 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := hc
          have hes : es = [detAllocB, detSend] := IdealRun.courseIn_unique hc1 hcourseY
          have hes' : es' = [detAllocB, detSend] := IdealRun.courseIn_unique hc2 hcourseY
          rw [hes, hes']
          exact Or.inl ⟨[], by simp only [List.map_cons, List.map_nil, detAllocB_renamed_id,
            detSend_renamed, List.append_nil]⟩
        · rw [hcourseEmpty detY hincY c n es hc1 hc,
            hcourseEmpty detY hincY c n es' hc2 hc]
          exact Or.inl ⟨[], rfl⟩
  refine ⟨detX, detY, detSwap, Equiv.injective _, fun hxy => by
    have h0 := congrArg (fun z : Execution => z.event 0) hxy
    rw [hevX0, hevY0] at h0
    have h1 := Option.some.inj h0
    unfold detAllocA detAllocB at h1
    injection h1 with _ hb _ _ _ _ _ _ _ _
    omega, rfl, ?_, rfl,
    ⟨0, 0, 0, 1, 0, 0, 0, .data, 0, 0, fun _ => none, 0, rfl⟩,
    ⟨1, 0, ⟨0, 0, 0⟩, 0, false, none, rfl⟩,
    ⟨0, 0, [detAllocA, detSend], hcourseX, List.cons_ne_nil _ _⟩, hdet⟩
  intro i
  by_cases hi : i < 2
  · interval_cases i
    · simp only [hevY0, hevX0, Option.map_some, detAllocA_renamed]
    · simp only [hevY1, hevX1, Option.map_some, detSend_renamed]
  · simp only [henvY i (by omega), henvX i (by omega), Option.map_none]

end Gabbro.Core.Goal
