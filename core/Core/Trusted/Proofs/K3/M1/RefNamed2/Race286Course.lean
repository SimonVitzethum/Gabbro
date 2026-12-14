module

public import Core.Trusted.Proofs.K3.M1.RefNamed2.Race286Abstract
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The literal refutation of `DeterministicRuns` for the race gadget (NV:286): no event of
  either trace is an input, so the input views (all blank) agree under the identity renaming;
  the courses of context `1` have lengths `6` and `4`, both executions are complete and
  crash-free, so the equality the definition demands after renaming — which preserves lengths
  and values — cannot hold. What remains for NV:286 is realising the two traces as `execsA`
  runs of a printed text.
-/

theorem r286raceA_noCrash (i : Nat) : r286raceXA.event i ≠ some Ev.crash := by
  intro hi
  rw [r286raceA_event] at hi
  exact r286raceA_crashFree i Ev.crash hi rfl

theorem r286raceB_noCrash (i : Nat) : r286raceXB.event i ≠ some Ev.crash := by
  intro hi
  rw [r286raceB_event] at hi
  exact r286raceB_crashFree i Ev.crash hi rfl

/-- Every input view of a trace without inputs is blank. -/
theorem inputView_replicate {x : Execution} {outside : Ctx → Bool}
    (hni : ∀ i, ¬ x.InputAt outside i) (c n : Nat) (vs : List (Option Ev))
    (h : x.InputViewIn outside c n vs) :
    ∃ k, vs = List.replicate k none := by
  obtain ⟨is, -, -, hmap⟩ := h
  refine ⟨is.length, ?_⟩
  rw [← hmap]
  exact map_none_replicate is _ (fun i _ => if_neg (hni i))

/-- The renamed blank view is blank. -/
theorem map_replicate_none (θ : Nat → Nat) (k : Nat) :
    (List.replicate k (none : Option Ev)).map (Option.map (Ev.renamed θ)) =
      List.replicate k none := by
  simp only [List.map_replicate, Option.map_none]

theorem replicate_prefix {k k' : Nat} (h : k ≤ k') :
    (List.replicate k (none : Option Ev)) <+: List.replicate k' none := by
  refine ⟨List.replicate (k' - k) none, ?_⟩
  rw [List.replicate_append_replicate, Nat.add_sub_cancel' h]

/-- The two race traces agree on their (empty) inputs under the identity renaming. -/
theorem r286race_inputsAgree :
    InputsAgree r286raceOutside r286raceXA r286raceXB 0 id := by
  refine ⟨Function.injective_id, ?_⟩
  intro c vs vs' hv hv'
  obtain ⟨k, rfl⟩ := inputView_replicate r286raceA_not_input c 0 vs hv
  obtain ⟨k', rfl⟩ := inputView_replicate r286raceB_not_input c 0 vs' hv'
  rw [map_replicate_none]
  rcases le_total k k' with h | h
  · exact Or.inl (replicate_prefix h)
  · exact Or.inr (replicate_prefix h)

/-- The course indices of context `1` in trace A are pairwise increasing. -/
theorem r286raceA_is_pairwise : List.Pairwise (· < ·) [2, 3, 4, 5, 6, 7] := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      List.Pairwise.nil))))) <;> intro a ha <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega

/-- The course indices of context `1` in trace B are pairwise increasing. -/
theorem r286raceB_is_pairwise : List.Pairwise (· < ·) [6, 7, 8, 9] := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil))) <;> intro a ha <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega

/-- The untimed course of context `1` in trace A. -/
def r286raceEsA : List Ev :=
  [r286raceLoad 1 0 none, .spawn 1 1 0, r286raceStore 1 1, r286raceLoad 1 1 none,
    r286raceSend 1, .endCtx 1]

/-- The untimed course of context `1` in trace B. -/
def r286raceEsB : List Ev :=
  [r286raceLoad 1 1 none, r286raceLoad 1 1 none, r286raceSend 1, .endCtx 1]

/-- The course of context `1` in trace A (six events). -/
theorem r286raceA_course : r286raceXA.CourseIn r286raceOutside 1 0 r286raceEsA := by
  refine ⟨[2, 3, 4, 5, 6, 7], r286raceA_is_pairwise, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨⟨_, rfl, Or.inl rfl, rfl, rfl, r286raceA_startOf _⟩, ?_⟩
      · intro j hj _ hjev
        have hj12 : j < 12 := by omega
        interval_cases j <;>
          simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 12 := by omega
        interval_cases j <;>
          simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 12 := by omega
        interval_cases j <;>
          simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 12 := by omega
        interval_cases j <;>
          simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 12 := by omega
        interval_cases j <;>
          simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 12 := by omega
        interval_cases j <;>
          simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
    · intro hIn
      obtain ⟨⟨e, hev, hctx, -, -, -⟩, -⟩ := hIn
      rcases hctx with h1 | ⟨h2, -⟩ <;>
        try simp only [r286raceOutside, Bool.false_eq_true] at h2
      by_cases hi12 : i < 12
      · interval_cases i <;>
            simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
              r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hev <;> subst hev <;>
            dsimp only [Ev.ctx] at h1 <;>
            first
              | (exfalso; omega)
              | (simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
      · have hnone : r286raceEvsA[i]? = none :=
            List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsA_length]; omega)
        rw [r286raceA_event, hnone] at hev
        cases hev
  · simp only [r286raceA_event, r286raceEvsA, r286raceEsA, r286raceLoad, r286raceStore,
      r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.map_cons, List.map_nil, Option.map_some, Ev.untimed]

/-- The course of context `1` in trace B (four events). -/
theorem r286raceB_course : r286raceXB.CourseIn r286raceOutside 1 0 r286raceEsB := by
  refine ⟨[6, 7, 8, 9], r286raceB_is_pairwise, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        refine ⟨⟨_, rfl, Or.inl rfl, rfl, rfl, r286raceB_startOf _⟩, ?_⟩
      · intro j hj _ hjev
        have hj12 : j < 10 := by omega
        interval_cases j <;>
          simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 10 := by omega
        interval_cases j <;>
          simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 10 := by omega
        interval_cases j <;>
          simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
      · intro j hj _ hjev
        have hj12 : j < 10 := by omega
        interval_cases j <;>
          simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
            r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq] at hjev <;> omega
    · intro hIn
      obtain ⟨⟨e, hev, hctx, -, -, -⟩, -⟩ := hIn
      rcases hctx with h1 | ⟨h2, -⟩ <;>
        try simp only [r286raceOutside, Bool.false_eq_true] at h2
      by_cases hi10 : i < 10
      · interval_cases i <;>
            simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
              r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hev <;> subst hev <;>
            dsimp only [Ev.ctx] at h1 <;>
            first
              | (exfalso; omega)
              | (simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
      · have hnone : r286raceEvsB[i]? = none :=
            List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsB_length]; omega)
        rw [r286raceB_event, hnone] at hev
        cases hev
  · simp only [r286raceB_event, r286raceEvsB, r286raceEsB, r286raceLoad, r286raceStore,
      r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.map_cons, List.map_nil, Option.map_some, Ev.untimed]

/-- Every event of trace A belongs to context `0` or `1`. -/
theorem r286raceA_ctx (i : Nat) (e : Ev) (hi : r286raceXA.event i = some e) :
    e.ctx = 0 ∨ e.ctx = 1 := by
  by_cases hi12 : i < 12
  · interval_cases i <;>
      simp only [r286raceA_event, r286raceEvsA, r286raceLoad, r286raceStore,
        r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hi <;> subst hi <;>
      first
        | exact Or.inl rfl
        | exact Or.inr rfl
  · have hnone : r286raceEvsA[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsA_length]; omega)
    rw [r286raceA_event, hnone] at hi
    cases hi

/-- Every event of trace B belongs to context `0` or `1`. -/
theorem r286raceB_ctx (i : Nat) (e : Ev) (hi : r286raceXB.event i = some e) :
    e.ctx = 0 ∨ e.ctx = 1 := by
  by_cases hi10 : i < 10
  · interval_cases i <;>
      simp only [r286raceB_event, r286raceEvsB, r286raceLoad, r286raceStore,
        r286raceSend, r286raceH, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hi <;> subst hi <;>
      first
        | exact Or.inl rfl
        | exact Or.inr rfl
  · have hnone : r286raceEvsB[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceEvsB_length]; omega)
    rw [r286raceB_event, hnone] at hi
    cases hi

/-- Trace A is complete: contexts `0` and `1` end, no other context acts. -/
theorem r286raceA_complete : r286raceXA.Complete r286raceOutside := by
  intro c _ hfrom
  obtain ⟨i, e, hi, hctx, _hOfHw⟩ := hfrom
  by_cases hc1 : c = 1
  · subst hc1
    exact ⟨7, Or.inl rfl⟩
  · by_cases hc0 : c = 0
    · subst hc0
      exact ⟨11, Or.inl rfl⟩
    · obtain h01 | h01 := r286raceA_ctx i e hi
      · exact absurd (h01.symm.trans hctx) (fun h => hc0 h.symm)
      · exact absurd (h01.symm.trans hctx) (fun h => hc1 h.symm)

/-- Trace B is complete. -/
theorem r286raceB_complete : r286raceXB.Complete r286raceOutside := by
  intro c _ hfrom
  obtain ⟨i, e, hi, hctx, _hOfHw⟩ := hfrom
  by_cases hc1 : c = 1
  · subst hc1
    exact ⟨9, Or.inl rfl⟩
  · by_cases hc0 : c = 0
    · subst hc0
      exact ⟨5, Or.inl rfl⟩
    · obtain h01 | h01 := r286raceB_ctx i e hi
      · exact absurd (h01.symm.trans hctx) (fun h => hc0 h.symm)
      · exact absurd (h01.symm.trans hctx) (fun h => hc1 h.symm)

/-- The two race traces refute determinism: the courses of context `1` differ in length
    while both traces are complete and crash-free and their inputs agree. -/
theorem r286race_not_det :
    ¬ DeterministicRuns (fun x => x = r286raceXA ∨ x = r286raceXB) r286raceOutside := by
  intro hdet
  obtain ⟨_θ, _hagree, hcourse⟩ := hdet r286raceXA r286raceXB (Or.inl rfl) (Or.inr rfl) 0
    ⟨id, r286race_inputsAgree⟩
  have heq := (hcourse 1 r286raceEsA r286raceEsB r286raceA_course r286raceB_course).2
    r286raceA_complete r286raceB_complete r286raceA_noCrash r286raceB_noCrash
  have hlen := congrArg List.length heq
  simp only [List.length_map, r286raceEsA, r286raceEsB, List.length_cons, List.length_nil] at hlen
  omega

end Gabbro.Core.Goal.M1.RefNamed
