module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286CourseActA
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Trace B of `r286race` (NV:286) as an execution: it is crash-free, no event is an
  input (its loads read from the program store at index `7` or from nothing), its
  course of context `1` has the nine events below, and it is complete.
-/

theorem r286raceActB_event {M : CodeModel} (i : Nat) :
    (r286raceRunXB (M := M)).event i = (r286raceRunEvsB (M := M))[i]? := rfl

theorem r286raceActB_crashFree {M : CodeModel} :
    ∀ (i : Nat) (e : Ev), (r286raceRunEvsB (M := M))[i]? = some e → e ≠ Ev.crash := by
  intro i e hi
  by_cases hlt : i < 38
  · interval_cases i <;> intro hc <;> subst hc <;>
      simp only [r286raceRunEvsB, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq] at hi
  · have hnone : (r286raceRunEvsB (M := M))[i]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceRunEvsB_length]; omega)
    rw [hnone] at hi
    cases hi

theorem r286raceActB_startOf {M : CodeModel} (i : Nat) :
    (r286raceRunXB (M := M)).startOf i = 0 := by
  show (Execution.ofList (r286raceRunEvsB (M := M)) (M.initDom r286race)
    (durableOfText r286race)).startOf i = 0
  rw [r286race_durable_none]
  exact startOf_eq_zero_of_crashFree r286raceActB_crashFree i

theorem r286raceActB_noCrash {M : CodeModel} (i : Nat) :
    (r286raceRunXB (M := M)).event i ≠ some Ev.crash := by
  intro hi
  rw [r286raceActB_event] at hi
  exact r286raceActB_crashFree i Ev.crash hi rfl

/-- No event of trace B is an input. -/
theorem r286raceActB_not_input {M : CodeModel} (i : Nat) :
    ¬ (r286raceRunXB (M := M)).InputAt (M.decl r286race).outside i := by
  by_cases hlt : i < 38
  · interval_cases i <;> intro h <;> simp only [Execution.InputAt] at h <;>
      rcases h with ⟨c, m, hm⟩ | ⟨c, v, hm⟩ |
        ⟨c, b, s, g, o, l, k, p, d, ly, shp, hm⟩ |
        ⟨c, s, l, k, p, d, ly, ex, hm⟩ | ⟨e, hm, ho, hg⟩ | ⟨e, j, hm, hrf, hsrc⟩ <;>
      simp only [r286raceActB_event, r286raceRunEvsB, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hm <;>
      first
        | simp only [r286race_outside, Bool.false_eq_true] at ho
        | (subst hm; simp only [Ev.ReadsFrom, Option.some.injEq, reduceCtorEq] at hrf <;>
           subst hrf <;>
           rcases hsrc with ⟨h', e', a', d', hj, ho⟩ | ⟨l, v, hj⟩ | hlt <;>
             first
               | simp only [r286race_outside, Bool.false_eq_true] at ho
               | simp only [r286raceActB_event, r286raceRunEvsB, List.getElem?_cons_succ,
                   List.getElem?_cons_zero, Option.some.injEq, Ev.access.injEq,
                   Ev.fault.injEq, reduceCtorEq] at hj
               | simp only [r286raceActB_startOf, lt_irrefl] at hlt)
  · have hnone : (r286raceRunXB (M := M)).event i = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceRunEvsB_length]; omega)
    simp only [Execution.InputAt, hnone, reduceCtorEq, not_false_eq_true, not_exists,
      false_and, or_false, exists_false]

/-- The end of context `1` in trace B is at index `35`. -/
theorem r286raceActB_end1 {M : CodeModel} {j shp : Nat}
    (hj : (r286raceRunXB (M := M)).event j = some (.endCtx 1 shp)) : j = 35 := by
  by_cases hlt : j < 38
  · interval_cases j <;>
      simp only [r286raceActB_event, r286raceRunEvsB, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq, Ev.endCtx.injEq, reduceCtorEq,
        eq_self_iff_true, false_and, show ¬ ((0 : Nat) = 1) by omega] at hj <;> rfl
  · have hnone : (r286raceRunXB (M := M)).event j = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceRunEvsB_length]; omega)
    rw [hnone] at hj
    cases hj

/-- The course indices of context `1` in trace B are pairwise increasing. -/
theorem r286raceActB_is_pairwise :
    List.Pairwise (· < ·) [22, 24, 25, 27, 29, 30, 32, 33, 35] := by
  apply List.Pairwise.cons
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · apply List.Pairwise.cons
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    · apply List.Pairwise.cons
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega
      · apply List.Pairwise.cons
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          omega
        · apply List.Pairwise.cons
          · intro a ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            omega
          · apply List.Pairwise.cons
            · intro a ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              omega
            · apply List.Pairwise.cons
              · intro a ha
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                omega
              · apply List.Pairwise.cons
                · intro a ha
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  omega
                · apply List.Pairwise.cons
                  · intro a ha
                    cases ha
                  · exact List.Pairwise.nil

/-- The untimed course of context `1` in trace B (nine events). -/
noncomputable def r286raceActEsB {M : CodeModel} : List Ev :=
  [.tick 1 0 false,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, none, 8, 0, 0⟩ none 0, .tick 1 0 false,
    .tick 1 0 false,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, none, 8, 0, 0⟩ none 0, .tick 1 0 false,
    .send 1 ⟨0, 1 <<< 64, 1⟩ 0 false none, .tick 1 0 false, .endCtx 1 (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab]

/-- The course of context `1` in trace B. -/
theorem r286raceActB_course {M : CodeModel} :
    (r286raceRunXB (M := M)).CourseIn (M.decl r286race).outside 1 0 (r286raceActEsB (M := M)) := by
  refine ⟨[22, 24, 25, 27, 29, 30, 32, 33, 35], r286raceActB_is_pairwise, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨⟨_, rfl, Or.inl rfl, rfl, rfl, r286raceActB_startOf _⟩, ?_⟩ <;>
        intro j shp hj _ hjev <;>
        have h35 := r286raceActB_end1 hjev <;>
        omega
    · intro hIn
      obtain ⟨⟨e, hev, hctx, hof, htim, -⟩, hend⟩ := hIn
      rcases hctx with h1 | ⟨h2, -⟩ <;>
        try simp only [r286race_outside, Bool.false_eq_true] at h2
      by_cases hi38 : i < 38
      · interval_cases i <;>
            simp only [r286raceActB_event, r286raceRunEvsB, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at hev <;> subst hev <;>
            dsimp only [Ev.ctx] at h1 <;>
            first
              | (exfalso; omega)
              | (simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
              | exact (hend 35 _ (by omega) (r286raceActB_startOf 35) rfl).elim
              | simp only [Ev.timing, Bool.true_eq_false] at htim
      · have hnone : (r286raceRunXB (M := M)).event i = none :=
          List.getElem?_eq_none_iff.mpr (by rw [r286raceRunEvsB_length]; omega)
        rw [hnone] at hev
        cases hev
  · simp only [r286raceActB_event, r286raceRunEvsB, r286raceActEsB, List.getElem?_cons_succ,
      List.getElem?_cons_zero, List.map_cons, List.map_nil, Option.map_some, Ev.untimed]

/-- Every event of trace B belongs to context `0` or `1`. -/
theorem r286raceActB_ctx {M : CodeModel} (i : Nat) (e : Ev)
    (hi : (r286raceRunXB (M := M)).event i = some e) :
    e.ctx = 0 ∨ e.ctx = 1 := by
  by_cases hi38 : i < 38
  · interval_cases i <;>
      simp only [r286raceActB_event, r286raceRunEvsB, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hi <;> subst hi <;>
      first
        | exact Or.inl rfl
        | exact Or.inr rfl
  · have hnone : (r286raceRunXB (M := M)).event i = none :=
      List.getElem?_eq_none_iff.mpr (by rw [r286raceRunEvsB_length]; omega)
    rw [hnone] at hi
    cases hi

/-- Trace B is complete. -/
theorem r286raceActB_complete {M : CodeModel} :
    (r286raceRunXB (M := M)).Complete (M.decl r286race).outside := by
  intro c _ hfrom
  obtain ⟨i, e, hi, hctx, _hOfHw⟩ := hfrom
  by_cases hc1 : c = 1
  · subst hc1
    exact ⟨35, (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab, Or.inl (by rw [r286raceActB_event]; simp only [r286raceRunEvsB, List.getElem?_cons_succ, List.getElem?_cons_zero])⟩
  · by_cases hc0 : c = 0
    · subst hc0
      exact ⟨19, (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab, Or.inl (by rw [r286raceActB_event]; simp only [r286raceRunEvsB, List.getElem?_cons_succ, List.getElem?_cons_zero])⟩
    · obtain h01 | h01 := r286raceActB_ctx i e hi
      · exact absurd (h01.symm.trans hctx) (fun h => hc0 h.symm)
      · exact absurd (h01.symm.trans hctx) (fun h => hc1 h.symm)

end Gabbro.Core.Goal.M1.RefNamed
