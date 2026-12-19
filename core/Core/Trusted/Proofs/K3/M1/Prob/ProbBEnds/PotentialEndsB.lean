module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.ProgressEndsB
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Draws
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  A generic supermartingale bound for the expectation over B (assignment K3-W8,
  continuation r4), and the potential of `p_ends`: the expectation of `f` is at
  most the potential `Φ` of the reached chain when `f` is pointwise below `Φ` and
  `Φ` does not increase in expectation at any reached step (no draw, or averaged
  over a draw). The potential of an execution of `p_ends` is `0` once context `0`
  has ended, `1` once a nonzero answer to question `0` stands in it (the loop),
  `0` once an answer to question `0` with payload `0` stands in it (the stop),
  and `1/2` before any answer to question `0`: a fair first draw averages the
  last two to the potential. The same potential lemma serves any adversary of B;
  the `p_term` termination bound is the degenerate case of a potential that is
  `0` on every reached chain.
-/

/-- The expectation of a function below a supermartingale potential is below the
    potential. -/
theorem expOfG_le_of_potential {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f Φ : List X → ℚ}
    (hΦnn : ∀ h, ReachedG rnd fill A h → 0 ≤ Φ h)
    (h0 : ∀ h, ReachedG rnd fill A h → f h ≤ Φ h)
    (hstep : ∀ h, ReachedG rnd fill A h →
      (rnd h (A h) = none → Φ (h ++ [A h]) ≤ Φ h) ∧
      (∀ ws, rnd h (A h) = some ws →
        ((List.range ws.length).map fun d =>
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * Φ (h ++ [fill h (A h) d])).sum ≤ Φ h)) :
    ∀ (n : Nat) (h : List X), ReachedG rnd fill A h → expOfG rnd fill A f n h ≤ Φ h := by
  intro n
  induction n with
  | zero =>
    intro h hr
    simp only [expOfG]
    exact h0 h hr
  | succ n ih =>
    intro h hr
    obtain ⟨hstepNone, hstepSome⟩ := hstep h hr
    cases hrnd : rnd h (A h) with
    | none =>
      have h1 : expOfG rnd fill A f (n + 1) h =
          expOfG rnd fill A f n (h ++ [A h]) := by
        simp only [expOfG, hrnd]
      rw [h1]
      have h2 := ih _ (ReachedG.step 0 (by rw [hrnd]; exact drawable_none 0) hr)
      simp only [hrnd] at h2
      exact h2.trans (hstepNone hrnd)
    | some ws =>
      have h1 : expOfG rnd fill A f (n + 1) h =
          ((List.range ws.length).map fun d =>
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
              expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum := by
        simp only [expOfG, hrnd]
      rw [h1]
      by_cases hsum : 0 < ws.sum
      · refine (List.sum_le_sum ?_).trans (hstepSome ws hrnd)
        intro d hd
        have hdlen : d < ws.length := List.mem_range.mp hd
        by_cases hwpos : 0 < ws.getD d 0
        · have hd2 : Drawable (rnd h (A h)) d := by
            rw [hrnd]
            exact drawable_some hdlen hwpos
          have h2 := ih _ (ReachedG.step d hd2 hr)
          simp only [hrnd] at h2
          apply mul_le_mul_of_nonneg_left h2
          positivity
        · have h0w : ws.getD d 0 = 0 := by omega
          simp only [h0w, Nat.cast_zero, zero_div, zero_mul, le_refl]
      · have hall : ∀ d ∈ List.range ws.length, ws.getD d 0 = 0 := by
          have hsum0 : ((List.range ws.length).map fun d => ws.getD d 0).sum = 0 := by
            rw [sum_range_getD_nat]
            omega
          exact sum_map_eq_zero_imp_nat _ _ hsum0
        have hzero : ∀ d ∈ List.range ws.length,
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
              expOfG rnd fill A f n (h ++ [fill h (A h) d]) = 0 := by
          intro d hd
          simp only [hall d hd, Nat.cast_zero, zero_div, zero_mul]
        rw [sum_map_eq_zero_aux _ _ hzero]
        exact hΦnn h hr

open Classical in
/-- The potential of an execution of `p_ends`. -/
noncomputable def endsVal (x : Execution) : ℚ :=
  if ∃ i shp, x.event i = some (.endCtx 0 shp) then 0
  else if endsBadRecv x then 1
  else if ∃ j m, x.event j = some (.recv 0 m) ∧ m.qid = 0 then 0
  else 1 / 2

theorem endsVal_of_ended {x : Execution} (h : ∃ i shp, x.event i = some (.endCtx 0 shp)) :
    endsVal x = 0 := by
  classical
  unfold endsVal
  rw [if_pos h]

theorem endsVal_of_bad {x : Execution} (h1 : ¬ ∃ i shp, x.event i = some (.endCtx 0 shp))
    (h2 : endsBadRecv x) : endsVal x = 1 := by
  classical
  unfold endsVal
  rw [if_neg h1, if_pos h2]

theorem endsVal_of_recv0 {x : Execution} (h1 : ¬ ∃ i shp, x.event i = some (.endCtx 0 shp))
    (h2 : ¬ endsBadRecv x) (h3 : ∃ j m, x.event j = some (.recv 0 m) ∧ m.qid = 0) :
    endsVal x = 0 := by
  classical
  unfold endsVal
  rw [if_neg h1, if_neg h2, if_pos h3]

theorem endsVal_of_none {x : Execution} (h1 : ¬ ∃ i shp, x.event i = some (.endCtx 0 shp))
    (h2 : ¬ endsBadRecv x) (h3 : ¬ ∃ j m, x.event j = some (.recv 0 m) ∧ m.qid = 0) :
    endsVal x = 1 / 2 := by
  classical
  unfold endsVal
  rw [if_neg h1, if_neg h2, if_neg h3]

theorem endsVal_nonneg (x : Execution) : 0 ≤ endsVal x := by
  by_cases h1 : ∃ i shp, x.event i = some (.endCtx 0 shp)
  · rw [endsVal_of_ended h1]
  · by_cases h2 : endsBadRecv x
    · rw [endsVal_of_bad h1 h2]; norm_num
    · by_cases h3 : ∃ j m, x.event j = some (.recv 0 m) ∧ m.qid = 0
      · rw [endsVal_of_recv0 h1 h2 h3]
      · rw [endsVal_of_none h1 h2 h3]; norm_num

theorem endsVal_le_one (x : Execution) : endsVal x ≤ 1 := by
  by_cases h1 : ∃ i shp, x.event i = some (.endCtx 0 shp)
  · rw [endsVal_of_ended h1]; norm_num
  · by_cases h2 : endsBadRecv x
    · rw [endsVal_of_bad h1 h2]
    · by_cases h3 : ∃ j m, x.event j = some (.recv 0 m) ∧ m.qid = 0
      · rw [endsVal_of_recv0 h1 h2 h3]; norm_num
      · rw [endsVal_of_none h1 h2 h3]
        rw [one_div]
        exact inv_le_one_of_one_le₀ (one_le_two : (1 : ℚ) ≤ 2)

/-- A member of a takeWhile satisfies the predicate. -/
theorem pos_of_mem_takeWhile_ends {α : Type} {p : α → Bool} {a : α} {l : List α}
    (h : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    by_cases hx : p x
    · simp only [List.takeWhile_cons_of_pos hx, List.mem_cons] at h
      rcases h with rfl | h
      · exact hx
      · exact ih h
    · simp only [List.takeWhile_cons_of_neg hx, List.not_mem_nil] at h

/-- A list whose elements all satisfy a predicate is its own takeWhile. -/
theorem takeWhile_eq_self_ends {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.takeWhile_cons_of_pos (h x List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- The length of a takeWhile is at most the length of the list. -/
theorem length_takeWhile_le_ends {α : Type} {p : α → Bool} (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    by_cases hx : p x
    · simp only [List.takeWhile_cons_of_pos hx, List.length_cons]
      exact Nat.succ_le_succ ih
    · simp only [List.takeWhile_cons_of_neg hx, List.length_nil]
      exact Nat.zero_le _

/-- Appending an execution to a chain: either the part before the first crash or
    fault is unchanged, or the whole chain was crash- and fault-free and the new
    execution is good, so the whole appended chain is. -/
theorem beforeHwB_append_cases :
    ∀ (h : List Execution) (z : Execution),
      beforeHwB (h ++ [z]) = beforeHwB h ∨
        (beforeHwB h = h ∧ beforeHwB (h ++ [z]) = h ++ [z]) := by
  intro h
  induction h with
  | nil =>
    intro z
    by_cases hz : decide (∀ i, z.event i ≠ some .crash ∧
        ∀ l v, z.event i ≠ some (.fault l v)) = true
    · refine Or.inr ⟨rfl, ?_⟩
      simp only [beforeHwB, List.takeWhile_cons, hz, Bool.false_eq_true, ↓reduceIte, List.takeWhile_nil,
        List.nil_append]
    · refine Or.inl ?_
      simp only [beforeHwB, List.takeWhile_cons, hz, Bool.false_eq_true, ↓reduceIte, List.takeWhile_nil,
        List.nil_append, List.takeWhile_nil]
  | cons a h ih =>
    intro z
    by_cases ha : decide (∀ i, a.event i ≠ some .crash ∧
        ∀ l v, a.event i ≠ some (.fault l v)) = true
    · have hpre1 : beforeHwB (a :: h) = a :: beforeHwB h := by
        simp only [beforeHwB, List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte]
      have hpre2 : beforeHwB ((a :: h) ++ [z]) = a :: beforeHwB (h ++ [z]) := by
        simp only [List.cons_append, beforeHwB, List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte]
      rcases ih z with h1 | ⟨h1, h2⟩
      · exact Or.inl (by rw [hpre1, hpre2, h1])
      · refine Or.inr ⟨?_, ?_⟩
        · rw [hpre1, h1]
        · rw [hpre2, h2]
          rfl
    · refine Or.inl ?_
      simp only [List.cons_append, beforeHwB, List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte]

end Gabbro.Core.Goal.M1.ProbB
