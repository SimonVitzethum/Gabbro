module

public import Core.Trusted.Axiomatic.ProbB
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Generic bounds for the expectation over machine B (assignment K3-W8): the expectation
  of a function bounded on every reached chain is bounded by the same constant, and a
  nonnegative function has nonnegative expectation. The proofs are inductions on the
  depth over `expOfG`, the recursion of `Runs/Draws.lean`; the draw case averages over
  the weights, whose drawn values are exactly the drawable ones.
-/

/-- The weights below the length of a list sum to the list's sum. -/
theorem sum_range_getD_nat (ws : List Nat) :
    ((List.range ws.length).map fun d => ws.getD d 0).sum = ws.sum := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    have hlen : (a :: ws).length = ws.length + 1 := rfl
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    show a + ((List.range ws.length).map fun d => ws.getD d 0).sum = (a :: ws).sum
    rw [ih]
    rfl

/-- A list map of zeros sums to zero. -/
theorem sum_map_eq_zero_aux {α : Type} (l : List α) (f : α → ℚ)
    (hf : ∀ d ∈ l, f d = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, hf a (List.mem_cons_self),
      ih (fun d hd => hf d (List.mem_cons_of_mem _ hd)), add_zero]

/-- A list map of nonnegative values is nonnegative. -/
theorem sum_map_nonneg_aux {α : Type} (l : List α) (f : α → ℚ)
    (hf : ∀ d ∈ l, 0 ≤ f d) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, le_refl]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (List.mem_cons_self))
      (ih (fun d hd => hf d (List.mem_cons_of_mem _ hd)))

/-- A natural list map summing to zero is pointwise zero. -/
theorem sum_map_eq_zero_imp_nat {α : Type} (l : List α) (f : α → Nat)
    (hf : (l.map f).sum = 0) : ∀ d ∈ l, f d = 0 := by
  induction l with
  | nil =>
    intro d hd
    cases hd
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero] at hf
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hf.1
    · exact ih hf.2 d hd

/-- Division distributes over a list sum. -/
theorem sum_map_div_aux {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map fun d => f d / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_div]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_div]

/-- A constant factor distributes over a list sum. -/
theorem sum_map_mul_right_aux {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map fun d => f d * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- The weights of a draw sum to one, scaled by any constant. -/
theorem sum_weighted_eq {ws : List Nat} (hsum : (ws.sum : ℚ) ≠ 0) (B : ℚ) :
    ((List.range ws.length).map fun d =>
      ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * B).sum = B := by
  have h1 : ((List.range ws.length).map fun d =>
      ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * B) =
      (List.range ws.length).map fun d => ((ws.getD d 0 : ℚ) * B) / (ws.sum : ℚ) := by
    congr 1
    funext d
    rw [div_mul_eq_mul_div]
  rw [h1, sum_map_div_aux, sum_map_mul_right_aux]
  have h3 : ((List.range ws.length).map fun d => (ws.getD d 0 : ℚ)).sum =
      (ws.sum : ℚ) := by
    have hnat := sum_range_getD_nat ws
    have hcast : ((List.range ws.length).map fun d => (ws.getD d 0 : ℚ)).sum =
        (((List.range ws.length).map fun d => ws.getD d 0).sum : ℚ) := by
      induction (List.range ws.length) with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    rw [hcast, hnat]
  rw [h3, mul_comm (ws.sum : ℚ) B, mul_div_assoc, div_self hsum, mul_one]

/-- The average of values bounded by `B` over positive weights is at most `B`. -/
theorem sum_weighted_le {ws : List Nat} (hsum : 0 < ws.sum) {B : ℚ}
    {g : Nat → ℚ} (hg : ∀ d, d < ws.length → 0 < ws.getD d 0 → g d ≤ B) :
    ((List.range ws.length).map fun d =>
      ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * g d).sum ≤ B := by
  have hterm : ∀ d ∈ List.range ws.length,
      ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * g d ≤
        ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * B := by
    intro d hd
    have hdlen : d < ws.length := List.mem_range.mp hd
    by_cases hw : 0 < ws.getD d 0
    · apply mul_le_mul_of_nonneg_left (hg d hdlen hw)
      positivity
    · have h0 : ws.getD d 0 = 0 := by omega
      simp only [h0, Nat.cast_zero, zero_div, zero_mul, le_refl]
  have hle := List.sum_le_sum hterm
  have hsumq : (ws.sum : ℚ) ≠ 0 := by positivity
  rw [sum_weighted_eq hsumq B] at hle
  exact hle

/-- A drawable draw of the weights `ws`, for the reached-chain step of `ReachedG`. -/
theorem drawable_some {ws : List Nat} {d : Nat} (hd : d < ws.length)
    (hw : 0 < ws.getD d 0) : Drawable (some ws) d :=
  fun _ h => by
    cases h
    exact ⟨hd, hw⟩

/-- No value fails to be drawable when nothing is drawn. -/
theorem drawable_none (d : Nat) : Drawable (none : Option (List Nat)) d :=
  fun _ h => by cases h

/-- The expectation over reached chains is bounded by any bound on the function over
    reached chains, when the bound is nonnegative (the zero-weight case). -/
theorem expOfG_le_of_reached {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ} {B : ℚ}
    (hB : 0 ≤ B) (hf : ∀ h, ReachedG rnd fill A h → f h ≤ B) :
    ∀ (n : Nat) (h : List X), ReachedG rnd fill A h →
      expOfG rnd fill A f n h ≤ B := by
  intro n
  induction n with
  | zero =>
    intro h hr
    simp only [expOfG]
    exact hf h hr
  | succ n ih =>
    intro h hr
    have hstep : ∀ d, Drawable (rnd h (A h)) d →
        expOfG rnd fill A f n (h ++ [match rnd h (A h) with
          | some _ => fill h (A h) d
          | none => A h]) ≤ B :=
      fun d hd => ih _ (ReachedG.step d hd hr)
    cases hrnd : rnd h (A h) with
    | none =>
      have h1 : expOfG rnd fill A f (n + 1) h =
          expOfG rnd fill A f n (h ++ [A h]) := by
        simp only [expOfG, hrnd]
      rw [h1]
      have h2 := hstep 0 (by rw [hrnd]; exact drawable_none 0)
      simp only [hrnd] at h2
      exact h2
    | some ws =>
      have h1 : expOfG rnd fill A f (n + 1) h =
          ((List.range ws.length).map fun d =>
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
              expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum := by
        simp only [expOfG, hrnd]
      rw [h1]
      by_cases hsum : 0 < ws.sum
      · apply sum_weighted_le hsum
        intro d hdlen hwpos
        have hd : Drawable (some ws) d := drawable_some hdlen hwpos
        have h2 := hstep d (by rw [hrnd]; exact hd)
        simp only [hrnd] at h2
        exact h2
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
        exact hB

/-- The expectation of a nonnegative function over reached chains is nonnegative. -/
theorem expOfG_nonneg_of_reached {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ}
    (hf : ∀ h, ReachedG rnd fill A h → 0 ≤ f h) :
    ∀ (n : Nat) (h : List X), ReachedG rnd fill A h →
      0 ≤ expOfG rnd fill A f n h := by
  intro n
  induction n with
  | zero =>
    intro h hr
    simp only [expOfG]
    exact hf h hr
  | succ n ih =>
    intro h hr
    have hstep : ∀ d, Drawable (rnd h (A h)) d →
        0 ≤ expOfG rnd fill A f n (h ++ [match rnd h (A h) with
          | some _ => fill h (A h) d
          | none => A h]) :=
      fun d hd => ih _ (ReachedG.step d hd hr)
    cases hrnd : rnd h (A h) with
    | none =>
      have h1 : expOfG rnd fill A f (n + 1) h =
          expOfG rnd fill A f n (h ++ [A h]) := by
        simp only [expOfG, hrnd]
      rw [h1]
      have h2 := hstep 0 (by rw [hrnd]; exact drawable_none 0)
      simp only [hrnd] at h2
      exact h2
    | some ws =>
      have h1 : expOfG rnd fill A f (n + 1) h =
          ((List.range ws.length).map fun d =>
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
              expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum := by
        simp only [expOfG, hrnd]
      rw [h1]
      apply sum_map_nonneg_aux
      intro d hd
      have hdlen : d < ws.length := List.mem_range.mp hd
      by_cases hw : 0 < ws.getD d 0
      · have hd2 : Drawable (rnd h (A h)) d := by
          rw [hrnd]
          exact drawable_some hdlen hw
        have h2 := hstep d hd2
        simp only [hrnd] at h2
        apply mul_nonneg _ h2
        positivity
      · have h0 : ws.getD d 0 = 0 := by omega
        simp only [h0, Nat.cast_zero, zero_div, zero_mul, le_refl]

/-- The expectation over B is bounded by any bound on the function over reached
    chains (`expB` form). -/
theorem expB_le_of_reached {decl : Decl} {dom0 : Ctx → Nat} {A : AdversaryB}
    {f : List Execution → ℚ} {B : ℚ} (hB : 0 ≤ B)
    (hf : ∀ h, ReachedBF true decl dom0 A h → f h ≤ B) (n : Nat) :
    expB decl dom0 A f n ≤ B :=
  expOfG_le_of_reached (rnd := rndB decl dom0) (fill := fillB dom0)
    (A := A) (f := f) hB hf n [] ReachedG.nil

/-- The probability over B of a predicate that holds on no reached chain is zero. -/
theorem probB_eq_zero_of_reached {decl : Decl} {dom0 : Ctx → Nat} {A : AdversaryB}
    {P : List Execution → Prop}
    (hP : ∀ h, ReachedBF true decl dom0 A h → ¬ P h) (n : Nat) :
    probB decl dom0 A P n = 0 := by
  classical
  have hle : probB decl dom0 A P n ≤ 0 := by
    unfold probB
    apply expB_le_of_reached (B := 0) le_rfl
    intro h hr
    by_cases hh : P h
    · exact absurd hh (hP h hr)
    · simp only [hh, ↓reduceIte, le_refl]
  have hnn : 0 ≤ probB decl dom0 A P n := by
    unfold probB
    have h := expOfG_nonneg_of_reached (rnd := rndB decl dom0) (fill := fillB dom0)
      (A := A) (f := fun h => if P h then (1 : ℚ) else 0)
      (fun h _ => by by_cases hh : P h <;> simp only [hh, ↓reduceIte]
        <;> positivity) n [] ReachedG.nil
    exact h
  exact le_antisymm hle hnn

end Gabbro.Core.Goal.M1.ProbB
