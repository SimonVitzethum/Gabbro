module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.SchedValid

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Bounds on the generic expectation `expOfG` from pointwise bounds on reached histories
  (assignment K3-W9), and the cast sum of a weight list.
-/

/-- The cast weights of a list sum to the cast total. -/
theorem sum_range_getD (ws : List Nat) :
    ((List.range ws.length).map fun d => ((ws.getD d 0 : Nat) : ℚ)).sum = (ws.sum : ℚ) := by
  induction ws with
  | nil => simp only [List.length_nil, List.range_zero, List.map_nil, List.sum_nil, Nat.cast_zero]
  | cons a rest ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.getD_cons_zero]
      have hmap : ((List.range rest.length).map Nat.succ).map
          (fun d => ((a :: rest).getD d 0 : ℚ)) =
          (List.range rest.length).map (fun d => ((rest.getD d 0 : Nat) : ℚ)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro d _
        simp only [Function.comp_apply, List.getD_cons_succ]
      rw [hmap, ih]
      simp only [List.sum_cons, Nat.cast_add]

/-- Multiplying a list sum by a constant on the right, over ℚ. -/
theorem sum_map_mul_const (l : List ℚ) (c : ℚ) :
    (l.map fun x => x * c).sum = l.sum * c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- Dividing a list sum by a constant, over ℚ. -/
theorem sum_map_div_const (l : List ℚ) (c : ℚ) :
    (l.map fun x => x / c).sum = l.sum / c := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_div]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_div]

/-- Multiplying a range sum by a constant on the right. -/
theorem sum_range_mul_const (f : Nat → ℚ) (c : ℚ) (n : Nat) :
    ((List.range n).map fun d => f d * c).sum = ((List.range n).map f).sum * c := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, zero_mul]
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
        ih]
      simp only [List.map_singleton, List.sum_singleton, add_mul]

/-- Dividing a range sum by a constant. -/
theorem sum_range_div_const (f : Nat → ℚ) (c : ℚ) (n : Nat) :
    ((List.range n).map fun d => f d / c).sum = ((List.range n).map f).sum / c := by
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, zero_div]
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
        ih]
      simp only [List.map_singleton, List.sum_singleton, add_div]

/-- The weighted sum of a constant bound is the bound, when the total weight is positive. -/
theorem weighted_sum_const {ws : List Nat} (hW : (ws.sum : ℚ) ≠ 0) (B : ℚ) :
    ((List.range ws.length).map fun d => ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * B).sum = B := by
  have h1 : (List.range ws.length).map (fun d => ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * B) =
      (List.range ws.length).map (fun d => ((ws.getD d 0 : ℚ) * B) / (ws.sum : ℚ)) := by
    apply List.map_congr_left
    intro d _
    rw [div_mul_eq_mul_div]
  rw [h1, sum_range_div_const, sum_range_mul_const, sum_range_getD]
  exact mul_div_cancel_left₀ B hW

/-- A drawable index of a positive weight. -/
theorem drawable_of_pos {ws : List Nat} {d : Nat} (hd : d < ws.length)
    (hw : 0 < ws.getD d 0) : Ref.Drawable (some ws) d := by
  intro ws' hws
  cases hws
  exact ⟨hd, hw⟩

/-- A weight of a zero-sum list is zero. -/
theorem getD_eq_zero_of_sum_zero {ws : List Nat} (hs : ws.sum = 0) {d : Nat}
    (hd : d < ws.length) : ws.getD d 0 = 0 := by
  induction ws generalizing d with
  | nil =>
      simp only [List.length_nil] at hd
      omega
  | cons a rest ih =>
      simp only [List.sum_cons, Nat.add_eq_zero] at hs
      cases d with
      | zero =>
          simp only [List.getD_cons_zero]
          exact hs.1
      | succ d =>
          simp only [List.getD_cons_succ]
          exact ih hs.2 (by simp only [List.length_cons] at hd; omega)

/-- A list of rationals all of whose entries are zero sums to zero. -/
theorem sum_eq_zero_of_all_zero {l : List ℚ} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.sum_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), add_zero]

/-- Termwise inequality of range sums. -/
theorem sum_le_sum_range {f g : Nat → ℚ} {l : List Nat} (h : ∀ d ∈ l, f d ≤ g d) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, le_refl]
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a List.mem_cons_self)
        (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

/-- `expOfG` is at most a constant bound that holds on every reached history. -/
theorem expOfG_le_const {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ} {B : ℚ} (hB : 0 ≤ B)
    (hf : ∀ h, ReachedG rnd fill A h → f h ≤ B) :
    ∀ n h, ReachedG rnd fill A h → expOfG rnd fill A f n h ≤ B := by
  intro n
  induction n with
  | zero =>
      intro h hh
      exact hf h hh
  | succ n ih =>
      intro h hh
      simp only [expOfG]
      cases hdraw : rnd h (A h) with
      | none =>
          apply ih
          have hs := ReachedG.step 0 (by intro ws' hws; rw [hdraw] at hws; injection hws) hh
          rw [hdraw] at hs
          exact hs
      | some ws =>
          by_cases hW : (ws.sum : ℚ) = 0
          · have hterm : ∀ d ∈ List.range ws.length,
                ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) = 0 := by
              intro d hd
              have hdlt : d < ws.length := List.mem_range.mp hd
              have hd0 : ws.getD d 0 = 0 :=
                getD_eq_zero_of_sum_zero (Nat.cast_eq_zero.mp hW) hdlt
              rw [hd0]
              simp only [Nat.cast_zero, zero_div]
            have hsum0 : ((List.range ws.length).map
                fun d => ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                  expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum = 0 := by
              apply sum_eq_zero_of_all_zero
              intro x hx
              obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
              rw [hterm d hd, zero_mul]
            show ((List.range ws.length).map fun d =>
                ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                  expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum ≤ B
            rw [hsum0]
            exact hB
          · show ((List.range ws.length).map fun d =>
                ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                  expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum ≤ B
            refine le_trans (sum_le_sum_range fun d hd => ?_) (le_of_eq (weighted_sum_const hW B))
            have hdlt : d < ws.length := List.mem_range.mp hd
            by_cases hw0 : ws.getD d 0 = 0
            · have hw0q : (ws.getD d 0 : ℚ) = 0 := by exact_mod_cast hw0
              rw [hw0q]
              simp only [zero_div, zero_mul, le_refl]
            · have hwpos : 0 < ws.getD d 0 := Nat.pos_of_ne_zero hw0
              refine mul_le_mul_of_nonneg_left (ih _ ?_) ?_
              · have hs := ReachedG.step d (by rw [hdraw]; exact drawable_of_pos hdlt hwpos) hh
                rw [hdraw] at hs
                exact hs
              · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `expOfG` is at least a constant bound that holds on every reached history, when every
    draw that can occur has positive total weight. -/
theorem expOfG_ge_const {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ} {B : ℚ}
    (hpos : ∀ h ws, rnd h (A h) = some ws → (0 : ℚ) < (ws.sum : ℚ))
    (hf : ∀ h, ReachedG rnd fill A h → B ≤ f h) :
    ∀ n h, ReachedG rnd fill A h → B ≤ expOfG rnd fill A f n h := by
  intro n
  induction n with
  | zero =>
      intro h hh
      exact hf h hh
  | succ n ih =>
      intro h hh
      simp only [expOfG]
      cases hdraw : rnd h (A h) with
      | none =>
          apply ih
          have hs := ReachedG.step 0 (by intro ws' hws; rw [hdraw] at hws; injection hws) hh
          rw [hdraw] at hs
          exact hs
      | some ws =>
          have hW : (ws.sum : ℚ) ≠ 0 := ne_of_gt (hpos h ws hdraw)
          show B ≤ ((List.range ws.length).map fun d =>
              ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum
          refine le_trans (le_of_eq (weighted_sum_const hW B).symm)
            (sum_le_sum_range fun d hd => ?_)
          have hdlt : d < ws.length := List.mem_range.mp hd
          by_cases hw0 : ws.getD d 0 = 0
          · have hw0q : (ws.getD d 0 : ℚ) = 0 := by exact_mod_cast hw0
            rw [hw0q]
            simp only [zero_div, zero_mul, le_refl]
          · have hwpos : 0 < ws.getD d 0 := Nat.pos_of_ne_zero hw0
            refine mul_le_mul_of_nonneg_left (ih _ ?_) ?_
            · have hs := ReachedG.step d (by rw [hdraw]; exact drawable_of_pos hdlt hwpos) hh
              rw [hdraw] at hs
              exact hs
            · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Gabbro.Core.Goal.M1
