module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.ExpLemmas

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Positivity of a generic expectation along one draw path (assignment K3-W9): if a value
  `f` is nonnegative on every reached history, every draw has positive total weight, and
  one path of draws (with the choice at each step) reaches a history with `f` positive,
  then the expectation over the remaining steps is positive. The path is the iterated
  filled history: at a drawn step the fill with the path's draw, at an undrawn step the
  adversary's own choice.
-/

/-- The history of iterated filled picks along the draws `ds`. -/
def fillPath {X : Type} (rnd : List X → X → Option (List Nat))
    (fill : List X → X → Nat → X) (A : List X → X) (ds : Nat → Nat) : Nat → List X
  | 0 => []
  | k + 1 => fillPath rnd fill A ds k ++
      [match rnd (fillPath rnd fill A ds k) (A (fillPath rnd fill A ds k)) with
       | some _ => fill (fillPath rnd fill A ds k) (A (fillPath rnd fill A ds k)) (ds k)
       | none => A (fillPath rnd fill A ds k)]

theorem fillPath_zero {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {ds : Nat → Nat} :
    fillPath rnd fill A ds 0 = [] := rfl

theorem fillPath_succ {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {ds : Nat → Nat} (k : Nat) :
    fillPath rnd fill A ds (k + 1) = fillPath rnd fill A ds k ++
      [match rnd (fillPath rnd fill A ds k) (A (fillPath rnd fill A ds k)) with
       | some _ => fill (fillPath rnd fill A ds k) (A (fillPath rnd fill A ds k)) (ds k)
       | none => A (fillPath rnd fill A ds k)] := rfl

theorem fillPath_length {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {ds : Nat → Nat} :
    ∀ k, (fillPath rnd fill A ds k).length = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [fillPath_succ, List.length_append, ih]
      simp only [List.length_singleton]

theorem fillPath_reached {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {ds : Nat → Nat} :
    ∀ k, (∀ j, j < k → Ref.Drawable (rnd (fillPath rnd fill A ds j)
      (A (fillPath rnd fill A ds j))) (ds j)) →
      ReachedG rnd fill A (fillPath rnd fill A ds k) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [fillPath_zero]
      exact ReachedG.nil
  | succ k ih =>
      intro hd
      have hstep := ReachedG.step (ds k) (hd k (Nat.lt_succ_self k))
        (ih (fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self k))))
      rw [fillPath_succ]
      exact hstep

/-- A sum of nonnegative rationals is nonnegative. -/
theorem list_sum_nonneg {l : List ℚ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp only [List.sum_nil, le_refl]
  | cons x xs ih =>
      simp only [List.sum_cons]
      exact add_nonneg (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- One term of a sum of nonnegative rationals does not exceed the sum. -/
theorem single_le_sum_map {l : List Nat} {g : Nat → ℚ}
    (hg : ∀ x ∈ l.map g, 0 ≤ x) {a : Nat} (ha : a ∈ l) :
    g a ≤ (l.map g).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_add_of_nonneg_right
          (list_sum_nonneg (fun y hy => hg y (List.mem_cons_of_mem (g a) hy)))
      · exact le_trans
          (ih (fun y hy => hg y (List.mem_cons_of_mem (g x) hy)) ha)
          (le_add_of_nonneg_left (hg (g x) List.mem_cons_self))

/-- Along one path of draws to a history where `f` is positive, the expectation of `f`
    over the remaining steps from the path's start is positive. -/
theorem expOfG_pos_at {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ}
    (hf0 : ∀ h, ReachedG rnd fill A h → 0 ≤ f h)
    (hpos : ∀ h ws, rnd h (A h) = some ws → 0 < (ws.sum : ℚ)) :
    ∀ (n : Nat) (h0 : List X) (path : Nat → List X) (ds : Nat → Nat),
      path 0 = h0 →
      (∀ k, k < n → path (k + 1) = path k ++
        [match rnd (path k) (A (path k)) with
         | some _ => fill (path k) (A (path k)) (ds k)
         | none => A (path k)]) →
      (∀ k, k ≤ n → ReachedG rnd fill A (path k)) →
      (∀ k, k < n → Ref.Drawable (rnd (path k) (A (path k))) (ds k)) →
      0 < f (path n) → 0 < expOfG rnd fill A f n h0 := by
  intro n
  induction n with
  | zero =>
      intro h0 path ds hpath0 _ _ _ hfH
      rw [hpath0] at hfH
      simpa only [expOfG] using hfH
  | succ n ih =>
      intro h0 path ds hpath0 hstep hreached hdrawable hfH
      have hp0 : path 0 = h0 := hpath0
      have hpath1 : path 1 = path 0 ++
          [match rnd (path 0) (A (path 0)) with
           | some _ => fill (path 0) (A (path 0)) (ds 0)
           | none => A (path 0)] := hstep 0 (Nat.zero_lt_succ n)
      have hih := ih (path 1) (fun k => path (k + 1)) (fun k => ds (k + 1)) rfl
        (fun k hk => hstep (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => hreached (k + 1) (Nat.succ_le_succ hk))
        (fun k hk => hdrawable (k + 1) (Nat.succ_lt_succ hk)) hfH
      simp only [expOfG]
      cases hdraw : rnd h0 (A h0) with
      | none =>
          show 0 < expOfG rnd fill A f n (h0 ++ [A h0])
          have hp1 : path 1 = h0 ++ [A h0] := by
            rw [hpath1, hp0, hdraw]
          rw [← hp1]
          exact hih
      | some ws =>
          show 0 < ((List.range ws.length).map fun d =>
            ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
              expOfG rnd fill A f n (h0 ++ [fill h0 (A h0) d])).sum
          have hW : (0 : ℚ) < (ws.sum : ℚ) := hpos h0 ws hdraw
          obtain ⟨hlt, hposd⟩ := hdrawable 0 (Nat.zero_lt_succ n) ws (by rw [hp0]; exact hdraw)
          have hp1 : path 1 = h0 ++ [fill h0 (A h0) (ds 0)] := by
            rw [hpath1, hp0, hdraw]
          rw [hp1] at hih
          have hterm : (0 : ℚ) < ((ws.getD (ds 0) 0 : ℚ) / (ws.sum : ℚ)) *
              expOfG rnd fill A f n (h0 ++ [fill h0 (A h0) (ds 0)]) :=
            mul_pos (div_pos (Nat.cast_pos.mpr hposd) hW) hih
          have hnonneg : ∀ x ∈ ((List.range ws.length).map fun d =>
              ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                expOfG rnd fill A f n (h0 ++ [fill h0 (A h0) d])), 0 ≤ x := by
            intro x hx
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
            have hdlt : d < ws.length := List.mem_range.mp hd
            by_cases hw0 : ws.getD d 0 = 0
            · have hw0q : (ws.getD d 0 : ℚ) = 0 := by exact_mod_cast hw0
              rw [hw0q]
              simp only [zero_div, zero_mul, le_refl]
            · have hwpos : 0 < ws.getD d 0 := Nat.pos_of_ne_zero hw0
              have hreachd : ReachedG rnd fill A (h0 ++ [fill h0 (A h0) d]) := by
                have hs := ReachedG.step d (fun ws' hws => by
                  rw [hp0, hdraw] at hws
                  injection hws with hws'
                  subst hws'
                  exact ⟨hdlt, hwpos⟩) (hreached 0 (Nat.zero_le _))
                rw [hp0, hdraw] at hs
                exact hs
              have hexp0 : (0 : ℚ) ≤ expOfG rnd fill A f n (h0 ++ [fill h0 (A h0) d]) :=
                expOfG_ge_const (B := 0) (fun h ws hh => hpos h ws hh)
                  (fun h hh => hf0 h hh) n _ hreachd
              exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hW)) hexp0
          have hmem : ((ws.getD (ds 0) 0 : ℚ) / (ws.sum : ℚ)) *
              expOfG rnd fill A f n (h0 ++ [fill h0 (A h0) (ds 0)]) ∈
              ((List.range ws.length).map fun d =>
                ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                  expOfG rnd fill A f n (h0 ++ [fill h0 (A h0) d])) :=
            List.mem_map.mpr ⟨ds 0, List.mem_range.mpr hlt, rfl⟩
          exact lt_of_lt_of_le hterm (single_le_sum_map hnonneg (List.mem_range.mpr hlt))

/-- Along the filled path of the draws `ds` to a history where `f` is positive, the
    expectation from the empty history is positive. -/
theorem expOfG_pos_path {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ}
    (hf0 : ∀ h, ReachedG rnd fill A h → 0 ≤ f h)
    (hpos : ∀ h ws, rnd h (A h) = some ws → 0 < (ws.sum : ℚ))
    (n : Nat) (ds : Nat → Nat)
    (hreached : ∀ k, k ≤ n → ReachedG rnd fill A (fillPath rnd fill A ds k))
    (hdrawable : ∀ k, k < n → Ref.Drawable (rnd (fillPath rnd fill A ds k)
      (A (fillPath rnd fill A ds k))) (ds k))
    (hfH : 0 < f (fillPath rnd fill A ds n)) :
    0 < expOfG rnd fill A f n [] :=
  expOfG_pos_at hf0 hpos n [] (fillPath rnd fill A ds) ds rfl
    (fun k _ => fillPath_succ k)
    hreached hdrawable hfH

end Gabbro.Core.Goal.M1
