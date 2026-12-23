module

public import Core.Trusted.Runs.Draws

/-
  Two adversaries of the generic decision process that take the same step on every history both reach give every
  function of the history the same expectation. Machines A, B and S use it for adversaries whose shown picks agree.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {X : Type} {rnd : List X → X → Option (List Nat)} {fill : List X → X → Nat → X} {A A' : List X → X}

/-- The two adversaries take the same step from `h`: with the same weights and the same filled step for every draw
    where the step is drawn, and the same step where it is not. -/
def SameStepG (rnd : List X → X → Option (List Nat)) (fill : List X → X → Nat → X) (A A' : List X → X)
    (h : List X) : Prop :=
  rnd h (A h) = rnd h (A' h) ∧ (rnd h (A h) = none → A h = A' h) ∧
    ∀ d, Drawable (rnd h (A h)) d → rnd h (A h) ≠ none → fill h (A h) d = fill h (A' h) d

/-- Where the two take the same step on every history both reach, they reach the same histories. -/
theorem ReachedG.same (hs : ∀ h, ReachedG rnd fill A h → ReachedG rnd fill A' h → SameStepG rnd fill A A' h)
    {h : List X} (hr : ReachedG rnd fill A h) : ReachedG rnd fill A' h := by
  induction hr with
  | nil => exact .nil
  | @step h d hd hr ih =>
    have h1 := hs h hr ih
    have h2 := ReachedG.step d (h1.1 ▸ hd) ih
    rw [← h1.1] at h2
    cases hw : rnd h (A h) with
    | none =>
      rw [hw] at h2
      show ReachedG rnd fill A' (h ++ [A h])
      rw [h1.2.1 hw]
      exact h2
    | some ws =>
      rw [hw] at h2
      show ReachedG rnd fill A' (h ++ [fill h (A h) d])
      rw [h1.2.2 d hd (fun h => nomatch hw.symm.trans h)]
      exact h2

/-- Where the two take the same step on every history both reach, every function of the history has the same
    expectation under both. -/
theorem expOfG_same (hs : ∀ h, ReachedG rnd fill A h → ReachedG rnd fill A' h → SameStepG rnd fill A A' h)
    (f : List X → ℚ) (n : Nat) {h : List X} (hr : ReachedG rnd fill A h) :
    expOfG rnd fill A f n h = expOfG rnd fill A' f n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have h1 := hs h hr (hr.same hs)
    have hn : ∀ d, Drawable (rnd h (A h)) d → ReachedG rnd fill A (h ++ [match rnd h (A h) with
        | some _ => fill h (A h) d
        | none => A h]) := fun d hd => .step d hd hr
    unfold expOfG
    rw [← h1.1]
    cases hw : rnd h (A h) with
    | none =>
      have h2 := hn 0 (by rw [hw]; intro ws h; cases h)
      rw [hw] at h2
      show expOfG rnd fill A f n (h ++ [A h]) = expOfG rnd fill A' f n (h ++ [A' h])
      rw [← h1.2.1 hw]
      exact ih h2
    | some ws =>
      show (List.map _ _).sum = (List.map _ _).sum
      refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
      by_cases h0 : ws.getD d 0 = 0
      · simp only [h0, Nat.cast_zero, zero_div, zero_mul]
      · have hdr : Drawable (rnd h (A h)) d := by
          rw [hw]
          intro ws' h'
          cases h'
          exact ⟨List.mem_range.1 hd, Nat.pos_of_ne_zero h0⟩
        have h2 := hn d hdr
        rw [hw] at h2
        rw [← h1.2.2 d hdr (fun h => nomatch hw.symm.trans h), ih h2]

end Gabbro.Core.Ref
