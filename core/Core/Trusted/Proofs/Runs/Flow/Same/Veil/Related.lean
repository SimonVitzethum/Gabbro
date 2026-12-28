module

public import Core.Trusted.Runs.Draws

/-
  Two adversaries whose histories stay related give a function that does not tell related histories apart the same
  expectation (`expOfG_related`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {X : Type} {rnd : List X → X → Option (List Nat)} {fill : List X → X → Nat → X} {A A' : List X → X}

/-- What a step of a drawn run becomes with the draw `d`. -/
def drawnTo (rnd : List X → X → Option (List Nat)) (fill : List X → X → Nat → X) (A : List X → X) (h : List X)
    (d : Nat) : X :=
  match rnd h (A h) with
  | some _ => fill h (A h) d
  | none => A h

/-- Where the two adversaries keep their histories related, and draw with the same weights, a function that does not
    tell related histories apart has the same expectation under both. -/
theorem expOfG_related {R : List X → List X → Prop} {f : List X → ℚ}
    (hs : ∀ h h', ReachedG rnd fill A h → ReachedG rnd fill A' h' → R h h' → rnd h (A h) = rnd h' (A' h') ∧
      ∀ d, Drawable (rnd h (A h)) d → R (h ++ [drawnTo rnd fill A h d]) (h' ++ [drawnTo rnd fill A' h' d]))
    (hf : ∀ h h', ReachedG rnd fill A h → ReachedG rnd fill A' h' → R h h' → f h = f h') (n : Nat) :
    ∀ {h h' : List X}, ReachedG rnd fill A h → ReachedG rnd fill A' h' → R h h' →
      expOfG rnd fill A f n h = expOfG rnd fill A' f n h' := by
  induction n with
  | zero => exact fun h1 h2 h3 => hf _ _ h1 h2 h3
  | succ n ih =>
    intro h h' h1 h2 h3
    obtain ⟨h4, h5⟩ := hs h h' h1 h2 h3
    have go : ∀ d, Drawable (rnd h (A h)) d → expOfG rnd fill A f n (h ++ [drawnTo rnd fill A h d]) =
        expOfG rnd fill A' f n (h' ++ [drawnTo rnd fill A' h' d]) := fun d hd =>
      ih (.step d hd h1) (.step d (h4 ▸ hd) h2) (h5 d hd)
    unfold expOfG
    unfold drawnTo at go
    rw [← h4] at go ⊢
    cases hw : rnd h (A h) with
    | none =>
      rw [hw] at go
      exact go 0 fun _ a => nomatch a
    | some ws =>
      rw [hw] at go
      show (List.map _ _).sum = (List.map _ _).sum
      refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
      by_cases h0 : ws.getD d 0 = 0
      · simp only [h0, Nat.cast_zero, zero_div, zero_mul]
      · refine congrArg _ (go d fun ws' a => ?_)
        cases a
        exact ⟨List.mem_range.1 hd, Nat.pos_of_ne_zero h0⟩

end Gabbro.Core.Ref
