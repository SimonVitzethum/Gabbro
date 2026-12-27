module

public import Mathlib.Algebra.Order.Field.Rat

/-
  The generic decision process of the probability semantics. A run is a history of steps of some type `X`.
  An adversary picks the next step from the history; when the step it picks is a draw (`rnd` gives weights),
  the step that happens is filled with a drawn value `d` (`fill`), with probability weight `d` over the sum
  of the weights. The expectation of a function of the history after `n` more steps is a finite sum over the
  rationals. Machine A and machine B are instances.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The expectation of `f` over the history after `n` more steps from `h`, under the adversary `A`. -/
def expOfG {X : Type} (rnd : List X → X → Option (List Nat)) (fill : List X → X → Nat → X)
    (A : List X → X) (f : List X → ℚ) : Nat → List X → ℚ
  | 0, h => f h
  | n + 1, h =>
    match rnd h (A h) with
    | some ws =>
      ((List.range ws.length).map fun d =>
        ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum
    | none => expOfG rnd fill A f n (h ++ [A h])

/-- `d` is a draw the weights `w` can give: any value where nothing is drawn, else an index of the weights
    whose weight is positive (a draw of weight zero never happens). -/
def Drawable (w : Option (List Nat)) (d : Nat) : Prop :=
  ∀ ws, w = some ws → d < ws.length ∧ 0 < ws.getD d 0

/-- The histories the adversary `A` reaches from the empty one: each step is its pick, or, where the pick is
    drawn, its pick with some draw the weights can give. -/
inductive ReachedG {X : Type} (rnd : List X → X → Option (List Nat)) (fill : List X → X → Nat → X)
    (A : List X → X) : List X → Prop where
  | nil : ReachedG rnd fill A []
  | step {h : List X} (d : Nat) : Drawable (rnd h (A h)) d → ReachedG rnd fill A h →
      ReachedG rnd fill A (h ++ [match rnd h (A h) with
        | some _ => fill h (A h) d
        | none => A h])

/-- The answers `as`, each with its question, from the `j`-th one to question `q` on (counted from zero). -/
def answersFrom (q : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | 0, a :: as => if a.1 = q then a :: as else answersFrom q 0 as
  | j + 1, a :: as => answersFrom q (if a.1 = q then j else j + 1) as

/-- The payload of the `j`-th answer to question `q`. -/
def answerAt (q j : Nat) (as : List (Nat × Nat)) : Option Nat := (answersFrom q j as).head?.map Prod.snd

end Gabbro.Core.Ref
