module

public import Core.Trusted.Proofs.Memory.Litmus.Build
import Init.Omega

/-
  Independent reads of independent writes on machine B: two readers may see two writes in different orders at every
      order
  of the four reads and two writes that leaves the second reads out of the sequentially consistent ones.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

variable (dur : Option (Nat × Nat)) (img : Nat → Nat)

variable {a b c d : Ctx} {X Y : Loc} {o₁ o₂ q₁ q₂ q₃ q₄ : Order} {v w : Nat}

/-- `a` writes `X`, `b` writes `Y`; `c` reads the new `X` and the old `Y`, `d` the new `Y` and the old `X`. -/
@[expose] def split (a b c d : Ctx) (X Y : Loc) (o₁ o₂ q₁ q₂ q₃ q₄ : Order) (v w : Nat) : List Ev :=
  [acc a .write X o₁ v none, acc b .write Y o₂ w none, acc c .read X q₁ v (some 0),
    acc c .read Y q₂ (start dur img Y) none, acc d .read Y q₃ w (some 1), acc d .read X q₄ (start dur img X) none]

theorem split_small : Small (split dur img a b c d X Y o₁ o₂ q₁ q₂ q₃ q₄ v w) := by
  intro i e h
  match i, h with
  | 0, h | 1, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
  | 2, h | 3, h | 4, h | 5, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
  | n + 6, h => cases h

/-- Each reader comes after the write it saw first, and after nothing of the other. -/
@[expose] def Side (i j : Nat) : Prop :=
  i < j ∧ ((i = 0 ∧ j ≤ 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 1 ∧ 4 ≤ j) ∨ i = 4) ∧ ¬ (i = 0 ∧ j = 1)

theorem split_hb (hab : a ≠ b) (hbc : b ≠ c) (had : a ≠ d) (hcd : c ≠ d) {i j : Nat}
    (hb : Hb (run (split dur img a b c d X Y o₁ o₂ q₁ q₂ q₃ q₄ v w) dur img) i j) : Side i j := by
  refine (split_small dur img).hb (P := Side) (fun i j k h1 h2 => by unfold Side at *; omega) ?_ ?_ hb
  · intro i j e e' hl ha hb he
    unfold Side
    match i, j, ha, hb with
    | 0, 1, ha, hb =>
      cases ha
      cases hb
      exact (hab he).elim
    | 0, 4, ha, hb | 0, 5, ha, hb =>
      cases ha
      cases hb
      exact (had he).elim
    | 1, 2, ha, hb | 1, 3, ha, hb =>
      cases ha
      cases hb
      exact (hbc he).elim
    | 2, 4, ha, hb | 2, 5, ha, hb | 3, 4, ha, hb | 3, 5, ha, hb =>
      cases ha
      cases hb
      exact (hcd he).elim
    | 0, 2, _, _ | 0, 3, _, _ | 1, 4, _, _ | 1, 5, _, _ | 2, 3, _, _ | 4, 5, _, _ => omega
    | i, 0, _, _ | i + 1, 1, _, _ | i + 2, 2, _, _ | i + 3, 3, _, _ | i + 4, 4, _, _ | i + 5, 5, _, _ => omega
    | i, j + 6, _, hb => cases hb
  · rintro i j ⟨_, _, _, _, _, _, _, _, _, _, hl, ha, hb, -, ho⟩
    unfold Side
    match j, hb with
    | 0, hb | 1, hb | 3, hb | 5, hb | n + 6, hb => cases hb
    | 2, hb | 4, hb =>
      cases hb
      omega

/-- **Independent reads of independent writes** in different orders are an execution of B, at acquiring reads of
    releasing writes too. With those orders no vendor's machine shows it; B only promises less. -/
theorem split_memory (hab : a ≠ b) (hbc : b ≠ c) (had : a ≠ d) (hcd : c ≠ d) (hX : X ≠ Y) (h₂ : q₂ ≠ .sc)
    (h₄ : q₄ ≠ .sc) : Memory (run (split dur img a b c d X Y o₁ o₂ q₁ q₂ q₃ q₄ v w) dur img) := by
  have hh : ∀ {i j}, Hb (run (split dur img a b c d X Y o₁ o₂ q₁ q₂ q₃ q₄ v w) dur img) i j → Side i j :=
    fun h => split_hb dur img hab hbc had hcd h
  unfold Side at hh
  have sx : ∀ {u}, Sets (split dur img a b c d X Y o₁ o₂ q₁ q₂ q₃ q₄ v w) u X → u = 0 := by
    intro u hu
    match u, hu with
    | 0, _ => rfl
    | 1, .inl ⟨_, _, _, _, _, h3, _⟩ =>
      cases h3
      exact (hX rfl).elim
    | 2, .inl ⟨_, _, _, _, _, h3, h4⟩ | 3, .inl ⟨_, _, _, _, _, h3, h4⟩ | 4, .inl ⟨_, _, _, _, _, h3, h4⟩
      | 5, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
      cases h3
      cases h4
    | n + 6, .inl ⟨_, _, _, _, _, h3, h4⟩ => cases h3
    | 1, .inr ⟨_, h3⟩ | 2, .inr ⟨_, h3⟩ | 3, .inr ⟨_, h3⟩ | 4, .inr ⟨_, h3⟩ | 5, .inr ⟨_, h3⟩ | n + 6, .inr ⟨_, h3⟩ =>
      cases h3
  have sy : ∀ {u}, Sets (split dur img a b c d X Y o₁ o₂ q₁ q₂ q₃ q₄ v w) u Y → u = 1 := by
    intro u hu
    match u, hu with
    | 1, _ => rfl
    | 0, .inl ⟨_, _, _, _, _, h3, _⟩ =>
      cases h3
      exact (hX rfl).elim
    | 2, .inl ⟨_, _, _, _, _, h3, h4⟩ | 3, .inl ⟨_, _, _, _, _, h3, h4⟩ | 4, .inl ⟨_, _, _, _, _, h3, h4⟩
      | 5, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
      cases h3
      cases h4
    | n + 6, .inl ⟨_, _, _, _, _, h3, h4⟩ => cases h3
    | 0, .inr ⟨_, h3⟩ | 2, .inr ⟨_, h3⟩ | 3, .inr ⟨_, h3⟩ | 4, .inr ⟨_, h3⟩ | 5, .inr ⟨_, h3⟩ | n + 6, .inr ⟨_, h3⟩ =>
      cases h3
  refine memory_of (split_small dur img) (fun j c' k l o v₁ rf hj hk => ?_) fun j c' k l o v₁ rf hj hk ho u hu hl => ?_
  · match j, hj with
    | 0, hj | 1, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 6, hj => cases hj
    | 2, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u hu h1 _ => ?_⟩
      have h2 := sx hu
      have h3 := hh h1
      omega
    | 4, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u hu h1 _ => ?_⟩
      have h2 := sy hu
      have h3 := hh h1
      omega
    | 3, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h1 => ?_⟩
      have h2 := sy hu
      have h3 := hh h1
      omega
    | 5, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h1 => ?_⟩
      have h2 := sx hu
      have h3 := hh h1
      omega
  · match j, hj with
    | 0, hj | 1, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 6, hj => cases hj
    | 2, hj =>
      cases hj
      exact ⟨0, rfl, by have := sx (.inl hu); omega⟩
    | 4, hj =>
      cases hj
      exact ⟨1, rfl, by have := sy (.inl hu); omega⟩
    | 3, hj =>
      cases hj
      rcases ho with ho | ho
      · exact (h₂ ho).elim
      · cases ho
    | 5, hj =>
      cases hj
      rcases ho with ho | ho
      · exact (h₄ ho).elim
      · cases ho

end Gabbro.Core.Axiomatic.Litmus
