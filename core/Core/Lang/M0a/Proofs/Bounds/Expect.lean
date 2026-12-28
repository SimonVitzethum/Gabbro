module

public import Core.Trusted.Runs.Prob
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Platform.S.Prob

/-
  Expectations where nothing is drawn: the history after a number of steps is the one the adversary reaches, and the
  expectation is what it gives there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {X : Type} {rnd : List X → X → Option (List Nat)} {fill : List X → X → Nat → X} {A : List X → X}

/-- Where no step draws, the expectation is the value at a history the adversary reaches. -/
theorem expects_reached (hr : ∀ h x, rnd h x = none) (f : List X → ℚ) :
    ∀ (n : Nat) {h : List X}, ReachedG rnd fill A h → ∃ h', ReachedG rnd fill A h' ∧ expOfG rnd fill A f n h = f h'
  | 0, h, hh => ⟨h, hh, rfl⟩
  | n + 1, h, hh => by
    have h1 : ReachedG rnd fill A (h ++ [A h]) := by
      have h2 := ReachedG.step (rnd := rnd) (fill := fill) (A := A) (h := h) 0
        (fun ws hw => by rw [hr] at hw; cases hw) hh
      rwa [hr] at h2
    obtain ⟨h', h3, h4⟩ := expects_reached hr f n h1
    refine ⟨h', h3, ?_⟩
    rw [expOfG, hr]
    exact h4

/-- What a history begins with is reached too. -/
theorem reached_take {h : List X} (hh : ReachedG rnd fill A h) (n : Nat) : ReachedG rnd fill A (h.take n) := by
  induction hh with
  | nil => rw [List.take_nil]; exact .nil
  | @step h d hd hh ih =>
    by_cases hn : n ≤ h.length
    · rw [List.take_append_of_le_length hn]
      exact ih
    · rw [List.take_of_length_le (by
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_of_not_le hn)]
      exact .step d hd hh

theorem takeWhile_take (p : X → Bool) (h : List X) : ∃ n, h.takeWhile p = h.take n := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | cons x h ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases hx : p x = true
    · exact ⟨n + 1, by rw [List.takeWhile_cons_of_pos hx, hn]; rfl⟩
    · exact ⟨0, by rw [List.takeWhile_cons_of_neg hx]; rfl⟩

theorem reached_takeWhile {h : List X} (hh : ReachedG rnd fill A h) (p : X → Bool) :
    ReachedG rnd fill A (h.takeWhile p) := by
  obtain ⟨n, hn⟩ := takeWhile_take p h
  rw [hn]
  exact reached_take hh n

/-- No question of the program is random. -/
theorem undrawnA {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool) (e : Option CEv) :
    rndF fresh decl e = none := by
  cases fresh with
  | false => rfl
  | true =>
    rw [rndF]
    cases hd : randomDraw decl e with
    | none => rfl
    | some r =>
      unfold randomDraw at hd
      split at hd
      · rw [if_pos (h _)] at hd
        cases hd
      · cases hd

theorem undrawnB {decl : Decl} (h : ∀ q, decl.random q = []) (fresh : Bool) (dom0 : Ctx → Nat)
    (l : List Axiomatic.Execution) (x : Axiomatic.Execution) : Axiomatic.rndBF fresh decl dom0 l x = none := by
  cases fresh with
  | false => rfl
  | true =>
    rw [Axiomatic.rndBF, Axiomatic.rndB]
    split <;> first | rfl | (rw [h]; rfl) | (rw [if_pos (h _)])

theorem undrawnS {img : S.SImage} (h : ∀ q, img.decl.random q = []) (os : S.Os) (ch : S.SChoice) :
    S.drawSF img os ch = none := by
  rw [S.drawSF]
  split
  · rw [S.drawS]
    split
    · split
      · exact if_pos (h _)
      · rfl
    · rfl
  · rfl

end Gabbro.Core.Lang.M0a
