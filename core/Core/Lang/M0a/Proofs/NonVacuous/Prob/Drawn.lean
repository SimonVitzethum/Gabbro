module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Bounds
import Mathlib.Algebra.Order.Field.Basic

/-
  A text that breaks its guessing bound though a true source answers every question once: the source has one answer
  only.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {ℓ : Nat} {f : Nat → Choice}

/-- Every draw along `f` has one outcome, the one `f` names. -/
def Certain (decl : Decl) (u₀ : CSys) (f : Nat → Choice) : Prop := ∀ n, randomDraw decl (f n).1 = none ∨
  (randomDraw decl (f n).1).map (fun r => r.2.2) = some [1] ∧ withDraw decl (before u₀ f n) (f n) 0 = f n

theorem Certain.fills (hc : Certain decl u₀ f) {n d : Nat} (hd : Drawable (rndF true decl (f n).1) d) :
    withDrawF true decl (before u₀ f n) (f n) d = f n := by
  show withDraw _ _ _ _ = _
  rcases hc n with h | ⟨h1, h2⟩
  · unfold withDraw
    rw [h]
  · rw [show d = 0 from Nat.lt_one_iff.mp (hd [1] h1).1]
    exact h2

theorem lastState_at {h : List Choice} (hh : h = runOf f h.length) : lastState u₀ h = before u₀ f h.length := by
  have h1 := lastState_runOf (u₀ := u₀) (f := f) h.length
  rw [← hh] at h1
  exact h1

theorem certain_reached (hc : Certain decl u₀ f) {h : List Choice} (hh : ReachedF true decl u₀ (follow f) h) :
    h = runOf f h.length := by
  induction hh with
  | nil => rfl
  | @step h d hd _ ih =>
    rw [List.length_append, List.length_singleton, runOf_succ, ← ih]
    refine congrArg (fun x => h ++ [x]) ?_
    split
    · rw [lastState_at ih]
      exact hc.fills hd
    · rfl

theorem certain_valid (hc : Certain decl u₀ f)
    (hs : ∀ n, CStepOrWait code decl hw (before u₀ f n) (f n).1 (f n).2) :
    (follow f).ValidF true code decl hw u₀ := by
  intro h d hh hd
  rw [lastState_at (certain_reached hc hh)]
  have h1 : withDrawF true decl (before u₀ f h.length) (follow f h) d = f h.length := hc.fills hd
  rw [h1]
  exact hs _

theorem certain_expects (hc : Certain decl u₀ f) (X : List Choice → ℚ) (n : Nat) :
    expOfF true decl u₀ (follow f) X n [] = X (runOf f n) := by
  have key : ∀ n k, expOfF true decl u₀ (follow f) X n (runOf f k) = X (runOf f (k + n)) := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      have h2 : expOfF true decl u₀ (follow f) X (n + 1) (runOf f k) =
          expOfF true decl u₀ (follow f) X n (runOf f (k + 1)) := by
        rcases hc k with h | ⟨h, h1⟩
        · have h : rndF true decl (follow f (runOf f k)).1 = none := by
            rw [follow_runOf]
            exact Option.map_eq_none_iff.mpr h
          rw [expOfF, expOfG, h, follow_runOf, ← runOf_succ]
          rfl
        · have h : rndF true decl (follow f (runOf f k)).1 = some [1] := by
            rw [follow_runOf]
            exact h
          rw [expOfF, expOfG, h, follow_runOf, lastState_runOf]
          show (List.map _ [0]).sum = _
          rw [List.map_singleton, List.sum_singleton]
          show ((1 : Nat) : ℚ) / ((1 : Nat) : ℚ) * expOfF true decl u₀ (follow f) X n
            (runOf f k ++ [withDraw decl (before u₀ f k) (f k) 0]) = _
          rw [h1, ← runOf_succ, Nat.cast_one, div_one, one_mul]
      rw [h2, ih, Nat.add_right_comm, Nat.add_assoc]
  have h2 := key n 0
  rw [Nat.zero_add] at h2
  exact h2

open Classical in
theorem certain_prob (hc : Certain decl u₀ f) (P : List Choice → Prop) (n : Nat) :
    probOfF true decl u₀ (follow f) P n = if P (runOf f n) then 1 else 0 := certain_expects hc _ n

end Gabbro.Core.Ref

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The header of a text whose first answer is random and is to be hard to guess: its source knows one answer. -/
abbrev guessHead : List DeclLine := fullHead [.label 0 1, .random 0 [1], .guess 0 1 2 1]

/-- The text asks for that answer. -/
def guessText : List Stmt := [.ask (.num 0), .stop]

/-- The question, its answer, and then nothing. -/
def drawn : Nat → Choice
  | 0 => doing (beginAt guessHead) (some (.ask 0 0)) ((beginAt guessHead).ctl 0).next false
  | 1 => arrives (doing (beginAt guessHead) (some (.ask 0 0)) ((beginAt guessHead).ctl 0).next false).2 ⟨0, 1, 0⟩
  | _ + 2 => (none, (arrives (doing (beginAt guessHead) (some (.ask 0 0))
      ((beginAt guessHead).ctl 0).next false).2 ⟨0, 1, 0⟩).2)

theorem drawn_certain {d : Decl} (hr : d.random 0 = [1]) : Certain d (beginAt guessHead) drawn := fun n => by
  have h1 : randomDraw d (drawn 1).1 = some (0, ⟨0, 1, 0⟩, [1]) := by
    show (if d.random 0 = [] then none else some (0, _, d.random 0)) = _
    rw [hr]
    rfl
  match n with
  | 0 | _ + 2 => exact .inl rfl
  | 1 =>
    refine .inr ⟨by rw [h1]; rfl, ?_⟩
    unfold withDraw
    rw [h1]
    rfl

theorem drawn_steps (S : Solo guessHead guessText) {h : Hw} (hh : PlainHw h)
    (hq : (stage.decl (refText guessHead guessText)).qlabel 0 = 1) (n : Nat) :
    CStepOrWait (stage.code (refText guessHead guessText)) (stage.decl (refText guessHead guessText)) h
      (before (beginAt guessHead) drawn n) (drawn n).1 (drawn n).2 := by
  match n with
  | 0 => exact .inl (S.act (u := beginAt guessHead) hh rfl rfl rfl rfl (.ask 0))
  | 1 => exact .inl (.env (r := .recv 0 ⟨0, 1, 0⟩) ⟨rfl, hq.symm, Nat.two_pow_pos 64, fun _ _ => Nat.one_pos⟩
      ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩)
  | 2 | _ + 3 => exact .inr ⟨rfl, rfl⟩

/-- The source answers the one question once. -/
theorem drawn_once {d : Decl} (hr : d.random 0 = [1]) : (follow drawn).OncePerAskF true d (beginAt guessHead) := by
  intro h c m ws hh h1
  have h2 := certain_reached (drawn_certain hr) hh
  generalize h.length = n at h2
  subst h2
  rw [follow_runOf] at h1
  match n, h1 with
  | 1, h1 =>
    unfold randomDraw at h1
    dsimp only [drawn, arrives] at h1
    split at h1
    · cases h1
    · cases h1
      exact Nat.one_pos
  | 0, h1 | _ + 2, h1 => cases h1

/-- **An answer that is always the same is guessed.** -/
theorem guess_broken : ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧
    ProbOnly (stage.decl p) 4 ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h) := by
  have F := full_of (ds := guessHead) (ss := guessText) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, rfl, ⟨fun _ => by field S, fun _ _ => by field S, fun _ _ => by field S,
    fun _ _ => by field S, fun h => absurd rfl h⟩, fun h => ?_⟩
  have hr : (stage.decl (refText guessHead guessText)).random 0 = [1] := by field S
  have hd := drawn_certain hr
  have kept : timeKept (refText guessHead guessText) (refHw (refText guessHead guessText) false) := fun h1 => by
    unfold opensTiming at h1
    rw [S.lines] at h1
    cases h1
  rw [S.init] at h
  have h1 := (h.2 (follow drawn) (certain_valid hd (drawn_steps S (refHw_steady _ _) (S.qlabel rfl rfl)))
    (fun _ => drawn_once hr) fun _ _ => within_all (by field S) _).2.2.2.2 0 1 2 1 (by field S) kept
      (by rw [hr]; exact nofun) (reads_of (certain_reached hd)) (fun _ => 0) 0 2
  have h2 := certain_prob hd (fun h' =>
    (answersFrom 0 0 (Ref.answered h')).length ≤ 1 ∧ answerAt 0 0 (Ref.answered h') = some 0) 2
  rw [if_pos ⟨Nat.le_refl 1, rfl⟩] at h2
  have h3 := h2.symm.trans_le h1
  rw [Nat.cast_one, Nat.cast_ofNat] at h3
  exact absurd h3 (not_le.mpr one_half_lt_one)

/-- Each bound in probability of machine A is broken by a refused text that declares it alone. -/
theorem bounds_broken : ∀ k, k < 5 → ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧
    ProbOnly (stage.decl p) k ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h)
  | 0, _ => ends_broken
  | 1, _ => terminates_broken
  | 2, _ => expected_broken
  | 3, _ => privacy_broken
  | 4, _ => guess_broken
  | _ + 5, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 _))

end Gabbro.Core.Lang.M0a
