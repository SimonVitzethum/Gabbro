module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.PassedB
public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Drawn
import Mathlib.Algebra.Order.Field.Basic

/-
  A question whose answer is to be guessed with a bounded probability, on machine B: the bound is broken by a true
  source that has one answer only, and where the hardware does not draw the answers, by whoever answers.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (Ev Fated ProbGuaranteesB playing_true history_last history_new)

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The question, the answer `0`, and after it answers nobody waits for. -/
def guessed : Nat → Ev
  | 0 => .ask 0 0
  | 1 => .recv 0 ⟨0, 1, 0⟩
  | _ + 2 => .recv 0 ⟨9, 0, 0⟩

theorem guessed_plain : ∀ i, (guessed i).plain = true
  | 0 | 1 | _ + 2 => rfl

theorem guessed_recv {i : Nat} {c : Ctx} {m : Axiomatic.Message} (h : guessed i = .recv c m) :
    i = 1 ∧ c = 0 ∧ m = ⟨0, 1, 0⟩ ∨ m = ⟨9, 0, 0⟩ := by
  match i, h with
  | 1, h => cases h; exact .inl ⟨rfl, rfl, rfl⟩
  | _ + 2, h => cases h; exact .inr rfl

theorem guessed_thread {code : Code} {dur : Option (Nat × Nat)} {h : Hw} (hh : PlainHw h)
    (h0 : code.instr (code.entry 0 + 0) = some (.ask 0)) (n : Nat) :
    Axiomatic.Thread (Axiomatic.played (fun _ => 0) dur guessed n) code h 0 (Axiomatic.TCtl.init code 0)
      (Axiomatic.onward guessed 0 n) :=
  Axiomatic.follow_last guessed_plain hh rfl rfl h0 (fun _ => .ask 0) fun i hi => match i, hi with
    | 1, _ | _ + 2, _ => ⟨_, rfl⟩

/-- Before the answer the question was asked once and not answered. -/
theorem guessed_counts {dur : Option (Nat × Nat)} {n : Nat} (hn : 1 < n) :
    (Axiomatic.played (fun _ => 0) dur guessed n).recvCount 1 0 0 = 0 ∧
      (Axiomatic.played (fun _ => 0) dur guessed n).askCount 1 0 0 = 1 := by
  have h1 : (Axiomatic.played (fun _ => 0) dur guessed n).event 0 = some (.ask 0 0) :=
    Axiomatic.played_event (Nat.lt_of_succ_lt hn)
  have h2 : ¬ (Axiomatic.played (fun _ => 0) dur guessed n).CutBefore 0 1 := fun ⟨_, _, h, _⟩ => h.elim
    (fun h => Axiomatic.played_no guessed_plain h rfl) fun h => Axiomatic.played_no guessed_plain h rfl
  unfold Axiomatic.Execution.recvCount Axiomatic.Execution.askCount
  rw [List.range_one, List.countP_singleton, List.countP_singleton, h1]
  dsimp only
  rw [@decide_eq_false _ (Classical.propDecidable _) h2]
  exact ⟨rfl, rfl⟩

/-- **A text that bounds the guesses of question `0` by one half breaks the bound where the answer is always `0`.** -/
theorem guess_breaks {ds : List DeclLine} (S : Solo ds guessText) {h : Hw} (hh : PlainHw h)
    (h1 : labelOfText (refText ds guessText) 0 = 1) (h9 : labelOfText (refText ds guessText) 9 = 0)
    (hr : (stage.decl (refText ds guessText)).random 0 ≠ []) (hr9 : (stage.decl (refText ds guessText)).random 9 = [])
    (hf : h.freshRandom = false ∨ (stage.decl (refText ds guessText)).random 0 = [1])
    (hg : (stage.decl (refText ds guessText)).guess 0 = some (1, 2, 1)) (hk : timeKept (refText ds guessText) h) :
    ¬ boundsB (refText ds guessText) h := by
  intro H
  unfold boundsB at H
  rw [S.dom] at H
  have fated : Fated h.freshRandom (stage.decl (refText ds guessText)) guessed := fun _ _ _ h2 => by
    rcases guessed_recv h2 with ⟨_, _, rfl⟩ | rfl
    · exact hf.imp_right fun h => .inr ⟨h, rfl⟩
    · exact .inr (.inl hr9)
  have val := Axiomatic.playing_valid (dom := fun _ => 0) (dur := durableIn ds) guessed_plain fated
    (S.plays guessed_plain (fun i c m h2 => by
        rcases guessed_recv h2 with ⟨_, _, rfl⟩ | rfl
        · exact ⟨h1.symm, Nat.two_pow_pos 64⟩
        · exact ⟨h9.symm, Nat.two_pow_pos 64⟩)
      (fun _ n i c m hn h2 h3 => by
        rcases guessed_recv h2 with ⟨rfl, rfl, rfl⟩ | rfl
        · rw [(guessed_counts hn).1, (guessed_counts hn).2]
          exact Nat.one_pos
        · exact absurd hr9 h3)
      fun n => guessed_thread hh (S.stands 0) n)
  have once : (Axiomatic.playing (fun _ => 0) (durableIn ds) guessed).OncePerAskF h.freshRandom
      (stage.decl (refText ds guessText)) (fun _ => 0) := by
    intro hs c m h2 h3 h4
    have h5 := Axiomatic.playing_reached fated h2
    generalize hs.length = k at h5
    subst h5
    rw [history_new] at h3
    rcases guessed_recv (Option.some.inj h3) with ⟨rfl, rfl, rfl⟩ | rfl
    · rw [history_last Nat.one_pos]
      exact Nat.one_pos
    · exact absurd hr9 h4
  have h2 := (H.2 _ val fun _ => once).2.2.2.2 0 1 2 1 hg hk hr (Axiomatic.playing_blind guessed_plain fated)
    (fun _ => 0) 0 2
  refine absurd h2 (not_le.mpr ((Nat.cast_one (R := ℚ) ▸ Nat.cast_ofNat (R := ℚ) (n := 2) ▸ one_half_lt_one).trans_eq
    (playing_true fated ?_).symm))
  rw [history_last (Nat.succ_pos 1)]
  exact ⟨Nat.le_refl 1, rfl⟩

/-- **On B an answer that is always the same is guessed.** -/
theorem guess_brokenB : ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧ ProbOnly (stage.decl p) 4 ∧
    ¬ boundsB p h := by
  have F := full_of (ds := guessHead) (ss := guessText) rfl
  have S := F.solo
  have hr : (stage.decl (refText guessHead guessText)).random 0 = [1] := by field S
  refine ⟨_, _, F.refused false, rfl, ⟨fun _ => by field S, fun _ _ => by field S, fun _ _ => by field S,
    fun _ _ => by field S, fun h => absurd rfl h⟩, guess_breaks S (refHw_steady _ _) (S.qlabel rfl rfl)
      (S.qlabel rfl rfl) (by rw [hr]; exact nofun) (by field S) (.inr hr) (by field S) fun h => ?_⟩
  exact absurd (F.pin.time.symm.trans h) Bool.false_ne_true

/-- **Each bound in probability of machine B is broken by a refused text that declares it alone.** -/
theorem open_boundsB : ∀ k, k < 5 → ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧
    ProbOnly (stage.decl p) k ∧ ¬ ProbGuaranteesB (InEnvelopeB (stage.decl p) (stage.execsB p h)) (stage.decl p)
      h.outsideTouches h.wall h.isolated h.freshRandom 0 (stage.initDom p) (timeKept p h)
  | 0, _ => ends_brokenB
  | 1, _ => terminates_brokenB
  | 2, _ => expected_brokenB
  | 3, _ => privacy_brokenB
  | 4, _ => guess_brokenB
  | _ + 5, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 _))

end Gabbro.Core.Lang.M0a
