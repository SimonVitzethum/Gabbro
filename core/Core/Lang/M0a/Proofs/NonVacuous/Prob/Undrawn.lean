module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.GuessedB

/-
  Why a text with a random question selects row 17: a source of two equally likely answers is guessed with probability
  one half at most, but where the hardware does not draw the answers, whoever gives them always gives the same one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (ProbGuaranteesB)

/-- The rows and what the goal forces, for a text whose header selects them all but the pinned one. -/
local macro "pinned " p:ident : tactic =>
  `(tactic|
    repeat' first
      | exact Pin.has $p rfl
      | exact Pin.hasNot $p rfl
      | exact Pin.timing $p rfl
      | exact Pin.frequency $p rfl
      | exact Pin.os $p rfl
      | exact Pin.outside $p rfl
      | exact ⟨1, Pin.has $p rfl⟩
      | refine ⟨?_, ?_⟩
      | intro _)

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- A row about something else than random answers holds whether the hardware draws them or not. -/
theorem holds_draws {h : Hw} {i : Nat} (x : Bool) (h8 : i % 32 ≠ 17) (hh : (catalogue i).holds h) :
    (catalogue i).holds { h with freshRandom := x } := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  unfold catalogue at hh ⊢
  generalize i % 32 = k at hlt h8 hh ⊢
  match k, hlt with
  | 17, _ => exact absurd rfl h8
  | 5, _ | 13, _ | 22, _ | 24, _ =>
    have hh : Row.holds (if i / 32 = 1 then _ else _) _ := hh
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hh ⊢
      exact hh
    · rw [if_neg ha] at hh ⊢
      exact hh
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 14, _ | 15, _ | 16, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 23, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _
  | 31, _ => exact hh
  | n + 32, h => omega

/-- A question with two equally likely answers and a bound of one half for a guess, without row 17. -/
abbrev undrawnHead : List DeclLine := headBut [.os 1, .label 0 1, .random 0 [1, 1], .guess 0 1 2 1] 17

/-- **Without row 17 the bound for a guess fails on B.** -/
theorem open_undrawn : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ (∀ i ∈ alwaysRows, i ∈ stage.rowsOf p) ∧
    ForcedRowsBut17 stage p ∧ stage.rowsHold p h ∧ h.faults = false ∧ h.freshRandom = false ∧
    (∃ q, (stage.decl p).random q ≠ []) ∧
    ¬ ProbGuaranteesB (InEnvelopeB (stage.decl p) (stage.execsB p h)) (stage.decl p) h.outsideTouches h.wall
      h.isolated h.freshRandom 0 (stage.initDom p) (timeKept p h) := by
  have P := pin_of (ds := undrawnHead) (ss := guessText) rfl
  have S : Solo undrawnHead guessText := solo_of P.ok rfl
  have hr : (stage.decl (refText undrawnHead guessText)).random 0 = [1, 1] := by field S
  have rows : ∀ i ∈ rowsOfText (refText undrawnHead guessText), i % 32 ≠ 17 ∧
      (catalogue i).holds (fullHw (refText undrawnHead guessText)) := fun i hi =>
    ⟨by
      rw [P.rows] at hi
      exact bne_iff_ne.mp (List.all_eq_true.mp (rfl : (rowsIn undrawnHead).all (fun i => i % 32 != 17) = true) i hi),
      goodHw_row keyedHw_ok _ _ _ (P.head.keeps rfl i hi).1⟩
  refine ⟨_, { fullHw (refText undrawnHead guessText) with freshRandom := false }, P.no, P.well, fun i hi => ?_, ?_,
    ⟨fun i hi => holds_draws false (rows i hi).1 (rows i hi).2, ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl,
      rfl, rfl, rfl, rfl⟩, rfl, rfl, ⟨0, by rw [hr]; exact nofun⟩, ?_⟩
  · show i ∈ rowsOfText _
    rw [P.rows]
    exact List.elem_iff.mp (List.all_eq_true.mp
      (rfl : alwaysRows.all (fun i => List.elem i (rowsIn undrawnHead)) = true) i hi)
  · pinned P
  · exact guess_breaks S ⟨rfl, rfl, rfl, rfl⟩ (S.qlabel rfl rfl) (S.qlabel rfl rfl) (by rw [hr]; exact nofun) (by field
      S)
      (.inl rfl) (by field S) fun h => absurd (P.time.symm.trans h) Bool.false_ne_true

end Gabbro.Core.Lang.M0a
