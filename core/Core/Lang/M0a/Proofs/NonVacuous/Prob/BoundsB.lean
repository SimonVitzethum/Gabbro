module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.SpunB
import Mathlib.Algebra.Order.Field.Basic

/-
  Refused texts that break one bound in probability over machine B by going on for ever: an end within a number of
  steps, an end at all, a number of steps.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.Axiomatic (ProbGuaranteesB playing_true playing_exp playing_once playing_before history_last)

variable {ds : List DeclLine} {ss : List Stmt}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The same of a field that asks which entry a context belongs to, where the text declares none. -/
local macro "field_of" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; unfold headOfText familiesOfText; rw [($S).lines]; rfl))

/-- The bounds in probability of machine B for the text `p` on the hardware `h`. -/
abbrev boundsB (p : String) (h : Hw) : Prop :=
  ProbGuaranteesB (InEnvelopeB (stage.decl p) (stage.execsB p h)) (stage.decl p) h.outsideTouches h.wall h.isolated
    h.freshRandom 0 (stage.initDom p) (timeKept p h)

/-- **On B a context that is to end in one step goes on.** -/
theorem ends_brokenB : ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧ ProbOnly (stage.decl p) 0 ∧
    ¬ boundsB p h := by
  have F := full_of (ds := fullHead [.ends 0 1 1 1]) (ss := spinText) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, rfl, ⟨fun h => absurd rfl h, fun _ _ => by field S, fun _ _ => by field S,
    fun _ _ => by field S, fun _ _ => by field S⟩, fun h => ?_⟩
  unfold boundsB at h
  rw [S.dom] at h
  have h1 := (h.2 _ (spun_valid S rfl (refHw_steady _ _)) (fun _ => playing_once fun _ _ _ h => absurd h spun_quiet)).1
    0 1 1 1 (by rw [show (stage.decl (refText (fullHead [.ends 0 1 1 1]) spinText)).ends = [(0, 1, 1, 1)] by field S]
                exact .head _) (2 * (1 + 1))
  rw [playing_true spun_fated (spun_goes 1), Nat.cast_one, div_one, sub_self] at h1
  exact absurd h1 (not_le.mpr one_pos)

/-- **On B a context that is to end jumps for ever.** -/
theorem terminates_brokenB : ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧ ProbOnly (stage.decl p) 1 ∧
    ¬ boundsB p h := by
  have F := full_of (ds := fullHead [.terminates 0]) (ss := spinText) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, rfl, ⟨fun _ => by field S, fun h => absurd rfl h, fun _ _ => by field S,
    fun _ _ => by field S, fun _ _ => by field S⟩, fun h => ?_⟩
  unfold boundsB at h
  rw [S.dom] at h
  obtain ⟨n, h1⟩ := (h.2 _ (spun_valid S rfl (refHw_steady _ _))
    (fun _ => playing_once fun _ _ _ h => absurd h spun_quiet)).2.1 0 (by field_of S) _ one_half_pos
  have h1 := h1 (2 * (n + 1))
  rw [playing_true spun_fated (spun_goes n)] at h1
  exact absurd h1 (not_le.mpr one_half_lt_one)

/-- **On B a context that is expected to take no step takes one.** -/
theorem expected_brokenB : ∃ p h, RefusedOn stage p h ∧ h.freshRandom = true ∧ ProbOnly (stage.decl p) 2 ∧
    ¬ boundsB p h := by
  have F := full_of (ds := fullHead [.expected 0 0]) (ss := spinText) rfl
  have S := F.solo
  refine ⟨_, _, F.refused false, rfl, ⟨fun _ => by field S, fun _ _ => by field S, fun h => absurd rfl h,
    fun _ _ => by field S, fun _ _ => by field S⟩, fun h => ?_⟩
  unfold boundsB at h
  rw [S.dom] at h
  have h1 := (h.2 _ (spun_valid S rfl (refHw_steady _ _))
    (fun _ => playing_once fun _ _ _ h => absurd h spun_quiet)).2.2.1 0 0 (by field_of S) (2 * (0 + 1))
  rw [playing_exp spun_fated, playing_before spun_plain, history_last (Nat.succ_pos 1)] at h1
  have h2 : Axiomatic.Execution.actsOf (Axiomatic.played (fun _ => 0) (durableIn (fullHead [.expected 0 0])) spun
      (2 * (0 + 1))) 0 = 1 := spun_acts 1 1 (Nat.le_refl 1)
  rw [h2, Nat.cast_one, Nat.cast_zero] at h1
  exact absurd h1 (not_le.mpr one_pos)

end Gabbro.Core.Lang.M0a
