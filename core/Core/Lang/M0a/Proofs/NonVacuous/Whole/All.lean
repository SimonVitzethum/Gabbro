module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Loop
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Shape
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Back

/-
  Every leg of the code of an image on S that compares runs, or follows runs without end, fails for a text the checker
  refuses (`whole_refuted`). Legs 0, 1, 2, 3, 7, 8 and 9 fail on hardware where only the program and its declared
  parties act. Legs 4, 6, 10 and 11 fail through an undeclared party, which row 24 excludes, and legs 5 and 12 through
  faults of the processor, which row 7 excludes; leg 12 is about faults of memory and fails with one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

theorem whole_refuted (img : S.SImage) (os : S.Os) (hw : S.SHw) :
    ∀ j, j < (sImageList img os hw).length → ∃ p os hw, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.hwOkS p hw ∧
      S.OsOk (stage.scontract p) os ∧ ¬ (sImageList (stage.simage p) os hw).getD j True
  | 0, _ => spins.no_secure
  | 1, _ => spins.no_timed
  | 2, _ => spins.no_chance
  | 3, _ => spins.no_bound
  | 4, _ => spins.no_single
  | 5, _ => steered.no_order
  | 6, _ => spins.no_port
  | 7, _ => spins.no_progress
  | 8, _ => spins.no_share
  | 9, _ => spins.no_going
  | 10, _ => steered.no_ideal
  | 11, _ => spins.no_effect
  | 12, _ => spins.no_mask
  | 13, _ => spins.no_finish
  | _ + 14, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 14 _))

end Gabbro.Core.Lang.M0a
