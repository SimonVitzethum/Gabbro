module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Text
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Same

/-
  The text on store buffering declares that it is deterministic, and its first context reads two different words in two
  runs that tell both contexts the same (`same_calm`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

theorem duel_fixed : (stage.simage duelText).decl.deterministic = true := by
  show (Decl.ofText _).deterministic = _
  unfold Decl.ofText
  dsimp only
  rw [(two_reads duel_two).declLines]
  rfl

theorem duel_locks : (stage.simage duelText).decl.locks = [] :=
  (congrFun stage_lockMemory duelText).trans (two_locks duel_two rfl)

theorem duelA_low : duelA.Shallow (stage.simage duelText) duelY :=
  Lane.shallow (c := duelMain.whole.mainImage) rfl fun y o hy h => by
    have hl : y < duelMain.whole.mainImage.length := Nat.lt_of_le_of_lt hy (Nat.le_of_ble_eq_true rfl)
    have h1 := List.getElem?_eq_getElem hl
    rw [show duelA.base + y = y from Nat.zero_add y, (duelA_at y _ h1).2] at h
    exact ⟨_, h1.trans (congrArg some (Prod.ext rfl h))⟩

theorem duelB_low : duelB.Shallow (stage.simage duelText) duelY :=
  Lane.shallow (c := duelKid.whole.workerCode) rfl fun y o hy h => by
    have hl : y < duelKid.whole.workerCode.length := Nat.lt_of_le_of_lt hy (Nat.le_of_ble_eq_true rfl)
    have h1 := List.getElem?_eq_getElem hl
    rw [show duelB.base + y = 60 + y from rfl, (duelB_at y _ h1).2] at h
    exact ⟨_, h1.trans (congrArg some (Prod.ext rfl h))⟩

/-- **What the first context reads hangs on the order of the steps.** -/
theorem same_calm : Broken 4 :=
  duel_broken (duel_duo.no_same (calm_quiet _) rfl rfl duel_rides duelA_looks duelA_low duelB_low
    (by rw [duel_locks]; exact nofun) duel_fixed rfl)

end Gabbro.Core.Lang.M0a
