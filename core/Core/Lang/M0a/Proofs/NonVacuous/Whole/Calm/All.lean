module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Moved
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Masked
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Chance
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Draw

/-
  The legs of the code of an image on S, each broken by a refused text on hardware on which the rows hold that an
  accepted text of its shape selects.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- The leg on effects asks nothing of the rows: a party that is not declared makes a call the outside does not know. -/
theorem effect_calm : Broken 11 := by
  have hk := spins.hard false false false true false
  have M := goal_machineS stage (fun _ => rfl) stage_srules stage_ownMemory stage_lockMemory
    (goal_system stage (fun _ => rfl) stage_srules stage_ownMemory)
  exact ⟨_, textHost _, _,
    fun ha => spins.effect_broken (whole_list ((M.1 _ ha).2 _ hk) hk (host_ok stage _) 11 (by omega)),
    spins.well, absurd rfl, hk, fun _ => rfl, host_ok stage _, spins.effect_broken⟩

/-- **Every leg of the image list is broken by a refused text on hardware its rows allow.** -/
theorem image_calm {img : S.SImage} {os : S.Os} {hw : S.SHw} :
    ∀ j, j < (Goal.sImageList img os hw).length → Broken j
  | 0, _ => secret_calm
  | 1, _ => timed_calm
  | 2, _ => chance_calm
  | 3, _ => bound_calm
  | 4, _ => same_calm
  | 5, _ => order_calm
  | 6, _ => port_calm
  | 7, _ => progress_calm
  | 8, _ => share_calm
  | 9, _ => going_calm
  | 10, _ => unit_calm
  | 11, _ => effect_calm
  | 12, _ => masked_calm
  | 13, _ => finish_calm
  | n + 14, h => absurd (show n + 14 < 14 from h) (Nat.not_lt.mpr (Nat.le_add_left 14 n))

end Gabbro.Core.Lang.M0a
