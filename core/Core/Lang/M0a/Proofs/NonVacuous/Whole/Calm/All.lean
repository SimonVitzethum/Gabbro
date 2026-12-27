module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Moved
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Masked
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Chance

/-
  The legs of the code of an image on S, each broken by a refused text on hardware on which the rows hold that an
  accepted text of its shape selects.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The leg on effects asks nothing of the rows: a party that is not declared makes a call the outside does not know. -/
theorem effect_calm : Broken 11 := by
  have hk := spins.hard false false false true false
  have M := goal_machineS stage (fun _ => rfl) stage_srules stage_ownMemory stage_lockMemory
    (goal_system stage (fun _ => rfl) stage_srules stage_ownMemory)
  exact ⟨_, textHost _, _,
    fun ha => spins.effect_broken (whole_list ((M.1 _ ha).2 _ hk) hk (host_ok stage _) 11 (by omega)),
    spins.well, absurd rfl, hk, fun _ => rfl, host_ok stage _, spins.effect_broken⟩

end Gabbro.Core.Lang.M0a
