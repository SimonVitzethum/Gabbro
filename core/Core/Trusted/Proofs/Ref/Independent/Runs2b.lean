module

public import Core.Trusted.Proofs.Ref.Independent.Runs2

/-
  The revoke-edge refuters split out of `Runs2`: an outside access through a shared handle
  followed by a free races, while the same access followed by a revoke is ordered; a spawned
  program context's access before a revoke is not ordered by the revoke edge.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- An outside access through a shared handle, then a free of the same handle by the program:
    the p_out shape with a free where the revoke stands. -/
def runFreeAfterAccess : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .share 0 1 (capAt 1) 0,
   .access 1 (capAt 1) w6 none 0, .free 0 (capAt 1) 0 0]

/-- The same run with the revoke of the shared handle in place of the free. -/
def runRevokeAfterAccess : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .share 0 1 (capAt 1) 0,
   .access 1 (capAt 1) w6 none 0, .revoke 0 (capAt 1) 0]

/-- The outside access and the free are unordered: no synchronisation edge ends a free. -/
theorem runFreeAfterAccess_unordered : ¬ StepHb runFreeAfterAccess 2 3 := by
  have hs : ¬ stepSync runFreeAfterAccess 2 3 := not_stepSync_access (c1 := 1) (v1 := capAt 1)
    (e1 := w6) (a1 := none) (d1 := 0) rfl rfl ⟨(fun e => by simp only [runFreeAfterAccess] at e; injection e with h; cases h), (fun e => by simp only [runFreeAfterAccess] at e; injection e with h; cases h)⟩ (fun _ _ _ e => by cases e)
    (fun _ _ _ e => by cases e)
  have hc : (Step.access 1 (capAt 1) w6 none 0).ctx ≠ (Step.free 0 (capAt 1) 0 0).ctx :=
    fun e => by cases e
  exact not_stepHb_next rfl rfl hc hs

/-- Without the revoke edge (here: a free instead of the revoke) the p_out-shaped run races:
    the outside use of the shared cell is unordered with the end of the cell. -/
theorem runFreeAfterAccess_race :
    StepRace (State.empty fun _ => 0) runFreeAfterAccess 2 3 :=
  Or.inr (Or.inl ⟨capAt 1, capAt 1, rfl, rfl, rfl, rfl, by omega, runFreeAfterAccess_unordered⟩)

/-- With the revoke in place of the free, the revoke synchronisation edge orders the earlier
    outside access before the revoke. -/
theorem runRevokeAfterAccess_hb : StepHb runRevokeAfterAccess 2 3 := by
  refine StepHb.sync ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, capAt 1, w6, none, 0, 0, capAt 1, 0, rfl, rfl, rfl, rfl, ?_,
      ?_, ?_⟩)))))))))))⟩
  · intro hh
    cases hh
  · intro k hk c₀ d hh
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> cases hh
  · intro k h1 h2
    exact absurd h2 (by omega)

/-- A spawned program context `1` accesses through a shared handle, then context `0` revokes it
    without any other synchronisation: the revoke edge does not reach a spawned context. -/
def runSpawnAccessRevoke : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .spawn 0 1 0, .share 0 1 (capAt 1) 0,
   .access 1 (capAt 1) w6 none 0, .revoke 0 (capAt 1) 0]

/-- The spawned access and the revoke do not synchronise: the revoke edge requires that no step
    before the revoke spawns the accessing context, and step `1` spawns it. -/
theorem runSpawnAccessRevoke_not_sync : ¬ stepSync runSpawnAccessRevoke 3 4 := by
  have hi3 : runSpawnAccessRevoke[3]? = some (.access 1 (capAt 1) w6 none 0) := rfl
  have h4crash : runSpawnAccessRevoke[4]? ≠ some Step.crash :=
    fun hh => by simp only [runSpawnAccessRevoke] at hh; injection hh with h; cases h
  have h4crashWarm : runSpawnAccessRevoke[4]? ≠ some Step.crashWarm :=
    fun hh => by simp only [runSpawnAccessRevoke] at hh; injection hh with h; cases h
  have h4pre : ∀ c c' shp, runSpawnAccessRevoke[4]? ≠ some (Step.preempt c c' shp) :=
    fun c c' shp hh => by simp only [runSpawnAccessRevoke] at hh; injection hh with h; cases h
  rintro ⟨-, h⟩
  rcases h with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ |
    ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1, _, _, hr, _, _, _, _, _⟩ | ⟨c, c', _s, shp, hjp', _⟩ | ⟨_, _, _, _, h1, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, hnospawn, _⟩ | ⟨_, _, _, _, _, _, h1, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, h1, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, h1, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, h1, _, -, -, -, -⟩ | ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, _, _, h1, _, _⟩ |
      ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, h1, _⟩
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rcases h2 with h2 | h2 <;> first | exact h4crash h2 | exact h4crashWarm h2
  · rcases h1 with h1 | h1 <;> rw [hi3] at h1 <;> cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1; rw [show w6.order.releases = false from rfl] at hr; cases hr
  · exact h4pre c c' shp hjp'
  · rw [hi3] at h1; cases h1
  · rw [hi3] at hi; cases hi; exact hnospawn 1 (by omega) 0 0 rfl
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1
  · rw [hi3] at h1; cases h1

/-- The spawned access and the revoke are unordered. -/
theorem runSpawnAccessRevoke_unordered : ¬ StepHb runSpawnAccessRevoke 3 4 := by
  have hc : (Step.access 1 (capAt 1) w6 none 0).ctx ≠ (Step.revoke 0 (capAt 1) 0).ctx :=
    fun e => by cases e
  exact not_stepHb_next rfl rfl hc runSpawnAccessRevoke_not_sync

/-- A spawned program context's access before a revoke without synchronisation is a race: the
    revoke edge is reserved to outside parties. -/
theorem runSpawnAccessRevoke_race :
    StepRace (State.empty fun _ => 0) runSpawnAccessRevoke 3 4 :=
  Or.inr (Or.inl ⟨capAt 1, capAt 1, rfl, rfl, rfl, rfl, by omega,
    runSpawnAccessRevoke_unordered⟩)

end Gabbro.Core.Ref
