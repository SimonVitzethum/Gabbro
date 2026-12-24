module

public import Core.Trusted.Proofs.Memory.Order.LoneA
public import Core.Trusted.Proofs.Ref.Independent.Runs2

/-
  The revoke-edge refuters split out of `Runs2`: an outside access through a shared handle
  followed by a free races, while the same access followed by a revoke is ordered; a spawned
  program context's access before a revoke is not ordered by the revoke edge. And the refuter of
  reach.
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
      ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, h1, _⟩ | h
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
  · exact noDeviceSync rfl h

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

/-- A send outside an empty reach breaks only reach. -/
theorem indep_reach : IndependentLeg 21 := by
  refine ⟨reachDecl, unitPageHw, fun _ => 0, runProtocol, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := (h 0 _ rfl).2 _ rfl
    cases h1
  · have hctx : ∀ r ∈ runProtocol, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
    all_goals (try refine leakFree_of_all ?_)
    all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
    all_goals (try (intro i c key dest hi; rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> cases hi))
    all_goals first
      | exact True.intro
      | rfl
      | (intro _ h; cases h; done)
      | (intro h; cases h; done)
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
          by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ =>
          rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | exact faithfulAt_access_read rfl rfl rfl rfl rfl
      | exact faithfulAt_access_write rfl rfl rfl rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

end Gabbro.Core.Ref
