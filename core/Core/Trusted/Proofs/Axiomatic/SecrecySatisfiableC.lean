module

public import Core.Trusted.Proofs.Axiomatic.SecrecySatisfiableB
public import Core.Trusted.Axiomatic.FlowB
public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Refutable.SecrecyRefutable
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort

/-
  The matching of continuations over the ten prefixes of `SecrecySatisfiable`: every extension of a secret
  prefix is matched by an extension of its zeroed counter-prefix with the same timed inputs, transient
  starts, timed observations, shared timing cells and change list of enabled contexts, and conversely;
  over a zeroed prefix every extension matches itself. The extensions are the longer prefixes of the two
  runs; the other run's prefixes are excluded by their first event or by length.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref


/-- An execution whose first event is the answer of payload `1` does not extend one whose first event is
    the zeroed answer, once the latter is nonempty. -/
theorem not_extends_of_event0 {c s : Execution} (hc : c.event 0 = some (Ev.recv 0 ⟨0, 1, 0⟩))
    (hs : s.event 0 = some (Ev.recv 0 ⟨0, 1, 1⟩)) (hpos : 0 < c.size) : ¬ c.Extends s := by
  intro hcon
  have h0 := hcon.2.2.1 0 hpos
  rw [hs, hc] at h0
  have hm := Option.some.inj h0
  have hp := congrArg (fun e : Ev => match e with | .recv _ m => m.payload | _ => 0) hm
  cases hp

/-- The allocator pinning is symmetric in the two runs. -/
theorem sameAlloc_symm {x' x : Execution} (h : x'.SameAllocatorChoices x) :
    x.SameAllocatorChoices x' :=
  ⟨fun l l' r r' a b h1 h2 h3 => (h.1 l' l r' r b a h2 h1 h3.symm).symm,
    fun l l' r r' a b h1 h2 h3 => (h.2 l' l r' r b a h2 h1 h3.symm).symm⟩

/-- No allocation requests and no starts at all: the allocator pinning holds vacuously. -/
theorem sameAlloc_of_reqs_nil {x x' : Execution} (hx : x.allocRequests = [])
    (hs : x.spawnRequests = [] := by rfl) : x.SameAllocatorChoices x' := by
  constructor
  · intro l l' r r' a b h1 _ _
    rw [hx] at h1
    cases l <;> cases h1
  · intro l l' r r' a b h1 _ _
    rw [hs] at h1
    cases l <;> cases h1

/-- Every extension of a secret prefix, over the ten prefixes, is matched by an extension of its zeroed
    counter-prefix. -/
theorem secMatch1 {j : Nat} (hj : j ≤ 5) : ∀ z, secZeroE z → (secExec j).Extends z →
    ∃ z', secZeroE z' ∧ (zeroCounter j).Extends z' ∧ z'.SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      z'.SameAllocatorChoices z ∧
      z'.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 =
        z.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 ∧
      z'.noiseList = z.noiseList ∧
      z'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0)
          (fun _ => false) 0 =
        z.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0)
          (fun _ => false) 0 ∧
      z'.sharedSeen (fun _ => false) secWall = z.sharedSeen (fun _ => false) secWall ∧
      z'.enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 =
        z.enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 := by
  intro z hz hzext
  interval_cases j <;> simp only [secZeroE] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (exfalso; have hle := hzext.1; simp only [secExec, zeroExec, Execution.truncate, zeroCounter] at hle; omega) <;>
    try (exfalso; have h0 := hzext.2.2.1 0 (by dsimp only [secExec, zeroExec, Execution.truncate, zeroCounter]; omega);
         first
           | change some (Ev.recv 0 ⟨0, 1, 1⟩) = some (Ev.recv 0 ⟨0, 1, 0⟩) at h0
           | change some (Ev.recv 0 ⟨0, 1, 0⟩) = some (Ev.recv 0 ⟨0, 1, 1⟩) at h0
         have hm := Option.some.inj h0
         injection hm with _ hm
         injection hm with _ _ hp
         cases hp)
  all_goals first
    | exact ⟨zeroExec 0, (zeroExec_mem 0 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 0), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 0 (by omega))).symm, (enabledChangesB_zeroExec_zero).trans (enabledChangesB_secExec_zero).symm⟩
    | exact ⟨zeroExec 1, (zeroExec_mem 1 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 1), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 1 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 1) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 1) (by omega) (by omega))).symm⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 2 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 2) (by omega) (by omega))).symm⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 3 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 3) (by omega) (by omega))).symm⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 4 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 4) (by omega) (by omega))).symm⟩
    | exact ⟨zeroExec 3, (zeroExec_mem 3 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 3), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 5 (by omega))).symm, (enabledChangesB_zeroExec_top).trans (enabledChangesB_secExec_top).symm⟩
    | exact ⟨zeroExec 0, (zeroExec_mem 0 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 0), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 1, (zeroExec_mem 1 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 1), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 3, (zeroExec_mem 3 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 3), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).symm, rfl⟩







/-- Every extension of a zeroed counter-prefix is matched by an extension of the secret prefix. -/
theorem secMatch2 {j : Nat} (hj : j ≤ 5) : ∀ z', secZeroE z' → (zeroCounter j).Extends z' →
    ∃ z, secZeroE z ∧ (secExec j).Extends z ∧ z'.SameAllocatorChoices z ∧
      z'.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 =
        z.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 ∧
      z'.noiseList = z.noiseList ∧
      z'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0)
          (fun _ => false) 0 =
        z.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0)
          (fun _ => false) 0 ∧
      z'.sharedSeen (fun _ => false) secWall = z.sharedSeen (fun _ => false) secWall ∧
      z'.enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 =
        z.enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 := by
  intro z' hz hzext
  interval_cases j <;> simp only [secZeroE] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; have hle := hzext.1; simp only [secExec, zeroExec, Execution.truncate, zeroCounter] at hle; omega)
  all_goals try (exact absurd hzext (not_extends_of_event0 rfl rfl (by simp only [zeroCounter, zeroExec, secExec, Execution.truncate]; omega)))
  all_goals first
    | exact ⟨secExec 0, (secExec_mem 0 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (secExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_noiseList_eq (secExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (secExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), (secZeroE_sharedSeen (secExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨secExec 1, (secExec_mem 1 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (secExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_noiseList_eq (secExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (secExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), (secZeroE_sharedSeen (secExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨secExec 2, (secExec_mem 2 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (secExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_noiseList_eq (secExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (secExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), (secZeroE_sharedSeen (secExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨secExec 3, (secExec_mem 3 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (secExec_mem 3 (by omega)) (secExec_mem 3 (by omega)), secZeroE_noiseList_eq (secExec_mem 3 (by omega)) (secExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (secExec_mem 3 (by omega)) (secExec_mem 3 (by omega)), (secZeroE_sharedSeen (secExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 3 (by omega))).symm, rfl⟩
    | exact ⟨secExec 4, (secExec_mem 4 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (secExec_mem 4 (by omega)) (secExec_mem 4 (by omega)), secZeroE_noiseList_eq (secExec_mem 4 (by omega)) (secExec_mem 4 (by omega)), secZeroE_lowOutputs_eq (secExec_mem 4 (by omega)) (secExec_mem 4 (by omega)), (secZeroE_sharedSeen (secExec_mem 4 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 4 (by omega))).symm, rfl⟩
    | exact ⟨secExec 5, (secExec_mem 5 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (secExec_mem 5 (by omega)) (secExec_mem 5 (by omega)), secZeroE_noiseList_eq (secExec_mem 5 (by omega)) (secExec_mem 5 (by omega)), secZeroE_lowOutputs_eq (secExec_mem 5 (by omega)) (secExec_mem 5 (by omega)), (secZeroE_sharedSeen (secExec_mem 5 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 5 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 0, (zeroExec_mem 0 (by omega)), secExec_zero_extends rfl, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 1, (zeroExec_mem 1 (by omega)), secExec_zero_extends rfl, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), secExec_zero_extends rfl, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 3, (zeroExec_mem 3 (by omega)), secExec_zero_extends rfl, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).symm, rfl⟩
    | exact ⟨secExec 1, (secExec_mem 1 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 1 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 1) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 1) (by omega) (by omega))).symm⟩
    | exact ⟨secExec 2, (secExec_mem 2 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 2 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 2) (by omega) (by omega))).symm⟩
    | exact ⟨secExec 5, (secExec_mem 5 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 5 (by omega))).symm, (enabledChangesB_zeroExec_top).trans (enabledChangesB_secExec_top).symm⟩
    | exact ⟨secExec 3, (secExec_mem 3 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 3 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 3) (by omega) (by omega))).symm⟩
    | exact ⟨secExec 4, (secExec_mem 4 (by omega)), secExec_extends (by omega), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 4 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega))).trans ((enabledChangesB_secExec_mid (j := 4) (by omega) (by omega))).symm⟩

/-- Every extension of a zeroed prefix matches itself. -/
theorem zeroMatch {j : Nat} (hj : j ≤ 3) : ∀ w, secZeroE w → (zeroExec j).Extends w →
    ∃ w', secZeroE w' ∧ (zeroExec j).Extends w' ∧ w'.SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      w'.SameAllocatorChoices w ∧
      w'.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 =
        w.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 ∧
      w'.noiseList = w.noiseList ∧
      w'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0)
          (fun _ => false) 0 =
        w.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0)
          (fun _ => false) 0 ∧
      w'.sharedSeen (fun _ => false) secWall = w.sharedSeen (fun _ => false) secWall ∧
      w'.enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 =
        w.enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 := by
  intro w hw hwext
  interval_cases j <;> simp only [secZeroE] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; have hle := hwext.1; simp only [secExec, zeroExec, Execution.truncate, zeroCounter] at hle; omega)
  all_goals try (exact absurd hwext (not_extends_of_event0 rfl rfl (by simp only [zeroExec, Execution.truncate]; omega)))
  all_goals first
    | exact ⟨zeroExec 0, (zeroExec_mem 0 (by omega)), zeroExec_zero_extends rfl, (zeroExec_secretsZero 0), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 0 (by omega))).symm, (enabledChangesB_zeroExec_zero).trans (enabledChangesB_secExec_zero).symm⟩
    | exact ⟨zeroExec 1, (zeroExec_mem 1 (by omega)), zeroExec_zero_extends rfl, (zeroExec_secretsZero 1), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 1 (by omega))).symm, (enabledChangesB_zeroExec_mid (j := 1) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 1) (by omega) (by omega)).symm⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_zero_extends rfl, (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 2 (by omega))).symm, (enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 2) (by omega) (by omega)).symm⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_zero_extends rfl, (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 3 (by omega))).symm, (enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 3) (by omega) (by omega)).symm⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_zero_extends rfl, (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 4 (by omega))).symm, (enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 4) (by omega) (by omega)).symm⟩
    | exact ⟨zeroExec 3, (zeroExec_mem 3 (by omega)), zeroExec_zero_extends rfl, (zeroExec_secretsZero 3), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 5 (by omega))).symm, (enabledChangesB_zeroExec_top).trans (enabledChangesB_secExec_top).symm⟩
    | exact ⟨zeroExec 0, (zeroExec_mem 0 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 0), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 1, (zeroExec_mem 1 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 1), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 2), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).symm, rfl⟩
    | exact ⟨zeroExec 3, (zeroExec_mem 3 (by omega)), zeroExec_extends (by omega), (zeroExec_secretsZero 3), (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).symm, rfl⟩

/-- Noninterference over the ten prefixes, with a secret that changes the number of private ticks: the
    secret prefix of length `4` and its zeroed match of length `2` have the same timed inputs, transient
    starts, timed observations, shared timing cells and change list, while their lengths differ and the
    secret prefix is not itself secret-free. So the leg holds of this set, and no condition on the number
    of events and no per-step enabledness list can be part of it. -/
theorem noninterferentAt_secretSteps_erfuellbar :
    NoninterferentAt secZeroE secZeroE hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch)
        (fun _ => 0) (fun _ => false) (fun _ => false) secWall 0 ∧
      (secExec 4).size ≠ (zeroExec 2).size ∧ ¬ (secExec 4).SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      (secExec 4).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 =
        (zeroExec 2).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [secZeroE] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨zeroCounter 0, (zeroExec_mem 0 (by omega)), zeroExec_secretsZero 0, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 0 (by omega))).symm, (enabledChangesB_zeroExec_zero).trans (enabledChangesB_secExec_zero).symm, secMatch1 (j := 0) (by omega), fun z' h1 h2 _ => secMatch2 (j := 0) (by omega) z' h1 h2⟩
    · exact ⟨zeroCounter 1, (zeroExec_mem 1 (by omega)), zeroExec_secretsZero 1, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 1 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 1) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 1) (by omega) (by omega)).symm), secMatch1 (j := 1) (by omega), fun z' h1 h2 _ => secMatch2 (j := 1) (by omega) z' h1 h2⟩
    · exact ⟨zeroCounter 2, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 2 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 2) (by omega) (by omega)).symm), secMatch1 (j := 2) (by omega), fun z' h1 h2 _ => secMatch2 (j := 2) (by omega) z' h1 h2⟩
    · exact ⟨zeroCounter 3, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 3 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 3) (by omega) (by omega)).symm), secMatch1 (j := 3) (by omega), fun z' h1 h2 _ => secMatch2 (j := 3) (by omega) z' h1 h2⟩
    · exact ⟨zeroCounter 4, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 4 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 4) (by omega) (by omega)).symm), secMatch1 (j := 4) (by omega), fun z' h1 h2 _ => secMatch2 (j := 4) (by omega) z' h1 h2⟩
    · exact ⟨zeroCounter 5, (zeroExec_mem 3 (by omega)), zeroExec_secretsZero 3, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 5 (by omega))).symm, (enabledChangesB_zeroExec_top).trans (enabledChangesB_secExec_top).symm, secMatch1 (j := 5) (by omega), fun z' h1 h2 _ => secMatch2 (j := 5) (by omega) z' h1 h2⟩
    · exact ⟨zeroExec 0, (zeroExec_mem 0 (by omega)), zeroExec_secretsZero 0, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).symm, rfl, zeroMatch (j := 0) (by omega), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, hsame, h1, h2, h3, h4, h5⟩ := zeroMatch (j := 0) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, sameAlloc_symm hsame, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨zeroExec 1, (zeroExec_mem 1 (by omega)), zeroExec_secretsZero 1, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).symm, rfl, zeroMatch (j := 1) (by omega), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, hsame, h1, h2, h3, h4, h5⟩ := zeroMatch (j := 1) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, sameAlloc_symm hsame, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).symm, rfl, zeroMatch (j := 2) (by omega), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, hsame, h1, h2, h3, h4, h5⟩ := zeroMatch (j := 2) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, sameAlloc_symm hsame, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨zeroExec 3, (zeroExec_mem 3 (by omega)), zeroExec_secretsZero 3, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).symm, rfl, zeroMatch (j := 3) (by omega), (fun z' hz' hzext _ => by
      obtain ⟨z, hz, hext, -, hsame, h1, h2, h3, h4, h5⟩ := zeroMatch (j := 3) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, sameAlloc_symm hsame, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
  · show ¬ (4 : Nat) = 2
    omega
  · intro hz
    have hp := hz.1 0 0 ⟨0, 1, 1⟩ rfl (by intro hf; cases hf)
    change (1 : Nat) = 0 at hp
    cases hp
  · exact (enabledChangesB_secExec_mid (j := 4) (by omega) (by omega)).trans
      (enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).symm

/-- The allocator pinning is satisfiable: two empty executions make no allocation requests. -/
theorem sameAllocatorChoices_erfuellbar :
    ∃ x x' : Execution, x.SameAllocatorChoices x' :=
  ⟨allocRunA, allocRunB, sameAllocatorChoices_witness.2.1⟩

/-- An execution of the empty code exists over B: the empty execution (no events, every context's
    event list empty, no thread running) satisfies `ExecutionOf`, with the outside-preempt and
    outside-allocation pins holding vacuously. -/
theorem executionOf_erfuellbar :
    ∃ (code : Code) (hw : Hw) (outside device : Ctx → Bool) (clearance dom0 : Ctx → Nat)
      (x : Execution), ExecutionOf code hw outside device clearance dom0 x := by
  have enone : ∀ (k : Nat) (e : Ev),
      (Execution.ofList [] (fun _ => 0)).event k ≠ some e := by
    intro k e h
    change ([] : List Ev)[k]? = some e at h
    simp only [List.getElem?_nil] at h
    cases h
  have hsw : ∀ i j, Sw (Execution.ofList [] (fun _ => 0)) i j → i < j := by
    intro i j h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ := h
      exact hij
    · exact h.1
    · obtain ⟨_, _, _, _, hij, _, _, _, _⟩ := h
      exact hij
    · obtain ⟨_, _, _, _, _, hij⟩ := h
      exact hij
    · exact h.1
    · obtain ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _, _, _⟩ := h
      exact (enone i _ hi).elim
    · obtain ⟨_, _, _, _, _, hi, _, _, _, _, _, _, _⟩ := h
      exact (enone i _ hi).elim
    · obtain ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _, _, _⟩ := h
      exact (enone i _ hi).elim
    · obtain ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _, _, _⟩ := h
      exact (enone i _ hi).elim
    · obtain ⟨_, _, _, hnw, _⟩ := h
      exact hnw.2.2.2.1
    · obtain ⟨_, _, _, _, _, hpdr⟩ := h
      exact hpdr.2.2.2.1
    · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
      exact hij
  have hwf : (Execution.ofList [] (fun _ => 0)).WellFormed :=
    ofList_wf [] (fun _ => 0) hsw
  have hrun : Runtime (Execution.ofList [] (fun _ => 0)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro a b s g o l k p hcr
        rcases hcr with ⟨_, _, _, _, hev⟩ | ⟨_, _, _, _, _, hev⟩ <;> exact (enone a _ hev).elim
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hcr
        rcases hcr with ⟨_, _, _, _, hev⟩ | ⟨_, _, _, _, _, hev⟩ <;> exact (enone a _ hev).elim
    · intro a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb
      exact (enone a _ ha).elim
    · intro j h e a d _ hacc
      exact (enone j _ hacc).elim
    · intro j h e a d _ hacc
      exact (enone j _ hacc).elim
    · intro i j _ _ _ _ _ hacc
      exact (enone i _ hacc).elim
    · intro j h e a d hacc
      exact (enone j _ hacc).elim
    · intro k _ hk
      rcases hk with hk | hk <;> exact (enone k _ hk).elim
    · intro i j c c' l hi
      exact (enone i _ hi).elim
    · intro w1 w2 _ _ _ _ _ hi
      exact (enone w1 _ hi).elim
    · refine ⟨fun _ _ => False, fun _ => fun h => h, fun _ _ _ h => False.elim h, ?_, ?_, ?_, ?_⟩
      · intro i j hi
        obtain ⟨_, _, _, _, hev, _⟩ := hi
        exact (enone i _ hev).elim
      · intro i j hi
        obtain ⟨_, _, _, _, hev, _⟩ := hi
        exact (enone i _ hev).elim
      · intro j h e a d w v hj
        exact (enone j _ hj).elim
      · intro j h e a d v hj
        exact (enone j _ hj).elim
    · intro i _ _ _ _ _ _ _ _ _ hi
      exact (enone i _ hi).elim
    · intro j _ _ hj
      exact (enone j _ hj).elim
    · intro a _ _ _ ha
      exact (enone a _ ha).elim
    · intro w1 w2 _ _ hi
      exact (enone w1 _ hi).elim
  refine ⟨⟨fun _ => none, fun _ => 0⟩, hwZero, fun _ => false, fun _ => false, fun _ => 0,
    fun _ => 0, Execution.ofList [] (fun _ => 0), rfl, rfl, hwf, rfl, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l v hi
    exact (enone i _ hi).elim
  · intro i l v hi
    exact (enone i _ hi).elim
  · intro i l v hi
    exact (enone i _ hi).elim
  · intro i _ _ _ _ _ _ hi
    exact (enone i _ hi).elim
  · intro i _ _ _ hi
    exact (enone i _ hi).elim
  · intro i _ _ _ hi
    exact (enone i _ hi).elim
  · intro i l v hi
    exact (enone i _ hi).elim
  · intro i l v hi
    exact (enone i _ hi).elim
  · intro i _ _ _ hi
    exact (enone i _ hi).elim
  · intro i hi
    exact (enone i _ hi).elim
  · intro i hi
    exact (enone i _ hi).elim
  · intro i k v hi
    exact (enone i _ hi).elim
  · intro i hi
    exact (enone i _ hi).elim
  · intro i hi
    exact (enone i _ hi).elim
  · intro h
    cases h
  · intro i cell w hi
    exact (enone i _ hi).elim
  · intro i l hi
    exact (enone i _ hi).elim
  · intro i c d hi
    exact (enone i _ hi).elim
  · intro i d hi
    exact (enone i _ hi).elim
  · intro i l hi
    exact (enone i _ hi).elim
  · intro i h e v hi
    exact (enone i _ hi).elim
  · intro i h e hi
    exact (enone i _ hi).elim
  · intro c
    refine ⟨[], ⟨fun i e hi _ => (enone i e hi).elim, fun p hp => absurd hp List.not_mem_nil,
      List.Pairwise.nil⟩, ?_, ?_⟩
    · intro _
      refine ⟨Thread.done _, ?_, ?_, ?_⟩
      · intro _ p hp
        exact absurd hp List.not_mem_nil
      · intro j _ _ _ hj
        exact (enone j _ hj).elim
      · intro j _ _ _ hj
        exact (enone j _ hj).elim
    · intro h
      cases h
  · rfl


end Gabbro.Core.Axiomatic
