module

public import Core.Trusted.Proofs.Axiomatic.SecrecySatisfiableB
public import Core.Trusted.Axiomatic.FlowB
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
  fun l l' r r' a b h1 h2 h3 => (h l' l r' r b a h2 h1 h3.symm).symm

/-- No allocation requests at all: the allocator pinning holds vacuously. -/
theorem sameAlloc_of_reqs_nil {x x' : Execution} (hx : x.allocRequests = []) :
    x.SameAllocatorChoices x' := by
  intro l l' r r' a b h1 _ _
  rw [hx] at h1
  cases l <;> cases h1

/-- Every extension of a secret prefix, over the ten prefixes, is matched by an extension of its zeroed
    counter-prefix. -/
theorem secMatch1 {j : Nat} (hj : j ≤ 5) : ∀ z, secZeroE z → (secExec j).Extends z →
    ∃ z', secZeroE z' ∧ (zeroCounter j).Extends z' ∧ z'.SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      z'.SameAllocatorChoices z ∧
      z'.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 =
        z.lowInputs (fun _ => false) (fun _ => 0) secWall (fun _ => false) 0 ∧
      z'.noiseList = z.noiseList ∧
      z'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
          (fun _ => false) 0 =
        z.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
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
      z'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
          (fun _ => false) 0 =
        z.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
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
      w'.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
          (fun _ => false) 0 =
        w.lowOutputs hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0)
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
    NoninterferentAt secZeroE hwZero (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false)
        (fun _ => 0) (fun _ => false) (fun _ => false) secWall 0 ∧
      (secExec 4).size ≠ (zeroExec 2).size ∧ ¬ (secExec 4).SecretsZero (fun _ => false) (fun _ => 0) 0 ∧
      (secExec 4).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 =
        (zeroExec 2).enabledChangesB secZeroE (fun _ => false) secWall (fun _ => false) (fun _ => 0) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [secZeroE] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨zeroCounter 0, (zeroExec_mem 0 (by omega)), zeroExec_secretsZero 0, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (secExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 0 (by omega))).symm, (enabledChangesB_zeroExec_zero).trans (enabledChangesB_secExec_zero).symm, secMatch1 (j := 0) (by omega), secMatch2 (j := 0) (by omega)⟩
    · exact ⟨zeroCounter 1, (zeroExec_mem 1 (by omega)), zeroExec_secretsZero 1, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (secExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 1 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 1) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 1) (by omega) (by omega)).symm), secMatch1 (j := 1) (by omega), secMatch2 (j := 1) (by omega)⟩
    · exact ⟨zeroCounter 2, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 2 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 2) (by omega) (by omega)).symm), secMatch1 (j := 2) (by omega), secMatch2 (j := 2) (by omega)⟩
    · exact ⟨zeroCounter 3, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 3 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 3) (by omega) (by omega)).symm), secMatch1 (j := 3) (by omega), secMatch2 (j := 3) (by omega)⟩
    · exact ⟨zeroCounter 4, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (secExec_mem 4 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 4 (by omega))).symm, ((enabledChangesB_zeroExec_mid (j := 2) (by omega) (by omega)).trans (enabledChangesB_secExec_mid (j := 4) (by omega) (by omega)).symm), secMatch1 (j := 4) (by omega), secMatch2 (j := 4) (by omega)⟩
    · exact ⟨zeroCounter 5, (zeroExec_mem 3 (by omega)), zeroExec_secretsZero 3, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (secExec_mem 5 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (secExec_mem 5 (by omega))).symm, (enabledChangesB_zeroExec_top).trans (enabledChangesB_secExec_top).symm, secMatch1 (j := 5) (by omega), secMatch2 (j := 5) (by omega)⟩
    · exact ⟨zeroExec 0, (zeroExec_mem 0 (by omega)), zeroExec_secretsZero 0, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 0 (by omega)) (zeroExec_mem 0 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 0 (by omega))).symm, rfl, zeroMatch (j := 0) (by omega), (fun z' hz' hzext => by
      obtain ⟨z, hz, hext, -, hsame, h1, h2, h3, h4, h5⟩ := zeroMatch (j := 0) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, sameAlloc_symm hsame, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨zeroExec 1, (zeroExec_mem 1 (by omega)), zeroExec_secretsZero 1, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 1 (by omega)) (zeroExec_mem 1 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 1 (by omega))).symm, rfl, zeroMatch (j := 1) (by omega), (fun z' hz' hzext => by
      obtain ⟨z, hz, hext, -, hsame, h1, h2, h3, h4, h5⟩ := zeroMatch (j := 1) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, sameAlloc_symm hsame, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨zeroExec 2, (zeroExec_mem 2 (by omega)), zeroExec_secretsZero 2, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 2 (by omega)) (zeroExec_mem 2 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 2 (by omega))).symm, rfl, zeroMatch (j := 2) (by omega), (fun z' hz' hzext => by
      obtain ⟨z, hz, hext, -, hsame, h1, h2, h3, h4, h5⟩ := zeroMatch (j := 2) (by omega) z' hz' hzext
      exact ⟨z, hz, hext, sameAlloc_symm hsame, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)⟩
    · exact ⟨zeroExec 3, (zeroExec_mem 3 (by omega)), zeroExec_secretsZero 3, (sameAlloc_of_reqs_nil rfl), secZeroE_lowInputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_noiseList_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), secZeroE_lowOutputs_eq (zeroExec_mem 3 (by omega)) (zeroExec_mem 3 (by omega)), (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).trans (secZeroE_sharedSeen (zeroExec_mem 3 (by omega))).symm, rfl, zeroMatch (j := 3) (by omega), (fun z' hz' hzext => by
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

/-- The outside answer of the two-context witness below: question `7`, label `8`, payload `42`. -/
def witMsg : Msg := ⟨7, 8, 42⟩

/-- The handle the outside party grants in the witness. -/
def witHandle : Cap := ⟨4096, 0, true⟩

/-- The witness code: `pick` handle register `0` by index register `1`, then `store` through it. -/
def witCode : Code := ⟨fun pc => match pc with
  | 0 => some (.pick 0 1)
  | 1 => some (.store 0 2 3 .rlx 0 0 none)
  | _ => none, fun _ => 0⟩

/-- The reference states of the witness: empty, after the outside answer arrives, after the grant. -/
def witRef0 : State := State.empty (fun _ => 0) none
def witRef1 : State := { witRef0 with received := [(1, witMsg)] }
def witRef2 : State := { witRef1 with held := fun c => if c = 0 then [witHandle] else [] }

/-- The witness controls before the pick: every context at its entry. -/
def witCtl0 : Ctx → Ctl := fun c => Ctl.init witCode c

/-- The witness states `u₀` (start), `u₁` (answer received), `u₂` (grant done). -/
def witU0 : CSys := ⟨witRef0, witCtl0, fun _ => 0, []⟩
def witU1 : CSys := ⟨witRef1, witCtl0, fun _ => 0, []⟩
def witU2 : CSys := ⟨witRef2, witCtl0, fun _ => 0, []⟩

/-- After the pick: context `0` at the store, holding the granted handle in register `0`. -/
def witCtl3 : Ctx → Ctl := fun c => if c = 0 then
  { witCtl0 0 with pc := 1, cap := fun r => if r = 0 then witHandle else noCap } else witCtl0 c

/-- After the store: context `0` past it. -/
def witCtl4 : Ctx → Ctl := fun c => if c = 0 then
  { witCtl0 0 with pc := 2, cap := fun r => if r = 0 then witHandle else noCap } else witCtl0 c

def witU3 : CSys := ⟨witRef2, witCtl3, fun _ => 0, []⟩
def witU4 : CSys := ⟨witRef2, witCtl4, fun _ => 0, []⟩

/-- The witness steps: outside receive, outside grant (shape `8`), pick, store. -/
def witEv1 : CEv := .env (.recv 1 witMsg)
def witEv2 : CEv := .env (.grant 1 0 witHandle none 8)
def witEv3 : CEv := .act 0 none false 0 0 0 false

/-- The witness step relation: the four transitions above, in order, and no others. -/
def witStep : CSys → Option CEv → CSys → Prop := fun u e u' =>
  (u = witU0 ∧ e = some witEv1 ∧ u' = witU1) ∨ (u = witU1 ∧ e = some witEv2 ∧ u' = witU2) ∨
  (u = witU2 ∧ e = some witEv3 ∧ u' = witU3) ∨ (u = witU3 ∧ e = some witEv3 ∧ u' = witU4)

/-- In the witness, context `1` is the outside party. -/
def witOutside : Ctx → Bool := fun c => decide (c = 1)

/-- The witness states are pairwise distinct where the trace characterisation needs it. -/
theorem witU0_ne_U1 : witU0 ≠ witU1 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU0_ne_U2 : witU0 ≠ witU2 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU1_ne_U2 : witU1 ≠ witU2 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.held 0) h
  change ([] : List Cap) = [witHandle] at h2
  cases h2

theorem witU2_ne_U3 : witU2 ≠ witU3 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 1 at h2
  cases h2

theorem witU3_ne_U4 : witU3 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (1 : Nat) = 2 at h2
  cases h2

theorem witU0_ne_U3 : witU0 ≠ witU3 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU1_ne_U3 : witU1 ≠ witU3 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 1 at h2
  cases h2

theorem witU2_ne_U4 : witU2 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 2 at h2
  cases h2

theorem witU0_ne_U4 : witU0 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => u.ref.received) h
  change ([] : List (Ctx × Msg)) = [(1, witMsg)] at h2
  cases h2

theorem witU1_ne_U4 : witU1 ≠ witU4 := by
  intro h
  have h2 := congrArg (fun u : CSys => (u.ctl 0).pc) h
  change (0 : Nat) = 2 at h2
  cases h2

/-- Traces of the witness from `witU1`: the remaining three transitions, in order, and no others. -/
theorem witTraceFrom1 {tr : List (Option CEv × CSys)} (h : Trace witStep witU1 tr) :
    tr = [] ∨ tr = [(some witEv2, witU2)] ∨
      tr = [(some witEv2, witU2), (some witEv3, witU3)] ∨
      tr = [(some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] := by
  cases h with
  | nil => exact Or.inl rfl
  | cons hstep htail =>
    rcases hstep with ⟨hu, -, -⟩ | ⟨-, he, hu⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩
    · exact absurd hu.symm witU0_ne_U1
    · subst hu
      subst he
      cases htail with
      | nil => exact Or.inr (Or.inl rfl)
      | cons hstep2 htail2 =>
        rcases hstep2 with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨-, he, hu⟩ | ⟨hu, -, -⟩
        · exact absurd hu.symm witU0_ne_U2
        · exact absurd hu.symm witU1_ne_U2
        · subst hu
          subst he
          cases htail2 with
          | nil => exact Or.inr (Or.inr (Or.inl rfl))
          | cons hstep3 htail3 =>
            rcases hstep3 with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨-, he, hu⟩
            · exact absurd hu.symm witU0_ne_U3
            · exact absurd hu.symm witU1_ne_U3
            · exact absurd hu.symm witU2_ne_U3
            · subst hu
              subst he
              cases htail3 with
              | nil => exact Or.inr (Or.inr (Or.inr rfl))
              | cons hstep4 _ =>
                rcases hstep4 with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩
                · exact absurd hu.symm witU0_ne_U4
                · exact absurd hu.symm witU1_ne_U4
                · exact absurd hu.symm witU2_ne_U4
                · exact absurd hu.symm witU3_ne_U4
        · exact absurd hu.symm (Ne.symm witU2_ne_U3)
    · exact absurd hu.symm (Ne.symm witU1_ne_U2)
    · exact absurd hu.symm (Ne.symm witU1_ne_U3)

/-- Traces of the witness from `witU0`: the four transitions in order, and no others. -/
theorem witTraceFrom0 {tr : List (Option CEv × CSys)} (h : Trace witStep witU0 tr) :
    tr = [] ∨ tr = [(some witEv1, witU1)] ∨ tr = [(some witEv1, witU1), (some witEv2, witU2)] ∨
      tr = [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] ∨
      tr = [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] := by
  cases h with
  | nil => exact Or.inl rfl
  | cons hstep htail =>
    rcases hstep with ⟨-, he, hu⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩
    · subst hu
      subst he
      rcases witTraceFrom1 htail with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd hu witU0_ne_U1
    · exact absurd hu witU0_ne_U2
    · exact absurd hu witU0_ne_U3

/-- The current-answers leg over A, satisfiable by the concrete two-context witness: the outside
    party `1` receives an answer and grants a handle (shape `8`); context `0` picks it and stores
    through it. The store's only answer dependence is that outside answer, current at `1` as its
    newest received answer for its question. -/
theorem answersCurrent_erfuellbar :
    ∃ (step : CSys → Option CEv → CSys → Prop) (code : Code) (u₀ : CSys) (outside : Ctx → Bool),
      AnswersCurrent step code u₀ outside :=
  ⟨witStep, witCode, witU0, witOutside, by
    intro tr htr k c r v d cell w rd ins hact hins
    rcases witTraceFrom0 htr with rfl | rfl | rfl | rfl | rfl
    · simp only [List.getElem?_nil, Option.map_none] at hact
      cases hact
    · have hk : k < 1 := by
        by_contra hc
        push_neg at hc
        have hnone : ([(some witEv1, witU1)] : List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
      cases hact
    · have hk : k < 2 := by
        by_contra hc
        push_neg at hc
        have hnone :
            ([(some witEv1, witU1), (some witEv2, witU2)] : List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      · simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
        cases hact
      · simp only [witEv2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
    · have hk : k < 3 := by
        by_contra hc
        push_neg at hc
        have hnone :
            ([(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] :
              List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      · simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
        cases hact
      · simp only [witEv2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
      · simp only [witEv3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
        have hins2 : ins = .pick 0 1 := by
          have h2 : witCode.instr ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2).ctl 0).pc =
              some (.pick 0 1) := rfl
          exact (Option.some.inj (h2.symm.trans hins)).symm
        subst hins2
        intro m hm
        have hdeps : ((shadowOf witCode witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2 0).at
            ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2).ctl 0).pc).deps
            (.pick 0 1) (fun rr => (((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3)] 2).ctl 0).msg rr).toList) =
            ([] : List Msg) := rfl
        rw [hdeps] at hm
        cases hm
    · have hk : k < 4 := by
        by_contra hc
        push_neg at hc
        have hnone :
            ([(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)] :
              List (Option CEv × CSys))[k]? = none :=
          List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
        rw [hnone] at hact
        cases hact
      interval_cases k
      · simp only [witEv1, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hact
        cases hact
      · simp only [witEv2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
      · simp only [witEv3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
        have hins2 : ins = .pick 0 1 := by
          have h2 : witCode.instr ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2).ctl 0).pc = some (.pick 0 1) := rfl
          exact (Option.some.inj (h2.symm.trans hins)).symm
        subst hins2
        intro m hm
        have hdeps : ((shadowOf witCode witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2 0).at ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2).ctl 0).pc).deps (.pick 0 1) (fun rr => (((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              2).ctl 0).msg rr).toList) = ([] : List Msg) := rfl
        rw [hdeps] at hm
        cases hm
      · simp only [witEv3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hact
        cases hact
        have hins2 : ins = .store 0 2 3 .rlx 0 0 none := by
          have h2 : witCode.instr ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3).ctl 0).pc = some (.store 0 2 3 .rlx 0 0 none) := rfl
          exact (Option.some.inj (h2.symm.trans hins)).symm
        subst hins2
        intro m hm
        have hdeps : ((shadowOf witCode witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3 0).at ((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3).ctl 0).pc).deps (.store 0 2 3 .rlx 0 0 none) (fun rr => (((preState witU0
              [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
              3).ctl 0).msg rr).toList) = [witMsg] := rfl
        rw [hdeps] at hm
        have hm2 : m = witMsg := List.mem_singleton.mp hm
        subst hm2
        refine ⟨1, ?_⟩
        show takenBy witOutside witCode witU0
          [(some witEv1, witU1), (some witEv2, witU2), (some witEv3, witU3), (some witEv3, witU4)]
          3 1 witMsg.qid = some witMsg
        rfl⟩

/-- The current-answers leg over B is satisfiable: over the empty set of executions it holds
    vacuously (every context's visits are then absent, so no effect is judged). -/
def witBMsg : Message := ⟨7, 8, 42⟩
def witBHandle : Handle := ⟨4096, 0, true⟩

def witBX : Execution := Execution.ofList [
  .recv 1 witBMsg,
  .grant 1 0 witBHandle none 8,
  .tick 0 0 true,
  .touch 0 0 0,
  .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0,
  .tick 0 0 false,
  .touch 0 0 0] (fun _ => 0)

theorem witBEvent {k : Nat} {e : Ev} (h : witBX.event k = some e) :
    (k = 0 ∧ e = .recv 1 witBMsg) ∨ (k = 1 ∧ e = .grant 1 0 witBHandle none 8) ∨
    (k = 2 ∧ e = .tick 0 0 true) ∨ (k = 3 ∧ e = .touch 0 0 0) ∨
    (k = 4 ∧ e = .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0) ∨
    (k = 5 ∧ e = .tick 0 0 false) ∨ (k = 6 ∧ e = .touch 0 0 0) := by
  by_cases hk : k < 7
  · interval_cases k <;> simp only [witBX, Execution.ofList, List.getElem?_cons_zero,
      List.getElem?_cons_succ] at h
    · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩)))))
  · have hnone : witBX.event k = none := by
      show ([.recv 1 witBMsg, .grant 1 0 witBHandle none 8, .tick 0 0 true, .touch 0 0 0,
        .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0,
        .tick 0 0 false, .touch 0 0 0] : List Ev)[k]? = none
      rw [List.getElem?_eq_none]
      simp only [List.length_cons, List.length_nil]
      omega
    rw [hnone] at h
    cases h

theorem witBSw {i j : Nat} (h : Sw witBX i j) : i < j := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ := h
    exact hij
  · exact h.1
  · obtain ⟨_, _, _, _, hij, _, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, hij⟩ := h
    exact hij
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, hnw, _⟩ := h
    exact hnw.2.2.2.1

theorem witBHb {a b : Nat} (h : Hb witBX a b) : a < b := by
  induction h with
  | po hpo => exact hpo.1
  | sw hsw => exact witBSw hsw
  | trans _ _ ih1 ih2 => exact lt_trans ih1 ih2

/-- Context `0`'s events in the witness execution, in order. -/
def witBEv0 : List (Nat × Ev) := [(2, .tick 0 0 true), (3, .touch 0 0 0),
  (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0),
  (5, .tick 0 0 false), (6, .touch 0 0 0)]

theorem witBEventsOf0 {evs : List (Nat × Ev)} (h : witBX.EventsOf 0 evs) : evs = witBEv0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmem : ∀ p ∈ evs, p ∈ witBEv0 := by
    intro p hp
    obtain ⟨hev, hctx⟩ := h2 p hp
    rcases witBEvent hev with ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ |
      ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩
    · have hp2 : p = (0, .recv 1 witBMsg) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨h01, -⟩ | hcr
      · cases h01
      · cases hcr
    · have hp2 : p = (1, .grant 1 0 witBHandle none 8) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨h01, -⟩ | hcr
      · cases h01
      · cases hcr
    · have hp2 : p = (2, .tick 0 0 true) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_self
    · have hp2 : p = (3, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have hp2 : p = (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0) :=
        Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have hp2 : p = (5, .tick 0 0 false) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · have hp2 : p = (6, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hsuper : ∀ p ∈ witBEv0, p ∈ evs := by
    intro p hp
    simp only [witBEv0, List.mem_cons, List.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp | hp
    · obtain rfl := hp
      exact h1 2 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl := hp
      exact h1 3 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl := hp
      exact h1 4 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · obtain rfl := hp
      exact h1 5 _ rfl (Or.inl ⟨rfl, rfl⟩)
    · rcases hp with hp | hp
      · obtain rfl := hp
        exact h1 6 _ rfl (Or.inl ⟨rfl, rfl⟩)
      · cases hp
  have hnodup : ∀ {l : List (Nat × Ev)}, l.Pairwise (fun p q => Hb witBX p.1 q.1) → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons p ps ih =>
      intro hpair
      rw [List.pairwise_cons] at hpair
      rw [List.nodup_cons]
      exact ⟨fun hp => absurd (witBHb (hpair.1 p hp)) (lt_irrefl _), ih hpair.2⟩
  have hpair : evs.Pairwise (fun p q => p.1 < q.1) :=
    h3.imp (fun h => witBHb h)
  have hpair0 : witBEv0.Pairwise (fun p q => p.1 < q.1) := by
    simp only [witBEv0, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | hx <;> first | omega | cases hx
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hx
      rcases hx with rfl | rfl | rfl | hx <;> first | omega | cases hx
    · intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hx
      rcases hx with rfl | rfl | hx <;> first | omega | cases hx
    · intro x hx
      simp only [List.mem_singleton] at hx
      obtain rfl := hx
      omega
    · intro x hx
      exact absurd hx List.not_mem_nil
  have hirr : Std.Irrefl (fun p q : Nat × Ev => p.1 < q.1) :=
    ⟨fun a h => (lt_irrefl a.1 h).elim⟩
  exact List.Subset.antisymm_of_pairwise hpair hpair0 hmem hsuper

theorem witBEventsOfNe {c : Nat} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {evs : List (Nat × Ev)}
    (h : witBX.EventsOf c evs) : evs = [] := by
  obtain ⟨-, h2, -⟩ := h
  cases evs with
  | nil => rfl
  | cons p ps =>
    have hp : p ∈ p :: ps := List.mem_cons_self
    obtain ⟨hev, hctx⟩ := h2 p hp
    rcases witBEvent hev with ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ |
      ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩
    · have hp2 : p = (0, .recv 1 witBMsg) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr
      · exact absurd hcc.symm hc1
      · cases hcr
    · have hp2 : p = (1, .grant 1 0 witBHandle none 8) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr
      · exact absurd hcc.symm hc1
      · cases hcr
    · have hp2 : p = (2, .tick 0 0 true) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr
      · exact absurd hcc.symm hc0
      · cases hcr
    · have hp2 : p = (3, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr
      · exact absurd hcc.symm hc0
      · cases hcr
    · have hp2 : p = (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0) :=
        Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr
      · exact absurd hcc.symm hc0
      · cases hcr
    · have hp2 : p = (5, .tick 0 0 false) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr
      · exact absurd hcc.symm hc0
      · cases hcr
    · have hp2 : p = (6, .touch 0 0 0) := Prod.ext hk he
      subst hp2
      rcases hctx with ⟨hcc, -⟩ | hcr
      · exact absurd hcc.symm hc0
      · cases hcr

def witBProps (sh : Shadow Nat) : Prop :=
  sh.capAns 0 = [0] ∧ sh.ans 2 = [] ∧ sh.ans 3 = [] ∧ sh.ctl = []

def witBP (t : TCtl) (sh : Shadow Nat) (evs : List (Nat × Ev)) : Prop :=
  (t = TCtl.init witCode 0 ∧ sh = Shadow.empty ∧ evs = witBEv0) ∨
  (t.pc = 1 ∧ (∃ p, t.owed = some p ∧ p.ins = .pick 0 1 ∧ p.ticked = false) ∧
    witBProps sh ∧ evs = witBEv0) ∨
  (t.pc = 1 ∧ (∃ p, t.owed = some p ∧ p.ins = .pick 0 1 ∧ p.ticked = true) ∧
    witBProps sh ∧ evs = [(3, .touch 0 0 0), (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)]) ∨
  (t.pc = 1 ∧ t.owed = none ∧ witBProps sh ∧
    evs = [(4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)]) ∨
  (t.pc = 2 ∧ (∃ p, t.owed = some p ∧ p.ins = .store 0 2 3 .rlx 0 0 none ∧ p.ticked = false) ∧
    witBProps sh ∧ evs = [(5, .tick 0 0 false), (6, .touch 0 0 0)]) ∨
  (t.pc = 2 ∧ (∃ p, t.owed = some p ∧ p.ins = .store 0 2 3 .rlx 0 0 none ∧ p.ticked = true) ∧
    witBProps sh ∧ evs = [(6, .touch 0 0 0)]) ∨
  (t.pc = 2 ∧ t.owed = none ∧ witBProps sh ∧ evs = [])

def witBQ (u : TCtl) (sh' : Shadow Nat) (rest : List (Nat × Ev)) : Prop :=
  (rest = witBEv0 ∧ (u.pc = 0 ∨ u.pc = 1)) ∨
  (rest = [(3, .touch 0 0 0), (4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)] ∧ u.pc = 1) ∨
  (rest = [(4, .access witBHandle ⟨0, .write, 4096, .rlx, 0, none, 0, 0, 0⟩ none 0),
      (5, .tick 0 0 false), (6, .touch 0 0 0)] ∧ u.pc = 1 ∧ u.owed = none ∧ witBProps sh') ∨
  (rest = [(5, .tick 0 0 false), (6, .touch 0 0 0)] ∧ u.pc = 2) ∨
  (rest = [(6, .touch 0 0 0)] ∧ u.pc = 2) ∨
  (rest = [] ∧ u.pc = 2 ∧ u.owed = none ∧ witBProps sh')

theorem witBPlantProps (upto : Nat) (sh : Shadow Nat) :
    (Shadow.plantTo witBX witCode hwZero witOutside 0 upto sh).capAns = sh.capAns ∧
    (Shadow.plantTo witBX witCode hwZero witOutside 0 upto sh).ans = sh.ans ∧
    (Shadow.plantTo witBX witCode hwZero witOutside 0 upto sh).ctl = sh.ctl := by
  induction upto generalizing sh with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have hstep : Shadow.plantTo witBX witCode hwZero witOutside 0 (n + 1) sh =
        (fun s j => if s.faultsTo ≤ j then
          match witBX.event j with
          | some (.fault l v) => { s with memAns := fun w => if w = l then [witBX.size] else s.memAns w, faultsTo := j + 1 }
          | some e => if e.shapeCarrying && decide (e.ctx ≠ 0) then
              { s with faultsTo := j + 1, shape := s.shape ||| e.shapeContrib, shapeAns := s.shapeAns ++ recvIdxTo witBX witCode hwZero witOutside e.ctx j }
            else { s with faultsTo := j + 1 }
          | none => { s with faultsTo := j + 1 }
          else s) (Shadow.plantTo witBX witCode hwZero witOutside 0 n sh) n := by
      simp only [Shadow.plantTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    rw [hstep]
    dsimp only
    obtain ⟨h1, h2, h3⟩ := ih sh
    split
    · cases h : witBX.event n with
      | none => exact ⟨h1, h2, h3⟩
      | some e =>
        cases e <;> first
          | exact ⟨h1, h2, h3⟩
          | (simp only [apply_ite]; split <;> exact ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, h3⟩

theorem witBStages {t : TCtl} {sh : Shadow Nat} {evs : List (Nat × Ev)} {u : TCtl}
    {sh' : Shadow Nat} {rest : List (Nat × Ev)}
    (h : ShadowVisits witBX witCode hwZero witOutside 0 t sh evs u sh' rest) :
    witBP t sh evs → witBQ u sh' rest := by
  induction h with
  | here _ =>
    intro hp
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨hpc, _, _, rfl⟩ | ⟨hpc, _, _, rfl⟩ | ⟨hpc, howed, hprops, rfl⟩ |
      ⟨hpc, _, _, rfl⟩ | ⟨hpc, _, _, rfl⟩ | ⟨hpc, howed, hprops, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr hpc⟩
    · exact Or.inr (Or.inl ⟨rfl, hpc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hpc, howed, hprops⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hpc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hpc⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hpc, howed, hprops⟩))))
  | silent dm0 w0 howed0 hins0 hsil _ hsub ih =>
    intro hp
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, -, -⟩ |
      ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, -, -⟩
    · cases hins0
      cases hsil
      have hev0 : witBX.event 0 = some (.recv 1 witBMsg) := rfl
      have hev1 : witBX.event 1 = some (.grant 1 0 witBHandle none 8) := rfl
      have hrecv : recvIdxTo witBX witCode hwZero witOutside 1 1 = [0] := by
        simp only [recvIdxTo, List.range_one, List.filterMap_cons, List.filterMap_nil, hev0]
        have hcond : (1 = 1 ∧ TakenByB witBX witCode hwZero witOutside 1 witBMsg.qid 0 1) :=
          ⟨rfl, Or.inl ⟨rfl, witBMsg, rfl, rfl, fun r msg hr _ _ => by
            interval_cases r
            exact Nat.le_refl 0⟩⟩
        rw [if_pos hcond]
      have hplant : Shadow.plantTo witBX witCode hwZero witOutside 0 2 Shadow.empty =
          { Shadow.empty with faultsTo := 2, shape := 8, shapeAns := [0] } := by
        simp only [show List.range 2 = [0, 1] from rfl, Shadow.plantTo, Shadow.empty, Ev.ctx,
          List.foldl_cons, List.foldl_nil, hev0, hev1, Ev.shapeCarrying, Ev.shapeContrib, hrecv,
          show decide ((1 : Nat) ≠ 0) = true from rfl]
        rfl
      refine ih (Or.inr (Or.inl ⟨rfl, ⟨_, rfl, rfl, rfl⟩, ?_, rfl⟩))
      simp only [ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.inAns, Shadow.ctlAns,
        Shadow.at, show nextIndex witBX witBEv0 = 2 from rfl, hplant, tookB, freeLabB,
        Instr.memWords, Instr.memAddr]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
      cases hsil
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
  | emit dm0 w0 howed0 hins0 hem _ hsub ih =>
    intro hp
    rcases hp with ⟨rfl, rfl, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, hprops, hev⟩ |
      ⟨hpc, howed, -, -⟩ | ⟨hpc, howed, -, -⟩ | ⟨hpc, -, -, -⟩
    · cases hins0
      cases hem
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
      cases hem
      injection hev with _ htail
      subst htail
      refine ih (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [TCtl.next]; change _ + 1 = 2; rw [show ∀ l : TCtl, (TCtl.atJoin witCode.joinAt l).pc = l.pc from fun l => rfl, hpc], ⟨_, rfl, rfl, rfl⟩, ?_, rfl⟩)))))
      obtain ⟨hcap, hans2, hans3, hctl⟩ := hprops
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some,
          Option.toList_some, (witBPlantProps _ _).1, hcap]
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some, Option.toList_some, (witBPlantProps _ _).2.1, hans2]
        try split <;> simp only [(witBPlantProps _ _).2.1, hans2]
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some, Option.toList_some, (witBPlantProps _ _).2.1, hans3]
        try split <;> simp only [(witBPlantProps _ _).2.1, hans3]
      · simp only [ShadowVisits.clearForEv, ShadowVisits.clearFor, Shadow.step, Instr.flow, Shadow.at,
          List.mem_nil_iff, if_false, Instr.memWords, Instr.memAddr, Option.map_some,
          Option.toList_some, (witBPlantProps _ _).2.2, hctl]
        try split <;> simp only [(witBPlantProps _ _).2.2, List.filter_nil, hctl]
        try rfl
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · obtain ⟨p, hp1, -, -⟩ := howed
      rw [hp1] at howed0
      cases howed0
    · rw [hpc] at hins0
      cases hins0
  | tick ht1 ht2 _ hsub ih =>
    intro hp
    rcases hp with ⟨rfl, rfl, -⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩
    · cases ht1
    · obtain ⟨p, hp1, hpins, -⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      refine ih (Or.inr (Or.inr (Or.inl ⟨hpc, ⟨_, rfl, hpins, rfl⟩, hprops, ?_⟩)))
      have h2 := congrArg List.tail hev
      simpa only [witBEv0, List.tail_cons] using h2
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · rw [howed] at ht1
      cases ht1
    · obtain ⟨p, hp1, hpins, -⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      refine ih (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [hpc], ⟨_, rfl, hpins, rfl⟩, hprops, ?_⟩))))))
      have h2 := congrArg List.tail hev
      simpa only [List.tail_cons] using h2
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · rw [howed] at ht1
      cases ht1
  | touch ht1 ht2 hsub ih =>
    intro hp
    rcases hp with ⟨rfl, rfl, -⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ | ⟨hpc, howed, hprops, hev⟩ |
      ⟨hpc, howed, hprops, hev⟩
    · cases ht1
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · refine ih (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, rfl, hprops, ?_⟩))))
      have h2 := congrArg List.tail hev
      simpa only [List.tail_cons] using h2
    · rw [howed] at ht1
      cases ht1
    · obtain ⟨p, hp1, -, hticked⟩ := howed
      obtain rfl := Option.some.inj (ht1.symm.trans hp1)
      rw [hticked] at ht2
      cases ht2
    · refine ih (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, rfl, hprops, ?_⟩))))))
      have h2 := congrArg List.tail hev
      simpa only [List.tail_cons] using h2
    · rw [howed] at ht1
      cases ht1
  | spec _ _ _ _ _ _ =>
    intro hp
    rcases hp with ⟨-, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | answer _ =>
    intro hp
    rcases hp with ⟨-, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | crash _ =>
    intro hp
    rcases hp with ⟨-, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | glitch _ _ _ =>
    intro hp
    rcases hp with ⟨-, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev
  | stopCrash _ _ _ _ _ _ =>
    intro hp
    rcases hp with ⟨-, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ |
      ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ | ⟨-, -, -, hev⟩ <;>
      first
        | (simp only [witBEv0] at hev; injection hev with hhead _; cases hhead)
        | cases hev

theorem answersCurrentB_erfuellbar :
    ∃ (E : Execution → Prop) (code : Code) (hw : Hw) (outside : Ctx → Bool),
      AnswersCurrentB E code hw outside := by
  refine ⟨fun x => x = witBX, witCode, hwZero, witOutside, ?_, ?_⟩
  · intro x hx c evs u sh i e rest ins w t' hout hev hderiv howed hins hemit j hj
    subst hx
    have hc1 : c ≠ 1 := by
      intro hcc
      subst hcc
      change witOutside 1 = false at hout
      cases hout
    by_cases hc0 : c = 0
    · subst hc0
      have hq := witBStages hderiv (Or.inl ⟨rfl, rfl, witBEventsOf0 hev⟩)
      rcases hq with ⟨hrest, hpc⟩ | ⟨hrest, hpc⟩ | ⟨hrest, hpc, -, hprops⟩ | ⟨hrest, hpc⟩ |
        ⟨hrest, hpc⟩ | ⟨hrest, -, -, -⟩
      · simp only [witBEv0] at hrest
        injection hrest with hhead _
        cases hhead
        rcases hpc with hpc | hpc
        · rw [hpc] at hins
          cases hins
          cases hemit
        · rw [hpc] at hins
          cases hins
          cases hemit
      · injection hrest with hhead _
        cases hhead
        rw [hpc] at hins
        cases hins
        cases hemit
      · injection hrest with hhead _
        cases hhead
        obtain ⟨hcap, hans2, hans3, hctl⟩ := hprops
        have hins2 : ins = .store 0 2 3 .rlx 0 0 none := by
          rw [hpc] at hins
          exact (Option.some.inj hins).symm
        subst hins2
        simp only [Shadow.deps, Instr.effect, Shadow.inAns, Instr.flow, Shadow.at, Shadow.ctlAns,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_nil,
          Option.toList_none, if_true, hcap, hans2, hans3, hctl] at hj
        have hj0 : j = 0 := by simpa only [List.mem_singleton, List.nil_append, List.append_nil] using hj
        subst hj0
        refine Or.inr ⟨1, witBMsg, rfl, Or.inl ⟨rfl, witBMsg, rfl, rfl, ?_⟩⟩
        intro r msg hr hev2 _
        by_cases hr0 : r = 0
        · subst hr0
          omega
        · interval_cases r
          · exact absurd hr0 (by decide)
          · simp only [witBX, Execution.ofList, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hev2
            cases hev2
          · simp only [witBX, Execution.ofList, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hev2
            cases hev2
          · simp only [witBX, Execution.ofList, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hev2
            cases hev2
      · rw [hpc] at hins
        cases hins
      · rw [hpc] at hins
        cases hins
      · cases hrest
    · have hev0 : evs = [] := witBEventsOfNe hc0 hc1 hev
      subst hev0
      cases hderiv with
      | silent _ _ _ _ _ _ hsub =>
        cases hsub with
        | silent _ _ h1 _ _ _ _ => cases h1
  · intro x hx c evs u sh i rest shp hout hev hderiv howed hins j hj
    subst hx
    have hc1 : c ≠ 1 := by
      intro hcc
      subst hcc
      change witOutside 1 = false at hout
      cases hout
    by_cases hc0 : c = 0
    · subst hc0
      have hq := witBStages hderiv (Or.inl ⟨rfl, rfl, witBEventsOf0 hev⟩)
      rcases hq with ⟨hrest, -⟩ | ⟨hrest, -⟩ | ⟨hrest, -, -, -⟩ | ⟨hrest, -⟩ | ⟨hrest, -⟩ |
        ⟨hrest, -, -, -⟩ <;>
        first
          | (simp only [witBEv0] at hrest; injection hrest with hhead _; cases hhead)
          | cases hrest
    · have hev0 : evs = [] := witBEventsOfNe hc0 hc1 hev
      subst hev0
      cases hderiv with
      | silent _ _ _ _ _ _ hsub =>
        cases hsub with
        | silent _ _ h1 _ _ _ _ => cases h1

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
    rcases h with h | h | h | h | h | h | h | h | h | h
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
  have hwf : (Execution.ofList [] (fun _ => 0)).WellFormed :=
    ofList_wf [] (fun _ => 0) hsw
  have hrun : Runtime (Execution.ofList [] (fun _ => 0)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro a b s g o l k p hcr
        obtain ⟨_, _, _, _, hev⟩ := hcr
        exact (enone a _ hev).elim
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hcr
        obtain ⟨_, _, _, _, hev⟩ := hcr
        exact (enone a _ hev).elim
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
      exact (enone k _ hk).elim
    · intro i j c c' l hi
      exact (enone i _ hi).elim
    · intro w1 w2 _ _ _ _ _ hi
      exact (enone w1 _ hi).elim
    · refine ⟨fun _ _ => False, fun _ => fun h => h, fun _ _ _ h => False.elim h, ?_, ?_, ?_⟩
      · intro i j hi
        obtain ⟨_, _, _, _, hev, _⟩ := hi
        exact (enone i _ hev).elim
      · intro i j hi
        obtain ⟨_, _, _, _, hev, _⟩ := hi
        exact (enone i _ hev).elim
      · intro j h e a d w v hj
        exact (enone j _ hj).elim
    · intro j _ _ hj
      exact (enone j _ hj).elim
    · intro a _ _ _ ha
      exact (enone a _ ha).elim
    · intro w1 w2 _ _ hi
      exact (enone w1 _ hi).elim
  refine ⟨⟨fun _ => none, fun _ => 0⟩, hwZero, fun _ => false, fun _ => false, fun _ => 0,
    fun _ => 0, Execution.ofList [] (fun _ => 0), rfl, rfl, hwf, rfl, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i l v hi
    exact (enone i _ hi).elim
  · intro i hi
    exact (enone i _ hi).elim
  · intro h
    cases h
  · intro i cell w hi
    exact (enone i _ hi).elim
  · intro i l hi
    exact (enone i _ hi).elim
  · intro i l hi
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
