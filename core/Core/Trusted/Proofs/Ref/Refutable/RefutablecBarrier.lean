module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- A barrier is refuted when another member has not arrived yet. -/
theorem barrierComplete_refutable : ∃ init run, ¬ BarrierComplete init run := by
  let step : Step := .barrier 0 4
  let init : State := { State.empty (fun _ => 0) with groupMembers := fun _ => [0, 1] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [barrierCompleteAt] at h
  rcases h with ⟨_, hmem⟩
  have hmem1 : 1 ∈ ([0, 1] : List Nat) := List.Mem.tail 0 (List.Mem.head ([] : List Nat))
  have hne10 : (1 : Nat) ≠ 0 := by intro heq; cases heq
  have hb := hmem 1 hmem1 hne10
  change 1 ∈ ([] : List Nat) at hb
  cases hb

/-- The barrier counterexample violates exactly that guarantee: no other step property
    constrains a barrier arrival, and the context runs. -/
theorem barrierComplete_independent (d : Nat) :
    ∃ init run, ¬ BarrierComplete init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧
      DevicePhase init run ∧ ActiveOnly init run ∧ CrashConsistent init run ∧
      ConstTime d init run ∧ RightsOnlyShrink init run ∧ JumpDeclared init run ∧
      ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  let step : Step := .barrier 0 4
  let init : State := { State.empty (fun _ => 0) with groupMembers := fun _ => [0, 1] }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [barrierCompleteAt] at h
    rcases h with ⟨_, hmem⟩
    have hmem1 : 1 ∈ ([0, 1] : List Nat) := List.Mem.tail 0 (List.Mem.head ([] : List Nat))
    have hne10 : (1 : Nat) ≠ 0 := by intro heq; cases heq
    have hb := hmem 1 hmem1 hne10
    change 1 ∈ ([] : List Nat) at hb
    cases hb
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step rfl
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
