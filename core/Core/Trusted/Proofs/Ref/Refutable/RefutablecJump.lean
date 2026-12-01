module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- A jump is refuted by a target that was never declared. -/
theorem jumpDeclared_refutable : ∃ init run, ¬ JumpDeclared init run := by
  let step : Step := .jump 0 7
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [jumpDeclaredAt] at h
  change 7 ∈ ([] : List Nat) at h
  cases h

/-- The jump counterexample violates exactly that guarantee: no other step property
    constrains a jump, and the context runs. -/
theorem jumpDeclared_independent (d : Nat) :
    ∃ init run, ¬ JumpDeclared init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧
      DevicePhase init run ∧ ActiveOnly init run ∧ CrashConsistent init run ∧
      ConstTime d init run ∧ BarrierComplete init run ∧ RightsOnlyShrink init run ∧
      ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  let step : Step := .jump 0 7
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [jumpDeclaredAt] at h
    change 7 ∈ ([] : List Nat) at h
    cases h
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
