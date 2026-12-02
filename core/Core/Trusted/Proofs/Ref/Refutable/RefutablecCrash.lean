module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Crash consistency is refuted by a crash while a word differs from its durable contents. -/
theorem crashConsistent_refutable : ∃ init run, ¬ CrashConsistent init run := by
  refine ⟨{ State.empty (fun _ => 0) with word := fun _ => 5 }, [.crash], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  have h0 := h.1 0
  cases h0

/-- The crash counterexample violates exactly that guarantee: every other step property holds vacuously
    for a crash. -/
theorem crashConsistent_independent (d : Nat) :
    ∃ init run, ¬ CrashConsistent init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
      LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime d init run ∧ RightsOnlyShrink init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run ∧ Required init run ∧
      ClausesHold init run ∧ BoundsMet init run := by
  let step : Step := .crash
  let init : State := { State.empty (fun _ => 0) with word := fun _ => 5 }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    have h0 := h.1 0
    cases h0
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
  · exact allSteps_singleton_of init step trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial

end Gabbro.Core.Ref
