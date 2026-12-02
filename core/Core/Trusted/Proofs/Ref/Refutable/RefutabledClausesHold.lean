module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Declared clauses are refutable and independent: a clause step with `holds = false` violates
  exactly `ClausesHold` while every other guarantee holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem ClausesHold_refutable : ∃ init run, ¬ ClausesHold init run :=
  refClausesHoldViolated

theorem ClausesHold_independent :
    ∃ init run, ¬ ClausesHold init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
      LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime 7 init run ∧ RightsOnlyShrink init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent init run ∧
      BoundsMet init run := by
  let step : Step := .clause 0 1 false
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [clausesHoldAt] at h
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
  · exact allSteps_singleton_of init step trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial

end Gabbro.Core.Ref
