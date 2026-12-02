module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Declared bounds are refutable and independent: a bound step with `used > limit` violates
  exactly `BoundsMet` while every other guarantee holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem BoundsMet_refutable : ∃ init run, ¬ BoundsMet init run :=
  refBoundsMetViolated

theorem BoundsMet_independent :
    ∃ init run, ¬ BoundsMet init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
      LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime 7 init run ∧ RightsOnlyShrink init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent init run ∧
      ClausesHold init run := by
  let step : Step := .bound 0 0 2 1
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [boundsMetAt] at h
    omega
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
