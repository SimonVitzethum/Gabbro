module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- The activity rule is refutable: an effect performed while its context is suspended violates it. -/
theorem activeOnly_refutable : ∃ init steps, ¬ ActiveOnly init steps :=
  refActiveOnlyViolated

/-- The activity rule is independent: a clock read by a suspended context violates only
    the activity rule. A clock read is chosen because it carries no memory, message, lock,
    device or crash obligation, so every other per-step guarantee holds vacuously. -/
theorem activeOnly_independent : ∀ d, ∃ init run, ¬ ActiveOnly init run ∧
    MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧ NoDownFlow init run ∧
    CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
    LockDiscipline init run ∧ AskProvenance init run ∧ DevicePhase init run ∧
    CrashConsistent init run ∧ ConstTime d init run ∧ BarrierComplete init run ∧
    RightsOnlyShrink init run ∧ JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  intro d
  let step : Step := .clockRead 0 5
  let init : State := { State.empty (fun _ => 0) with status := fun _ => .suspended }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [activeOnlyAt, Step.ctx] at h
    change Status.suspended = Status.running at h
    cases h
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
