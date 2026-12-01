module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- Crash consistency is refutable: crashing with memory different from its durable image
    violates it. -/
theorem crashConsistent_refutable : ∃ init steps, ¬ CrashConsistent init steps :=
  refCrashConsistentViolated

/-- Crash consistency is independent: crashing with memory different from its durable
    image violates only crash consistency; every other per-step guarantee holds for the same
    run (a crash is exempt from the activity rule and touches no other obligation). -/
theorem crashConsistent_independent : ∀ d, ∃ init run, ¬ CrashConsistent init run ∧
    MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧ NoDownFlow init run ∧
    CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
    LockDiscipline init run ∧ AskProvenance init run ∧ DevicePhase init run ∧
    ActiveOnly init run ∧ ConstTime d init run ∧ BarrierComplete init run ∧
    RightsOnlyShrink init run ∧ JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  intro d
  let step : Step := .crash
  let init : State := { State.empty (fun _ => 0) with word := fun l => if l = 1 then 5 else 0 }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [crashConsistentAt] at h
    have hb := h.1 1
    change 5 = 0 at hb
    cases hb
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
