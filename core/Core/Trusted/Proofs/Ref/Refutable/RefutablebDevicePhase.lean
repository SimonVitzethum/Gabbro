module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- The device-phase rule is refutable: changing a device phase without a writable device handle
    violates it. -/
theorem devicePhase_refutable : ∃ init steps, ¬ DevicePhase init steps :=
  refDevicePhaseViolated

/-- The device-phase rule is independent: changing a phase without a writable device
    handle violates only the device-phase rule; every other per-step guarantee holds for the
    same run (the step touches no memory, message, lock or crash state, and its context runs). -/
theorem devicePhase_independent : ∀ d, ∃ init run, ¬ DevicePhase init run ∧
    MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧ NoDownFlow init run ∧
    CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
    LockDiscipline init run ∧ AskProvenance init run ∧ ActiveOnly init run ∧
    CrashConsistent init run ∧ ConstTime d init run ∧ BarrierComplete init run ∧
    RightsOnlyShrink init run ∧ JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  intro d
  let step : Step := .devicePhase 0 7 1
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [devicePhaseAt] at h
    rcases h with ⟨cap, hcap, _⟩
    change cap ∈ ([] : List Cap) at hcap
    cases hcap
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ rfl
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact allSteps_singleton_of _ _ trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
