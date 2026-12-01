module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- Answer provenance is refutable: receiving a message for a question never asked violates it. -/
theorem askProvenance_refutable : ∃ init steps, ¬ AskProvenance init steps :=
  refAskProvenanceViolated

/-- Answer provenance is independent: receiving for a question never asked violates only
    answer provenance; every other per-step guarantee holds for the same run (the step is no
    access, send, lock, device or crash step, and its context runs). -/
theorem askProvenance_independent : ∀ d, ∃ init run, ¬ AskProvenance init run ∧
    MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧ NoDownFlow init run ∧
    CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
    LockDiscipline init run ∧ DevicePhase init run ∧ ActiveOnly init run ∧
    CrashConsistent init run ∧ ConstTime d init run ∧ BarrierComplete init run ∧
    RightsOnlyShrink init run ∧ JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  intro d
  let msg : Msg := { qid := 3, label := 0, payload := 9 }
  let step : Step := .recv 0 msg
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [askProvenanceAt] at h
    change 3 ∈ ([] : List Nat) at h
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
