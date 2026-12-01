module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Memory safety is refutable and independent: there is a run that violates exactly it while every
  other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem MemorySafe_refutable : ∃ init run, ¬ MemorySafe init run :=
  refMemorySafeViolated

/-- Memory safety is independent: an access through a handle nobody holds violates it, while
    every other guarantee holds for the same run (the remaining checks are vacuous for a single
    handle-free access from a running context). -/
theorem MemorySafe_independent :
    ∃ init run, ¬ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧
      DevicePhase init run ∧ ActiveOnly init run ∧ CrashConsistent init run ∧
      ConstTime 7 init run ∧ BarrierComplete init run ∧ RightsOnlyShrink init run ∧
      JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none }
  let step : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [memorySafeAt] at h
    rcases h with ⟨hu, _⟩
    simp only [Usable] at hu
    rcases hu with ⟨hheld, _⟩
    change cap ∈ ([] : List Cap) at hheld
    cases hheld
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · apply allSteps_singleton_of
    intro cell hc
    change none = some cell at hc
    cases hc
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
  · exact allSteps_singleton_of init step trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
