module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Erasure is refutable and independent: there is a run that violates exactly it while every other
  guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem Erasure_refutable : ∃ init run, ¬ Erasure init run :=
  refErasureViolated

/-- Erasure is independent: leaving a domain whose secret cell still holds data violates it,
    while every other guarantee holds for the same run. -/
theorem Erasure_independent :
    ∃ init run, ¬ Erasure init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow init run ∧ CryptoHygienic init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧
      DevicePhase init run ∧ ActiveOnly init run ∧ CrashConsistent init run ∧
      ConstTime 7 init run ∧ BarrierComplete init run ∧ RightsOnlyShrink init run ∧
      JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  let secretCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live }
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 7 then some secretCell else none,
      word := fun l => if l = 7 then 5 else 0 }
  let step : Step := .switchDomain 0 1
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [erasureAt, SecretsErased] at h
    have hw := h 7 secretCell rfl rfl (by decide)
    change 5 = 0 at hw
    cases hw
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
  · exact allSteps_singleton_of init step trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
