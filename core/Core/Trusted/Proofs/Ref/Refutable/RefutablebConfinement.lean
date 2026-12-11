module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

/-- Confinement is refutable: granting a handle the granting context cannot use violates it. -/
theorem confinement_refutable : ∃ init steps, ¬ Confinement init steps :=
  refConfinementViolated

/-- Confinement is independent: a grant of an unusable handle violates only confinement;
    every other per-step guarantee holds for the same run (the step is no access, send, lock,
    device or crash step, and its context runs). -/
theorem confinement_independent :
    ∀ d, ∃ init run, ¬ Confinement init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime d init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  intro d
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let step : Step := .grant 0 1 cap none
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [confinementAt, Usable] at h
    rcases h with ⟨hheld, _⟩
    change cap ∈ ([] : List Cap) at hheld
    cases hheld
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact CryptoHygienic.mk_of_allSteps (allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)) (fun i c key dest hi => by have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1; interval_cases i; simp only [step] at hi; cases hi)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact boundsMet_trivial
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact faithfulAt_access_read rfl rfl rfl | exact faithfulAt_access_write rfl rfl rfl)

end Gabbro.Core.Ref
