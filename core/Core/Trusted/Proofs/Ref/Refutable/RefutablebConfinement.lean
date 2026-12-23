module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

/-- Confinement is refutable: spawning a context that already runs violates it. -/
theorem confinement_refutable : ∃ init steps, ¬ Confinement init steps :=
  refConfinementViolated

/-- Confinement is independent: spawning a context that already runs violates only confinement;
    every other per-step guarantee holds for the same run (the step is no access, send, lock,
    device or crash step, and its context runs). -/
theorem confinement_independent :
    ∀ d, ∃ init run, ¬ Confinement init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow (fun ch => ch) init run ∧ CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime d init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run true ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  intro d
  let step : Step := .spawn 0 0 0
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [confinementAt, State.empty] at h
    exact absurd h (by decide)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact leakFree_of_all
      (allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial))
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
  · exact allSteps_singleton_of init step (by exact True.intro)

end Gabbro.Core.Ref
