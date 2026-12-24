module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

/-- Lock discipline is refutable: acquiring a lock below a rank the context already holds violates it. -/
theorem lockDiscipline_refutable : ∃ init steps, ¬ LockDiscipline init steps :=
  refLockDisciplineViolated

/-- Lock discipline is independent: acquiring below a held rank violates only lock
    discipline; every other per-step guarantee holds for the same run (the step touches no
    memory, message, device or crash state, and its context runs). -/
theorem lockDiscipline_independent :
    ∀ d, ∃ init run, ¬ LockDiscipline init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow (fun ch => ch) init run ∧ CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧
      AskProvenance init run ∧ ConstTime d init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run true ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  intro d
  let step : Step := .lockAcquire 0 1 0
  let init : State := { State.empty (fun _ => 0) with locks := fun _ => some (0, 5) }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [lockDisciplineAt] at h
    rcases h with ⟨hrank, _⟩
    have hbad := hrank 1 5 rfl
    cases hbad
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
  · exact allSteps_singleton_of init step
      (by
          first
          | exact True.intro
          | exact faithfulAt_access_read rfl rfl rfl rfl rfl
          | exact faithfulAt_access_write rfl rfl rfl rfl)

end Gabbro.Core.Ref
