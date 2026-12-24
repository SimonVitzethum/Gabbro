module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

/-!
  Flow confinement (no downward flow) is refutable and independent: there is a run that violates
  exactly it while every other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem NoDownFlow_refutable : ∃ init run, ¬ NoDownFlow (fun ch => ch) init run :=
  refNoDownFlowViolated

/-- Flow confinement is independent: sending secret data on a public channel without a declared
    release violates it, while every other guarantee holds for the same run. -/
theorem NoDownFlow_independent :
    ∃ init run, ¬ NoDownFlow (fun ch => ch) init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime (some 7) init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run true ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let msg : Msg := { qid := 0, label := 1, payload := 5 }
  let step : Step := .send 0 msg 0 false none
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [noDownFlowAt] at h
    exact absurd h (by decide)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact leakFree_of_all
      (allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial))
  · exact CryptoHygienic.mk_of_allSteps (allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)) (fun i c key dest hi => by have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1; interval_cases i; simp only [step] at hi; cases hi)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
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
