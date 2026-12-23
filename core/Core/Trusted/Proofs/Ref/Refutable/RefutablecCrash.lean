module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations whose recovery invariant never holds. -/
def noRecoverDecl : Decl := { trivialDecl with recover := fun _ => false }

/-- Crash consistency is refuted by a crash whose durable contents violate the recovery invariant. -/
theorem crashConsistent_refutable : ∃ decl init run, ¬ CrashConsistent decl init run true :=
  refCrashConsistentViolated

/-- The crash counterexample violates exactly that guarantee: every other step property holds vacuously
    for a crash. -/
theorem crashConsistent_independent (d : Nat) :
    ∃ init run, ¬ CrashConsistent noRecoverDecl init run true ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow (fun ch => ch) init run ∧ CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime d init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run ∧ Required init run ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let step : Step := .crash
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    have h1 := h init.durable (fun _ => Or.inl rfl)
    cases h1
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
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact boundsMet_trivial
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)

end Gabbro.Core.Ref
