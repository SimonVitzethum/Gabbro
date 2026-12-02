module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Declared clauses are refutable and independent: a clause step with `holds = false` violates
  exactly `ClausesHold` while every other guarantee holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations whose every clause is false. -/
def falseClauseDecl : Decl := { trivialDecl with clause := fun _ _ => false }

theorem ClausesHold_refutable : ∃ decl init run, ¬ ClausesHold decl init run :=
  refClausesHoldViolated

/-- Clauses are independent: reaching a point whose declared clause is false violates them, while every
    other guarantee holds. -/
theorem ClausesHold_independent :
    ∃ init run, ¬ ClausesHold falseClauseDecl init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime 7 init run ∧
      RightsOnlyShrink init run ∧ RaceFree init run ∧ BudgetsMet (fun _ => none) init run ∧ Required init run ∧
      CrashConsistent trivialDecl init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let step : Step := .clause 0 1
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    cases h
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact boundsMet_trivial
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)

end Gabbro.Core.Ref
