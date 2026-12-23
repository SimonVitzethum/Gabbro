module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

/-!
  Declared bounds are refutable and independent: a bound step with `used > limit` violates
  exactly `BoundsMet` while every other guarantee holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations with a memory limit of zero words in every domain. -/
def zeroMemDecl : Decl := { trivialDecl with memLimit := fun _ => some 0 }

theorem BoundsMet_refutable : ∃ decl init run, ¬ BoundsMet decl init run :=
  refBoundsMetViolated

/-- Bounds are independent: one allocation of one word in a domain whose declared limit is zero violates
    the memory limit, while every other guarantee holds. -/
theorem BoundsMet_independent :
    ∃ init run, ¬ BoundsMet zeroMemDecl init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow (fun ch => ch) init run ∧ CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime (some 7) init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run ∧ Required init run ∧
      CrashConsistent zeroMemDecl init run true ∧ ClausesHold init run ∧ Faithful init run := by
  let step : Step := .alloc 0 1 1 0 .data 0 0 (fun _ => none) false 0
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    have hw := h.1 0 0 rfl [1] (List.pairwise_singleton _ 1) (by
      intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨List.mem_cons_self .., _, rfl, rfl, rfl⟩)
    have h1 : ((Step.apply init step).cells 1).elim 0 Cell.size = 1 := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hw
    omega
  · refine allSteps_singleton_of init step ⟨?_, ?_, fun h => (by cases h), by omega, (by show (1 : Nat) + 1 ≤ 2 ^ 64; omega), (fun _ _ _ _ hl => by cases hl), fun _ _ hd => (by cases hd)⟩
    · intro b cell hb
      cases hb
    · intro cell hb
      cases hb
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
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)

end Gabbro.Core.Ref
