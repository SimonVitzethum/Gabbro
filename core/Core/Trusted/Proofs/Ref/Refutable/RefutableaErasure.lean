module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

/-!
  Erasure is refutable and independent: there is a run that violates exactly it while every other
  guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem Erasure_refutable : ∃ init run, ¬ Erasure (fun _ => false) init run :=
  refErasureViolated

/-- Erasure at the end of a cell's life is refutable with its step before the break: a run whose
    prefix (before the free) keeps `Erasure` and whose whole run breaks it, by freeing a secret
    cell that was written and never erased. -/
theorem Erasure_free_refutable :
    ∃ init run c via d shp pre post, run = pre ++ [.free c via d shp] ++ post ∧
      Erasure (fun _ => false) init pre ∧ ¬ Erasure (fun _ => false) init run := by
  let secretCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live,
      layout := fun _ => none, exec := false }
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 7 then some secretCell else none,
      written := [(0, 7)] }
  let cap : Cap := { loc := 7, gen := 0, write := true }
  refine ⟨init, [.free 0 cap 0 0], 0, cap, 0, 0, [], [], rfl, (fun k _ hk => by cases hk), ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [erasureAt, CellErased] at h
  exact Bool.false_ne_true (h.1 secretCell rfl rfl (by decide) 0 7 (List.mem_singleton_self _)
    (Nat.le_refl 7) (by decide))

/-- Erasure is independent: leaving a domain whose secret cell still holds data violates it,
    while every other guarantee holds for the same run. -/
theorem Erasure_independent :
    ∃ init run, ¬ Erasure (fun _ => false) init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow (fun ch => ch) init run ∧ CryptoHygienic init run ∧ Confinement init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime (some 7) init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run true ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let secretCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live,
      layout := fun _ => none, exec := false }
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 7 then some secretCell else none,
      written := [(0, 7)] }
  let step : Step := .switchDomain 0 1 0
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [erasureAt, SecretsErased] at h
    exact Bool.false_ne_true (h.1 7 secretCell rfl rfl (by decide)
      (fun h => by cases h) (fun ⟨_, _, _, _, hu, _⟩ => List.not_mem_nil hu.1)
      (fun ⟨_, _, _, hd, _⟩ => by cases hd) 0 7
      (List.mem_singleton_self _) (Nat.le_refl 7) (by decide))
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · refine leakFree_of_all ?_
    exact allSteps_singleton_of init step (by
      refine ⟨fun cap hcap cell _ _ _ => False.elim (List.not_mem_nil hcap), ?_, fun l => rfl⟩
      intro l r hl
      have hnone : init.locks l = none := rfl
      rw [hnone] at hl
      cases hl)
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
