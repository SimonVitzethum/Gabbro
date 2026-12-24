module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

/-!
  The typed-memory part of `memorySafeAt` is refutable and independent: an access whose
  width/type do not match the cell layout violates exactly `MemorySafe`, while every other
  guarantee holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem memorySafeLayout_refutable : ∃ init run, ¬ MemorySafe init run := by
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none, width := 2, ty := 0 }
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 7 then some cell else none,
      held := fun c => if c = 0 then [cap] else [] }
  refine ⟨init, [.access 0 cap ev none 0], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [memorySafeAt] at h
  rcases h with ⟨_, _, _, hcell, _, _, _, hlayout, _⟩
  change some cell = some _ at hcell
  injection hcell with hce
  subst hce
  have hlayout' : cell.layout (7 - 7) = some (0, 2) := by
    simpa only [ev, cap, cell] using hlayout
  have h0 : cell.layout 0 = some (0, 1) := by rfl
  have h02 : (0 : Nat) - 0 = 0 := rfl
  rw [h02] at hlayout'
  rw [h0] at hlayout'
  injection hlayout' with hpair
  injection hpair with h01 hw
  cases hw

theorem memorySafeLayout_independent :
    ∃ init run, ¬ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧ NoDownFlow (fun ch => ch) init run ∧
      CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime (some 7) init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run true ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let cell : Cell :=
    { size := 4, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .read, loc := 7, order := .na, value := 0, rf := none, width := 2, ty := 0 }
  let step : Step := .access 0 cap ev none 0
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 7 then some cell else none,
      held := fun c => if c = 0 then [cap] else [] }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [memorySafeAt] at h
    rcases h with ⟨_, _, _, hcell, _, _, _, hlayout, _⟩
    change some cell = some _ at hcell
    injection hcell with hce
    subst hce
    have hlayout' : some (0, 1) = some (0, 2) := by
      simpa only [ev, cap, cell, show (7 - 7) = 0 by rfl,
        show ((0 : Nat) < 1) = True from propext ⟨fun _ => trivial, fun _ => Nat.zero_lt_one⟩,
        ite_true] using hlayout
    injection hlayout' with hpair
    injection hpair with h01 hw
    cases hw
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact leakFree_of_all
      (allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial))
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · apply allSteps_singleton_of
      intro x hx
      change some cell = some x at hx
      cases hx
      decide
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i
      simp only [step] at hi
      cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i
      simp only [step] at hi
      cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i
      simp only [step] at hi
      cases hi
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
