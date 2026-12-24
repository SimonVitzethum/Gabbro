module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every constant duration is refuted by a comparison step with a different duration. -/
theorem constTime_refutable (d : Nat) : ∃ init run, ¬ ConstTime (some d) init run := by
  let step : Step := .ctEq 0 ⟨1, 0, false⟩ ⟨2, 0, false⟩ (d + 1) none
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [ctEqDurAt] at h
  exact absurd (h d rfl) (by omega)

/-- The constant-time counterexample violates exactly that guarantee: both cells are live and held,
    the context runs, and every other step property holds vacuously for the comparison. -/
theorem constTime_independent (d : Nat) :
    ∃ init run, ¬ ConstTime (some d) init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow (fun ch => ch) init run ∧ CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧
      LockDiscipline init run ∧ AskProvenance init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run true ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let cell1 : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun _ => none, exec := false }
  let cell2 : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun _ => none, exec := false }
  let step : Step := .ctEq 0 ⟨1, 0, false⟩ ⟨2, 0, false⟩ (d + 1) none
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 1 then some cell1 else if l = 2 then some cell2 else none
      held := fun c => if c = 0 then [⟨1, 0, false⟩, ⟨2, 0, false⟩] else [] }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [ctEqDurAt] at h
    exact absurd (h d rfl) (by omega)
  · exact allSteps_singleton_of init step
      ⟨⟨List.mem_cons.mpr (Or.inl rfl), cell1, rfl, rfl, rfl⟩,
        ⟨List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), cell2, rfl, rfl, rfl⟩,
        ⟨cell1, rfl, Nat.lt_succ_self 0⟩, cell2, rfl, Nat.lt_succ_self 0⟩
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · refine leakFree_of_all ?_
    refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · exact CryptoHygienic.mk_of_allSteps (allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | (refine ⟨fun cell h => ?_, fun cell h => ?_⟩; all_goals first | (change init.cells 1 = some cell at h; have h1 : init.cells 1 = some cell1 := rfl; rw [h1] at h; injection h with h'; subst h'; intro hk; cases hk) | (change init.cells 2 = some cell at h; have h2 : init.cells 2 = some cell2 := rfl; rw [h2] at h; injection h with h'; subst h'; intro hk; cases hk)))) (fun i c key dest hi => by rcases i with _|i <;> simp only [step] at hi <;> cases hi)
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · refine allSteps_singleton_of init step ?_
    first
    | exact True.intro
    | exact noDownFlowAt_access rfl
    | refine ⟨fun cell h => ?_, fun cell h => ?_⟩
    | trivial
    all_goals
      first
      | (change init.cells 1 = some cell at h
         have h1 : init.cells 1 = some cell1 := rfl
         rw [h1] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
      | (change init.cells 2 = some cell at h
         have h2 : init.cells 2 = some cell2 := rfl
         rw [h2] at h
         injection h with h'
         subst h'
         intro hk; cases hk)
  · exact boundsMet_trivial
  · exact allSteps_singleton_of init step
      (by
          first
          | exact True.intro
          | exact faithfulAt_access_read rfl rfl rfl rfl rfl
          | exact faithfulAt_access_write rfl rfl rfl rfl)

end Gabbro.Core.Ref
