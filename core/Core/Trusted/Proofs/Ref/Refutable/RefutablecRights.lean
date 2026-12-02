module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Rights shrinking is refuted by granting more rights than the old handle holds. -/
theorem rightsOnlyShrink_refutable : ∃ init run, ¬ RightsOnlyShrink init run := by
  let cap : Cap := { loc := 1, gen := 0, write := true, rights := 0 }
  let step : Step := .protect 0 cap 5
  let init : State := { State.empty (fun _ => 0) with held := fun c => if c = 0 then [cap] else [] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [rightsOnlyShrinkAt] at h
  rcases h with ⟨old, hold, hloc, hgen, hr⟩
  change old ∈ [cap] at hold
  have hold' : old = cap := List.eq_of_mem_singleton hold
  rw [hold'] at hr
  change Nat.land 5 0 = 5 at hr
  cases hr

/-- The rights counterexample violates exactly that guarantee: the handle is usable
    (so memory safety holds), the context runs, and every other step property holds
    vacuously for a protection step. -/
theorem rightsOnlyShrink_independent (d : Nat) :
    ∃ init run, ¬ RightsOnlyShrink init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧ Confinement init run ∧
      LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime d init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run ∧
      ClausesHold trivialDecl init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let cap : Cap := { loc := 1, gen := 0, write := true, rights := 0 }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun _ => none, exec := false }
  let step : Step := .protect 0 cap 5
  let init : State :=
    { State.empty (fun _ => 0) with
      held := fun c => if c = 0 then [cap] else [],
      cells := fun l => if l = 1 then some cell else none }
  have hUsable : Usable init 0 cap := by
    constructor
    · change cap ∈ [cap]
      simp only [List.mem_cons]
      left
      trivial
    · exact ⟨cell, rfl, rfl, rfl⟩
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [rightsOnlyShrinkAt] at h
    rcases h with ⟨old, hold, hloc, hgen, hr⟩
    change old ∈ [cap] at hold
    have hold' : old = cap := List.eq_of_mem_singleton hold
    rw [hold'] at hr
    change Nat.land 5 0 = 5 at hr
    cases hr
  · exact allSteps_singleton_of init step hUsable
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
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact boundsMet_trivial
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact faithfulAt_access_read rfl rfl rfl | exact faithfulAt_access_write rfl rfl rfl)

end Gabbro.Core.Ref
