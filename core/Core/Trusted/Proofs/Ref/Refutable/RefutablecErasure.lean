module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Erasure order is refuted by taking back a high cell that still holds data. -/
theorem erasureOrder_refutable : ∃ init run, ¬ ErasureOrder init run := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live }
  let step : Step := .takeBack 0 cap
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 1 then some cell else none,
      word := fun l => if l = 1 then 5 else 0 }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [takeBackOrderAt] at h
  have hb := h cell rfl (by decide)
  change 5 = 0 at hb
  cases hb

/-- The take-back counterexample violates exactly that guarantee: the handle is usable
    (so memory safety holds), the context runs, and every other step property holds
    vacuously for a take-back step. -/
theorem erasureOrder_independent (d : Nat) :
    ∃ init run, ¬ ErasureOrder init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧
      DevicePhase init run ∧ ActiveOnly init run ∧ CrashConsistent init run ∧
      ConstTime d init run ∧ BarrierComplete init run ∧ RightsOnlyShrink init run ∧
      JumpDeclared init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live }
  let step : Step := .takeBack 0 cap
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 1 then some cell else none,
      word := fun l => if l = 1 then 5 else 0,
      held := fun c => if c = 0 then [cap] else [] }
  have hUsable : Usable init 0 cap := by
    constructor
    · change cap ∈ [cap]
      simp only [List.mem_cons]
      left
      trivial
    · exact ⟨cell, rfl, rfl, rfl⟩
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [takeBackOrderAt] at h
    have hb := h cell rfl (by decide)
    change 5 = 0 at hb
    cases hb
  · exact allSteps_singleton_of init step hUsable
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step rfl
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact allSteps_singleton_of init step trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
