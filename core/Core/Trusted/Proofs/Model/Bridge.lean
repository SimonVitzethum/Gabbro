module

public import Core.Trusted.Model.Step

/-
  The legs of bridge A that hold for every program of the model machine, whatever is accepted: every
  step follows its emitted reference step or leaves the reference state alone, every visible step keeps
  all per-step guarantees, a program starts without a race and within its budgets, and a final state
  makes no step. Together with progress of the accepted programs they make the model machine a
  `Ref.Realization` (`realizationWith`).
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- Every step of the model machine is its emitted reference step on `Ref`, or invisible. -/
theorem model_simulates (p : Program) : Simulates (MStep p) emit Sys.ref := by
  refine ⟨fun s e t h => ?_⟩
  match h with
  | .internal _ _ _ => exact Or.inr ⟨rfl, rfl⟩
  | .visible _ _ _ _ => exact Or.inl ⟨_, rfl, rfl⟩
  | .refused _ _ _ _ => exact Or.inr ⟨rfl, rfl⟩
  | .failed _ _ _ => exact Or.inr ⟨rfl, rfl⟩
  | .fellOff _ _ => exact Or.inr ⟨rfl, rfl⟩
  | .crash _ _ _ => exact Or.inl ⟨_, rfl, rfl⟩
  | .crashRefused _ _ _ => exact Or.inr ⟨rfl, rfl⟩

/-- Every visible step of the model machine keeps all per-step guarantees of `Ref`. -/
theorem model_steps (p : Program) :
    VisibleSteps (MStep p) emit Sys.ref (stepGuarantees p.ctDuration p.budget) := by
  intro s e t h r he
  match h with
  | .internal _ _ _ => cases he
  | .visible _ _ _ hg =>
      cases he
      exact hg
  | .refused _ _ _ _ => cases he
  | .failed _ _ _ => cases he
  | .fellOff _ _ => cases he
  | .crash _ _ hg =>
      cases he
      exact hg
  | .crashRefused _ _ _ => cases he

/-- A program starts without events, so without a race, and with no time charged. -/
theorem model_startClean (p : Program) :
    (∀ i j, ¬ Race (Sys.init p).ref.events i j) ∧
      ∀ d b, p.budget d = some b → (Sys.init p).ref.elapsed d ≤ b := by
  refine ⟨?_, fun d b _ => Nat.zero_le b⟩
  intro i j h
  obtain ⟨a, b, ha, _⟩ := h
  have he : (Sys.init p).ref.events = [] := rfl
  rw [he, List.getElem?_nil] at ha
  cases ha

/-- A final state makes no step: a stopped machine runs nothing, and an ended context acts no more. -/
theorem model_finalStops (p : Program) : ∀ s e t, s.Final → ¬ MStep p s e t := by
  intro s e t hf h
  have notRunnable : ∀ c cs, s.Runnable c cs → False := by
    intro c cs hr
    obtain ⟨hh0, hc, hd, hlt⟩ := hr
    rcases hf with hh | hall
    · rw [hh0] at hh
      cases hh
    · have h1 := hall c hlt cs hc
      rw [hd] at h1
      cases h1
  match h with
  | .internal hr _ _ => exact notRunnable _ _ hr
  | .visible hr _ _ _ => exact notRunnable _ _ hr
  | .refused hr _ _ _ => exact notRunnable _ _ hr
  | .failed hr _ _ => exact notRunnable _ _ hr
  | .fellOff hr _ => exact notRunnable _ _ hr
  | .crash _ hnf _ => exact hnf hf
  | .crashRefused _ hnf _ => exact hnf hf

/-- The model machine as a realization of `Ref`, for an acceptance `A` whose programs make progress. -/
def realizationWith (A : Program → Prop)
    (hprog : ∀ p, A p → ∀ s, Reaches (MStep p) (Sys.init p) s →
      (∀ e t, MStep p s e t → ∀ ev, e = some ev → ¬ ev.IsError) ∧ (¬ s.Final → ∃ e t, MStep p s e t)) :
    Realization where
  Program := Program
  Sys := Sys
  Ev := Ev
  init := Sys.init
  step := MStep
  emit := emit
  abs := Sys.ref
  isError := Ev.IsError
  final := Sys.Final
  accepts := A
  constDuration := Program.ctDuration
  budget := Program.budget
  simulates := model_simulates
  stepsGuaranteed := model_steps
  startClean := model_startClean
  finalStops := model_finalStops
  progress := hprog

end Gabbro.Core.Model
