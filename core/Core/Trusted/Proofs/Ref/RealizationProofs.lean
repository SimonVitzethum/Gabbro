module

public import Core.Trusted.Realization
public import Core.Trusted.Proofs.Ref.SimulationProofs

/-
  Proofs of the realization bridge. Every theorem here is a leaf checked by the kernel: a run of any
  program follows a reference run all of whose steps carry the per-step guarantees; the named run
  guarantees are projections of that conjunction. Non-degeneracy is the only extra premise of
  `correct_of_nonVacuous`. Progress and acceptance are not needed for the guarantees: unsafe behavior
  in the model machine is a stopping error step, never a step that violates a guarantee.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The named run guarantees are the projections of one conjunction of per-step guarantees. -/
private theorem runGuarantees_of_allSteps (R : Realization) {p : R.Program} {run : Run}
    (hall : AllSteps (R.abs (R.init p)) run (stepGuarantees R.constDuration)) :
    RunGuarantees R.constDuration (R.abs (R.init p)) run := by
  have pick : ∀ (Q : State → Step → Prop), (∀ s r, stepGuarantees R.constDuration s r → Q s r) →
      AllSteps (R.abs (R.init p)) run Q := by
    intro Q hQ k st hk
    exact hQ _ _ (hall k st hk)
  exact ⟨pick _ fun _ _ h => h.1, pick _ fun _ _ h => h.2.1, pick _ fun _ _ h => h.2.2.1,
    pick _ fun _ _ h => h.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every run of every program satisfies the guarantees on the reference run its own events emit,
    without an acceptance premise. -/
theorem Realization.guarantees (R : Realization) (p : R.Program) {es : List (Option R.Ev)}
    {u : R.Sys} (hrun : ReachesBy (R.step p) (R.init p) es u) :
    R.abs u = State.after (R.abs (R.init p)) (emitted R.emit es) ∧
      RunGuarantees R.constDuration (R.abs (R.init p)) (emitted R.emit es) := by
  rcases simulates_allStepsBy (R.simulates p) (R.stepsGuaranteed p) hrun with ⟨hfinal, hall⟩
  exact ⟨hfinal, runGuarantees_of_allSteps R hall⟩

/-- Non-degeneracy is the only extra premise: guarantees hold for every run of every program. -/
theorem Realization.correct_of_nonVacuous (R : Realization) (h : R.NonVacuous) : R.Correct := by
  refine ⟨h, ?_⟩
  intro p es u hrun
  exact Realization.guarantees R p hrun

end Gabbro.Core.Ref
