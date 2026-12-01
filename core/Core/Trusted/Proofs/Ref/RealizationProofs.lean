module

public import Core.Trusted.Realization
public import Core.Trusted.Proofs.Ref.SimulationProofs

/-
  Proofs of the realization bridge. Every theorem here is a leaf checked by the kernel: a run of any
  program follows exactly the reference run its events emit, all of whose steps carry the per-step
  guarantees; the named run guarantees are projections of that conjunction, and race freedom and
  budgets follow along every prefix from a clean start. Non-degeneracy is the only extra premise of
  `correct_of_nonVacuous`. Progress and acceptance are not needed for the guarantees: unsafe behavior
  in the model machine is a stopping error step, never a step that violates a guarantee.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A state property that holds at the start and is established by every step carrying `P` holds
    after every prefix of a run all of whose steps carry `P`. -/
theorem prefixes_of_allSteps {init : State} {run : Run} {P : State → Step → Prop} {Q : State → Prop}
    (h0 : Q init) (hstep : ∀ s st, P s st → Q (Step.apply s st)) (hall : AllSteps init run P) :
    ∀ k, Q (init.after (run.take k)) := by
  intro k
  induction k with
  | zero => simpa only [List.take_zero, State.after, List.foldl_nil] using h0
  | succ k ih =>
      rw [List.take_add_one]
      cases hk : run[k]? with
      | none => simpa only [Option.toList_none, List.append_nil] using ih
      | some st =>
          have h := hstep _ _ (hall k st hk)
          simpa only [Option.toList_some, State.after, List.foldl_append, List.foldl_cons,
            List.foldl_nil] using h

/-- The named run guarantees follow from the conjunction of per-step guarantees and a clean start. -/
private theorem runGuarantees_of_allSteps {d : Nat} {budget : Domain → Option Nat} {init : State}
    {run : Run} (hrace : ∀ i j, ¬ Race init.events i j)
    (hbud : ∀ dm b, budget dm = some b → init.elapsed dm ≤ b)
    (hall : AllSteps init run (stepGuarantees d budget)) :
    RunGuarantees d budget init run := by
  have pick : ∀ (Q : State → Step → Prop), (∀ s r, stepGuarantees d budget s r → Q s r) →
      AllSteps init run Q := by
    intro Q hQ k st hk
    exact hQ _ _ (hall k st hk)
  have hr := prefixes_of_allSteps (Q := fun s => ∀ i j, ¬ Race s.events i j) hrace
    (fun _ _ h => h) (pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hb := prefixes_of_allSteps (Q := fun s => ∀ dm b, budget dm = some b → s.elapsed dm ≤ b) hbud
    (fun _ _ h => h) (pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  refine ⟨pick _ fun _ _ h => h.1, pick _ fun _ _ h => h.2.1, pick _ fun _ _ h => h.2.2.1,
    pick _ fun _ _ h => h.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro i j
    have h := hr run.length
    rw [List.take_length] at h
    exact h i j
  · intro k dm b hdb
    exact hb k dm b hdb

/-- Every run of every program satisfies the guarantees on the reference run its own events emit,
    without an acceptance premise. -/
theorem Realization.guarantees (R : Realization) (p : R.Program) {es : List (Option R.Ev)}
    {u : R.Sys} (hrun : ReachesBy (R.step p) (R.init p) es u) :
    R.abs u = State.after (R.abs (R.init p)) (emitted R.emit es) ∧
      RunGuarantees (R.constDuration p) (R.budget p) (R.abs (R.init p)) (emitted R.emit es) := by
  rcases simulates_allStepsBy (R.simulates p) (R.stepsGuaranteed p) hrun with ⟨hfinal, hall⟩
  exact ⟨hfinal, runGuarantees_of_allSteps (R.startClean p).1 (R.startClean p).2 hall⟩

/-- Non-degeneracy is the only extra premise: guarantees hold for every run of every program. -/
theorem Realization.correct_of_nonVacuous (R : Realization) (h : R.NonVacuous) : R.Correct := by
  refine ⟨h, ?_⟩
  intro p es u hrun
  exact Realization.guarantees R p hrun

end Gabbro.Core.Ref
