module

public import Core.Trusted.Realization

/-
  Proofs of the realization interface. Every theorem here is a leaf checked by the kernel: a system
  step follows its image (`simulates`, `stepsGuaranteed`), a run follows an ideal run (`idealRun`),
  and an allowed ideal run of a safe image carries every per-step guarantee. `correct_of_nonVacuous`
  joins these; non-degeneracy is the only extra premise.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every step either performs exactly its emitted reference step or is invisible. -/
theorem Realization.simulates (R : Realization) (p : R.Program) :
    Simulates (R.step p) R.emit R.abs := by
  refine ⟨?_⟩
  intro s e t hstep
  rcases R.refines p s e t hstep with ⟨r, he, ht, _⟩ | ⟨he, ht, _⟩
  · exact Or.inl ⟨r, he, ht⟩
  · exact Or.inr ⟨he, ht⟩

/-- Every visible step of an accepted program satisfies all per-step guarantees on the projection. -/
theorem Realization.stepsGuaranteed (R : Realization) (p : R.Program) (hp : R.accepts p) :
    VisibleSteps (R.step p) R.emit R.abs (stepGuarantees R.constDuration) := by
  intro s e t hstep r he
  rcases R.refines p s e t hstep with ⟨r', he', _, hnext⟩ | ⟨he', _, _⟩
  · rw [he] at he'
    cases he'
    exact R.imageSafe p hp (R.control p s) (R.abs s) r (R.control p t) hnext
  · rw [he] at he'
    cases he'

/-- A run of the image whose program is safe satisfies every per-step guarantee. -/
theorem IdealProgram.Runs.allSteps (P : IdealProgram) (d : Nat) (hP : P.Safe d)
    {c : P.Ctrl} {s : State} {run : Run} (hrun : P.Runs c s run) :
    AllSteps s run (stepGuarantees d) := by
  induction hrun with
  | nil c s =>
      intro k st hk
      simp only [List.getElem?_nil] at hk
      cases hk
  | @cons c s r c' run hnext hrest ih =>
      intro k st hk
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero] at hk
          injection hk with hst
          subst st
          simpa only [List.take_zero, State.after, List.foldl_nil] using hP c s r c' hnext
      | succ k =>
          have hk' : run[k]? = some st := by
            simpa only [List.getElem?_cons_succ] using hk
          have hprev := ih k st hk'
          simpa only [List.take, State.after, List.foldl_cons] using hprev

/-- A system run from any state follows an ideal run from the control state at that state. -/
theorem Realization.idealRun (R : Realization) (p : R.Program) {s u : R.Sys}
    (hrun : Reaches (R.step p) s u) :
    ∃ run : Run, (R.image p).Runs (R.control p s) (R.abs s) run ∧
      R.abs u = State.after (R.abs s) run := by
  induction hrun with
  | refl s =>
      refine ⟨[], ?_, rfl⟩
      exact IdealProgram.Runs.nil _ _
  | @cons s t u e hstep hrest ih =>
      rcases ih with ⟨run, hirun, hfinal⟩
      rcases R.refines p s e t hstep with ⟨r, _, ht, hnext⟩ | ⟨_, ht, hc⟩
      · refine ⟨r :: run, ?_, ?_⟩
        · exact IdealProgram.Runs.cons hnext hirun
        · simp only [State.after, List.foldl_cons]
          rw [← ht]
          simpa only [State.after] using hfinal
      · refine ⟨run, ?_, ?_⟩
        · rw [hc, ht]
          exact hirun
        · rw [ht] at hfinal
          exact hfinal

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

/-- The guarantees of an accepted program follow from the simulation alone. -/
theorem Realization.guarantees (R : Realization) (p : R.Program) (hp : R.accepts p) {u : R.Sys}
    (hrun : Reaches (R.step p) (R.init p) u) :
    ∃ run : Run, R.abs u = State.after (R.abs (R.init p)) run ∧
      RunGuarantees R.constDuration (R.abs (R.init p)) run := by
  rcases simulates_allSteps (Realization.simulates R p) (Realization.stepsGuaranteed R p hp)
      hrun with ⟨run, hfinal, hall⟩
  exact ⟨run, hfinal, runGuarantees_of_allSteps R hall⟩

/-- Non-degeneracy is the only extra premise: every run of an accepted program follows an allowed
    ideal run, and a safe image gives all named guarantees. -/
theorem Realization.correct_of_nonVacuous (R : Realization) (h : R.NonVacuous) : R.Correct := by
  refine ⟨h, ?_⟩
  intro p hp u hrun
  rcases Realization.idealRun R p hrun with ⟨run, hirun, hfinal⟩
  have hstart : (R.image p).Runs (R.image p).start (R.abs (R.init p)) run := by
    rw [← R.startsAtStart p]
    exact hirun
  have hall : AllSteps (R.abs (R.init p)) run (stepGuarantees R.constDuration) :=
    IdealProgram.Runs.allSteps _ _ (R.imageSafe p hp) hstart
  exact ⟨run, hstart, hfinal, runGuarantees_of_allSteps R hall⟩

end Gabbro.Core.Ref
