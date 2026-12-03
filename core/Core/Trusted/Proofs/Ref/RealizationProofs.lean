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
private theorem runGuarantees_of_allSteps {decl : Decl} {init : State}
    {run : Run} (hrace : ∀ i j, ¬ Race init.events i j)
    (hbud : ∀ dm b, decl.budget dm = some b → init.elapsed dm ≤ b)
    (hall : AllSteps init run (stepGuarantees decl)) :
    RunGuarantees decl init run := by
  have pick : ∀ (Q : State → Step → Prop), (∀ s r, stepGuarantees decl s r → Q s r) →
      AllSteps init run Q := by
    intro Q hQ k st hk
    exact hQ _ _ (hall k st hk)
  have hr := prefixes_of_allSteps (Q := fun s => ∀ i j, ¬ Race s.events i j) hrace
    (fun _ _ h => h) (pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.1)
  have hb := prefixes_of_allSteps (Q := fun s => ∀ dm b, decl.budget dm = some b → s.elapsed dm ≤ b) hbud
    (fun _ _ h => h) (pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨pick _ fun _ _ h => h.1, pick _ fun _ _ h => h.2.1, pick _ fun _ _ h => h.2.2.1,
    pick _ fun _ _ h => h.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro i j
    have h := hr run.length
    rw [List.take_length] at h
    exact h i j
  · intro dm b hdb j k _ _
    exact Nat.le_trans (Nat.sub_le _ _) (hb k dm b hdb)

/-- The empty start state has no event, so no race. -/
private theorem empty_noRace (dom : Ctx → Domain) : ∀ i j, ¬ Race (State.empty dom).events i j := by
  intro i j ⟨a, _, ha, _⟩
  simp only [State.empty, List.getElem?_nil, reduceCtorEq] at ha

/-- The steps of `step` taken from states reachable from `init`. -/
def reachStep {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop) (init : Sys) :
    Sys → Option Ev → Sys → Prop :=
  fun s e t => Reaches step init s ∧ step s e t

/-- A run can be extended by one step at its end. -/
theorem reaches_snoc {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {a s t : Sys} {e : Option Ev}
    (h : Reaches step a s) (hs : step s e t) : Reaches step a t := by
  induction h with
  | refl _ => exact Reaches.cons e hs (Reaches.refl _)
  | cons e' h1 _ ih => exact Reaches.cons e' h1 (ih hs)

/-- A run from a reachable state is a run of the reachable steps. -/
theorem reachesBy_reach {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {init s u : Sys}
    {es : List (Option Ev)} (hr : Reaches step init s) (h : ReachesBy step s es u) :
    ReachesBy (reachStep step init) s es u := by
  induction h with
  | refl _ => exact ReachesBy.refl _
  | cons e hs _ ih => exact ReachesBy.cons e ⟨hr, hs⟩ (ih (reaches_snoc hr hs))

/-- Under its hardware rows, every run of an accepted program satisfies the guarantees on the reference run
    its own events emit. -/
theorem Realization.guarantees (R : Realization) (p : R.Program) (h : R.Hw) (hacc : R.accepts p)
    (hrows : R.rows p h) {es : List (Option R.Ev)} {u : Sys R.Local}
    (hrun : ReachesBy (R.step p h) (R.init p) es u) :
    u.ref = State.after (State.empty (R.initDom p)) (emitted R.emit es) ∧
      RunGuarantees (R.decl p) (State.empty (R.initDom p)) (emitted R.emit es) := by
  have hsim : Simulates (reachStep (R.step p h) (R.init p)) R.emit Sys.ref :=
    ⟨fun s e t hst => (R.simulates p h).follows s e t hst.2⟩
  have hvis : VisibleSteps (reachStep (R.step p h) (R.init p)) R.emit Sys.ref (stepGuarantees (R.decl p)) :=
    fun s e t hst r he => R.stepsGuaranteed p h hacc hrows s hst.1 e t hst.2 r he
  rcases simulates_allStepsBy hsim hvis (reachesBy_reach (Reaches.refl _) hrun) with ⟨hfinal, hall⟩
  exact ⟨hfinal, runGuarantees_of_allSteps (empty_noRace _) (fun _ _ _ => Nat.zero_le _) hall⟩

/-- Non-degeneracy is the only extra premise: guarantees hold for every run of every accepted program. -/
theorem Realization.correct_of_nonVacuous (R : Realization) (h : R.NonVacuous) : R.Correct := by
  refine ⟨h, ?_⟩
  intro p hw hacc hrows es u hrun
  exact Realization.guarantees R p hw hacc hrows hrun

end Gabbro.Core.Ref
