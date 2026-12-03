module

public import Core.Trusted.Simulation
import Mathlib

/-
  Proofs of the simulation statements of `Simulation`. Every theorem here is a leaf checked by the
  kernel: a simulating run follows a reference run carrying the per-step property, race freedom and
  budgets follow from the same induction, and elapsed time grows along every run prefix.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A simulating run follows a reference run all of whose steps satisfy `P`. -/
theorem simulates_allSteps : simulates_allStepsAussage := by
  intro Sys Ev step emit abs P h hP s u hrun
  induction hrun with
  | refl s =>
      refine ⟨[], rfl, ?_⟩
      intro k st hk
      simp only [List.getElem?_nil] at hk
      cases hk
  | @cons s t u e hstep hrest ih =>
      rcases ih with ⟨run, hfinal, hall⟩
      rcases h.follows s e t hstep with ⟨r, he, ht⟩ | ⟨_, ht⟩
      · refine ⟨r :: run, ?_, ?_⟩
        · simp only [State.after, List.foldl_cons]
          rw [← ht]
          simpa only [State.after] using hfinal
        · intro k st hk
          cases k with
          | zero =>
              simp only [List.getElem?_cons_zero] at hk
              injection hk with hst
              subst st
              simpa only [List.take_zero, State.after, List.foldl_nil] using hP s e t hstep r he
          | succ k =>
              have hk' : run[k]? = some st := by
                simpa only [List.getElem?_cons_succ] using hk
              have hprev := hall k st hk'
              simpa only [List.take, State.after, List.foldl_cons, ht] using hprev
      · refine ⟨run, ?_, ?_⟩
        · rw [ht] at hfinal
          exact hfinal
        · rw [← ht]
          exact hall

/-- A simulating run follows exactly the reference run its events emit, all of whose steps satisfy
    `P`. -/
theorem simulates_allStepsBy : simulates_allStepsByAussage := by
  intro Sys Ev step emit abs P h hP s es u hrun
  induction hrun with
  | refl s =>
      refine ⟨rfl, ?_⟩
      intro k st hk
      simp only [emitted, List.filterMap_nil, List.getElem?_nil] at hk
      cases hk
  | @cons s t u e es hstep hrest ih =>
      rcases ih with ⟨hfinal, hall⟩
      rcases h.follows s e t hstep with ⟨r, he, ht⟩ | ⟨he, ht⟩
      · have hem : emitted emit (e :: es) = r :: emitted emit es := by
          simp only [emitted, List.filterMap_cons, he]
        rw [hem]
        refine ⟨?_, ?_⟩
        · simp only [State.after, List.foldl_cons]
          rw [← ht]
          simpa only [State.after] using hfinal
        · intro k st hk
          cases k with
          | zero =>
              simp only [List.getElem?_cons_zero] at hk
              injection hk with hst
              subst st
              simpa only [List.take_zero, State.after, List.foldl_nil] using hP s e t hstep r he
          | succ k =>
              have hk' : (emitted emit es)[k]? = some st := by
                simpa only [List.getElem?_cons_succ] using hk
              have hprev := hall k st hk'
              simpa only [List.take, State.after, List.foldl_cons, ht] using hprev
      · have hem : emitted emit (e :: es) = emitted emit es := by
          simp only [emitted, List.filterMap_cons, he]
        rw [hem, ← ht]
        exact ⟨hfinal, hall⟩

/-- A simulating run follows a reference run satisfying `RaceFree`. -/
theorem simulates_raceFree : simulates_raceFreeAussage := by
  intro Sys Ev step emit abs h hP s u hrun hinit
  induction hrun with
  | refl s =>
      exact ⟨[], rfl, by simpa only [RaceFree, State.after, List.foldl_nil] using hinit⟩
  | @cons s t u e hstep hrest ih =>
      rcases h.follows s e t hstep with ⟨r, he, ht⟩ | ⟨_, ht⟩
      · have htInit : ∀ i j, ¬ Race (abs t).events i j := by
          intro i j
          rw [ht]
          exact hP s e t hstep r he i j
        rcases ih htInit with ⟨run, hfinal, hrf⟩
        refine ⟨r :: run, ?_, ?_⟩
        · simp only [State.after, List.foldl_cons]
          rw [← ht]
          simpa only [State.after] using hfinal
        · intro i j
          have hij := hrf i j
          rw [ht] at hij
          simpa only [State.after, List.foldl_cons] using hij
      · have htInit : ∀ i j, ¬ Race (abs t).events i j := by
          rw [ht]
          exact hinit
        rcases ih htInit with ⟨run, hfinal, hrf⟩
        refine ⟨run, ?_, ?_⟩
        · rw [ht] at hfinal
          exact hfinal
        · intro i j
          have hij := hrf i j
          rwa [ht] at hij

/-- The duration charged by a step never lowers any domain's elapsed time. -/
theorem elapsed_step_le : elapsed_step_leAussage := by
  intro s step d
  cases step <;> simp only [Step.apply, State.charge, upd] <;>
    first | exact le_rfl | (split_ifs with h <;> first | (subst d; omega) | exact le_rfl)

/-- Elapsed time grows along every prefix of a reference run. -/
theorem elapsed_prefix_le : elapsed_prefix_leAussage := by
  intro s steps d
  induction steps generalizing s with
  | nil =>
      intro k
      simp only [List.take_nil, State.after, List.foldl_nil]
      exact le_rfl
  | cons st rest ih =>
      intro k
      cases k with
      | zero =>
          simp only [List.take_zero, State.after, List.foldl_nil]
          exact le_rfl
      | succ k =>
          simp only [List.take, State.after, List.foldl_cons]
          exact Nat.le_trans (elapsed_step_le s st d) (ih (Step.apply s st) k)

/-- The projection of the end of a run respects a budget. -/
theorem simulates_budgetFinal : simulates_budgetFinalAussage := by
  intro Sys Ev step emit abs budget h hP s u hrun
  induction hrun with
  | refl s => intro hinit; exact hinit
  | @cons s t u e hstep hrest ih =>
      intro hinit d b hb
      have htInit : ∀ d b, budget d = some b → (abs t).elapsed d ≤ b := by
        intro d' b' hb'
        rcases h.follows s e t hstep with ⟨r, he, ht⟩ | ⟨_, ht⟩
        · rw [ht]
          exact hP s e t hstep r he d' b' hb'
        · rw [ht]
          exact hinit d' b' hb'
      exact ih htInit d b hb

/-- A simulating run follows a reference run satisfying `BudgetsMet`. -/
theorem simulates_budgetsMet : simulates_budgetsMetAussage := by
  intro Sys Ev step emit abs budget h hP s u hrun hinit
  rcases simulates_allSteps h hP hrun with ⟨run, hfinal, _⟩
  refine ⟨run, hfinal, ?_⟩
  intro d b hb j k _ _
  refine Nat.le_trans (Nat.sub_le _ _) ?_
  have hdecomp : (State.after (abs s) (run.take k)).after (run.drop k) = State.after (abs s) run := by
    calc
      (State.after (abs s) (run.take k)).after (run.drop k)
          = List.foldl Step.apply (abs s) (run.take k ++ run.drop k) := by
              simp only [State.after, List.foldl_append]
      _ = State.after (abs s) run := by rw [List.take_append_drop]; rfl
  have hmono : (State.after (abs s) (run.take k)).elapsed d ≤ (State.after (abs s) run).elapsed d := by
    rw [← hdecomp]
    simpa only [List.take_length] using
      (elapsed_prefix_le (State.after (abs s) (run.take k)) (run.drop k) d (run.drop k).length)
  exact Nat.le_trans hmono (by
    rw [← hfinal]
    exact simulates_budgetFinal budget h hP hrun hinit d b hb)

end Gabbro.Core.Ref
