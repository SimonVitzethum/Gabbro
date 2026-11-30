module

public import Core.Trusted.Properties
public import Mathlib

/-
  What it means that a system implements `Ref`, and what follows. A system is any transition
  relation `step` over states `Sys` with events `Ev`; `abs` projects a state onto `Ref.State`, and
  `emit` names the reference step an event stands for (none: invisible). The system simulates `Ref`
  when every step either performs exactly the emitted reference step on the projection or leaves
  the projection unchanged. Every guarantee of `Properties` and `Properties2` then holds of the
  reference run that the projection of a finite run follows, as soon as every visible step carries
  the single-step property of that guarantee. The statements mention nothing but `Ref`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every step of `step` is a reference step on the projection or invisible. -/
structure Simulates {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop)
    (emit : Option Ev → Option Step) (abs : Sys → State) : Prop where
  follows : ∀ s e t, step s e t →
    (∃ r, emit e = some r ∧ abs t = Step.apply (abs s) r) ∨ (emit e = none ∧ abs t = abs s)

/-- Finite runs of a system. -/
inductive Reaches {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop) : Sys → Sys → Prop where
  | refl (s : Sys) : Reaches step s s
  | cons {s t u : Sys} (e : Option Ev) : step s e t → Reaches step t u → Reaches step s u

/-- Every visible step satisfies `P` on the projection before it. -/
def VisibleSteps {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop)
    (emit : Option Ev → Option Step) (abs : Sys → State) (P : State → Step → Prop) : Prop :=
  ∀ s e t, step s e t → ∀ r, emit e = some r → P (abs s) r

/-- The projection of a run follows a reference run all of whose steps satisfy `P`. -/
theorem simulates_allSteps {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State} {P : State → Step → Prop}
    (h : Simulates step emit abs) (hP : VisibleSteps step emit abs P) {s u : Sys}
    (hrun : Reaches step s u) :
    ∃ run : Run, abs u = State.after (abs s) run ∧ AllSteps (abs s) run P := by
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

/-- A step is race-free when the events it produces have no race. -/
def raceStepProp (s : State) (step : Step) : Prop :=
  ∀ i j, ¬ Race (Step.apply s step).events i j

/-- A run of a simulating system follows a reference run satisfying `RaceFree`, given race-free
    initial events and race-free visible steps. -/
theorem simulates_raceFree {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State}
    (h : Simulates step emit abs) (hP : VisibleSteps step emit abs raceStepProp) {s u : Sys}
    (hrun : Reaches step s u) (hinit : ∀ i j, ¬ Race (abs s).events i j) :
    ∃ run : Run, abs u = State.after (abs s) run ∧ RaceFree (abs s) run := by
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
theorem elapsed_step_le (s : State) (step : Step) (d : Domain) :
    s.elapsed d ≤ (Step.apply s step).elapsed d := by
  cases step <;> simp only [Step.apply, State.charge, upd] <;>
    first | exact le_rfl | (split_ifs with h <;> first | (subst d; omega) | exact le_rfl)

/-- Elapsed time grows along every prefix of a reference run. -/
theorem elapsed_prefix_le (s : State) (steps : Run) (d : Domain) :
    ∀ k, s.elapsed d ≤ (State.after s (steps.take k)).elapsed d := by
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

/-- The budget bound of every step, on the projection before the step. -/
def budgetStepProp (budget : Domain → Option Nat) (s : State) (step : Step) : Prop :=
  ∀ d b, budget d = some b → (Step.apply s step).elapsed d ≤ b

/-- The projection of the end of a run respects a budget when the start and every visible step do. -/
theorem simulates_budgetFinal {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State} (budget : Domain → Option Nat)
    (h : Simulates step emit abs) (hP : VisibleSteps step emit abs (budgetStepProp budget))
    {s u : Sys} (hrun : Reaches step s u) :
    (∀ d b, budget d = some b → (abs s).elapsed d ≤ b) →
    ∀ d b, budget d = some b → (abs u).elapsed d ≤ b := by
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

/-- A run of a simulating system follows a reference run satisfying `BudgetsMet`. -/
theorem simulates_budgetsMet {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State} (budget : Domain → Option Nat)
    (h : Simulates step emit abs) (hP : VisibleSteps step emit abs (budgetStepProp budget))
    {s u : Sys} (hrun : Reaches step s u)
    (hinit : ∀ d b, budget d = some b → (abs s).elapsed d ≤ b) :
    ∃ run : Run, abs u = State.after (abs s) run ∧ BudgetsMet budget (abs s) run := by
  rcases simulates_allSteps h hP hrun with ⟨run, hfinal, _⟩
  refine ⟨run, hfinal, ?_⟩
  intro k d b hb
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
