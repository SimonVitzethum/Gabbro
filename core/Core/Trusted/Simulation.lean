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
  This file holds definitions and statements only; the proofs live in
  `Trusted/Proofs/Ref/SimulationProofs`.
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

/-- Finite runs of a system together with the events they take, first event first. -/
inductive ReachesBy {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop) :
    Sys → List (Option Ev) → Sys → Prop where
  | refl (s : Sys) : ReachesBy step s [] s
  | cons {s t u : Sys} (e : Option Ev) {es : List (Option Ev)} :
      step s e t → ReachesBy step t es u → ReachesBy step s (e :: es) u

/-- The reference run that a list of system events stands for: its visible events, in order. -/
def emitted {Ev : Type} (emit : Option Ev → Option Step) (es : List (Option Ev)) : Run :=
  es.filterMap emit

/-- Every visible step satisfies `P` on the projection before it. -/
def VisibleSteps {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop)
    (emit : Option Ev → Option Step) (abs : Sys → State) (P : State → Step → Prop) : Prop :=
  ∀ s e t, step s e t → ∀ r, emit e = some r → P (abs s) r

/-- The projection of a run follows a reference run all of whose steps satisfy `P`. -/
def simulates_allStepsAussage : Prop :=
  ∀ {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State} {P : State → Step → Prop},
    Simulates step emit abs → VisibleSteps step emit abs P →
    ∀ {s u : Sys}, Reaches step s u →
      ∃ run : Run, abs u = State.after (abs s) run ∧ AllSteps (abs s) run P

/-- The projection of a run follows exactly the reference run its own events emit, and all of that
    run's steps satisfy `P`: the guarantee is about the path taken, not about some other run. -/
def simulates_allStepsByAussage : Prop :=
  ∀ {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State} {P : State → Step → Prop},
    Simulates step emit abs → VisibleSteps step emit abs P →
    ∀ {s : Sys} {es : List (Option Ev)} {u : Sys}, ReachesBy step s es u →
      abs u = State.after (abs s) (emitted emit es) ∧ AllSteps (abs s) (emitted emit es) P

/-- A step is race-free when the events it produces have no race. -/
def raceStepProp (s : State) (step : Step) : Prop :=
  ∀ i j, ¬ Race (Step.apply s step).events i j

/-- A run of a simulating system follows a reference run satisfying `RaceFree`, given race-free
    initial events and race-free visible steps. -/
def simulates_raceFreeAussage : Prop :=
  ∀ {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State},
    Simulates step emit abs → VisibleSteps step emit abs raceStepProp →
    ∀ {s u : Sys}, Reaches step s u →
      (∀ i j, ¬ Race (abs s).events i j) →
      ∃ run : Run, abs u = State.after (abs s) run ∧ RaceFree (abs s) run

/-- The duration charged by a step never lowers any domain's elapsed time. -/
def elapsed_step_leAussage : Prop :=
  ∀ (s : State) (step : Step) (d : Domain), s.elapsed d ≤ (Step.apply s step).elapsed d

/-- Elapsed time grows along every prefix of a reference run. -/
def elapsed_prefix_leAussage : Prop :=
  ∀ (s : State) (steps : Run) (d : Domain) (k : Nat),
    s.elapsed d ≤ (State.after s (steps.take k)).elapsed d

/-- The budget bound of every step, on the projection before the step. -/
def budgetStepProp (budget : Domain → Option Nat) (s : State) (step : Step) : Prop :=
  ∀ d b, budget d = some b → (Step.apply s step).elapsed d ≤ b

/-- The projection of the end of a run respects a budget when the start and every visible step do. -/
def simulates_budgetFinalAussage : Prop :=
  ∀ {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State} (budget : Domain → Option Nat),
    Simulates step emit abs → VisibleSteps step emit abs (budgetStepProp budget) →
    ∀ {s u : Sys}, Reaches step s u →
      (∀ d b, budget d = some b → (abs s).elapsed d ≤ b) →
      ∀ d b, budget d = some b → (abs u).elapsed d ≤ b

/-- A run of a simulating system follows a reference run satisfying `BudgetsMet`. -/
def simulates_budgetsMetAussage : Prop :=
  ∀ {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {emit : Option Ev → Option Step} {abs : Sys → State} (budget : Domain → Option Nat),
    Simulates step emit abs → VisibleSteps step emit abs (budgetStepProp budget) →
    ∀ {s u : Sys}, Reaches step s u →
      (∀ d b, budget d = some b → (abs s).elapsed d ≤ b) →
      ∃ run : Run, abs u = State.after (abs s) run ∧ BudgetsMet budget (abs s) run

end Gabbro.Core.Ref
