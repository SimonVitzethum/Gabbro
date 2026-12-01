module

public import Core.Trusted.Reading
public import Core.Trusted.Ideal

/-
  The shape of the goal over the trusted base. The model of the language supplies a realisation of machine A
  (its machine, acceptance and the abstraction of its states and steps) and the context of every step. The
  goal says: the realisation is correct for A; every run of an accepted program, read as events, is a
  consistent execution of B with the declared comparison duration and budgets; and every accepted program
  refines its ideal run, whose visible steps are exactly the steps that emit a step of A. The goal theorems of
  the model include this statement for its own realisation; nothing in it is specific to a machine.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies to the trusted base. -/
structure LanguageModel where
  /-- The realisation of machine A. -/
  R : Realization
  /-- The context that makes a step, or `none` for a step of the environment. -/
  actor : R.Program → R.Sys → Option R.Ev → Option Nat

/-- The implementation machine of a program as the ideal construction reads it: a step is visible exactly
    when it emits a step of A, and an error step is one the realisation marks as an error. -/
def LanguageModel.impl (L : LanguageModel) (p : L.R.Program) : IdealRun.Impl where
  State := L.R.Sys
  Label := L.R.Ev
  step := L.R.step p
  actor := L.actor p
  visible e := (L.R.emit e).isSome
  error e := ∃ ev, e = some ev ∧ L.R.isError ev

/-- The goal over the trusted base for the model `L`. -/
def GabbroGoal (L : LanguageModel) : Prop :=
  L.R.Correct ∧
  (∀ p, L.R.accepts p → ∀ {es u}, ReachesBy (L.R.step p) (L.R.init p) es u →
    Consistent (Reading.readB (L.R.abs (L.R.init p)) (emitted L.R.emit es)) (L.R.constDuration p)
      (L.R.budget p)) ∧
  (∀ p, L.R.accepts p → IdealRun.RefinesIdeal (L.impl p) (L.R.init p))

end Gabbro.Core.Goal
