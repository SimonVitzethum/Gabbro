module

public import Core.Trusted.Realization
public import Core.Trusted.Reading
public import Core.Trusted.Ideal

/-
  The shape of the goal over the trusted base. The model of the language supplies one realisation of
  machine A. The goal says: the realisation is correct for A; under its hardware rows every run of an
  accepted program, read as events, is a consistent execution of B with the declared comparison duration
  and budgets; and every accepted program refines its ideal run, whose visible steps are exactly the steps
  that emit a step of A. The only premises anywhere are the hardware rows (and, for progress inside
  `Correct`, the fairness of hardware and host OS). Nothing in it is specific to a machine.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The implementation machine of a program under the hardware choice `h` as the ideal construction
    reads it: a step is visible exactly when it emits a step of A, and an error step is one the
    realisation marks as an error. -/
def impl (R : Realization) (p : R.Program) (h : R.Hw) : IdealRun.Impl where
  State := Sys R.Local
  Label := R.Ev
  step := R.step p h
  actor := fun _ e => R.actor e
  visible e := (R.emit e).isSome
  error e := ∃ ev, e = some ev ∧ R.isError ev

/-- The goal over the trusted base for the realisation `R`. -/
def GabbroGoal (R : Realization) : Prop :=
  R.Correct ∧
  (∀ p h, R.accepts p → R.rows p h → ∀ {es u}, ReachesBy (R.step p h) (R.init p) es u →
    Consistent (Reading.readB (State.empty (R.initDom p)) (emitted R.emit es)) (R.decl p).constDuration
      (R.decl p).budget) ∧
  (∀ p h, R.accepts p → R.rows p h → IdealRun.RefinesIdeal (impl R p h) (R.init p))

end Gabbro.Core.Goal
