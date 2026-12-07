module

public import Core.Trusted.Code

/-
  What other software on the same hardware sees. A timing cell the outside shares (`Hw.outsideTouches`) is
  read by the outside as well as written: a co-resident party probes its state (cache lines, predictor
  entries) at any time. A run of A is therefore seen with every change of the states of the shared
  timing cells and the wall-clock time at which it showed (a probe has a clock), and with the outside's own
  changes to them.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A finite run from `u`: every step with the state after it. -/
inductive Trace {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop) : Sys → List (Option Ev × Sys) → Prop where
  | nil (u : Sys) : Trace step u []
  | cons {u v : Sys} {e : Option Ev} {tr : List (Option Ev × Sys)} :
      step u e v → Trace step v tr → Trace step u ((e, v) :: tr)

open Classical in
/-- The changes of a timed list: each entry whose value differs from the one before, with the time it first
    showed; what a probe that reads a clock sees. -/
noncomputable def changesOf {α : Type} (l : List (α × Nat)) : List (α × Nat) :=
  l.foldr (fun a acc => match acc with
    | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
    | [] => [a]) []

/-- The states of the timing cells the outside shares, in the state `u`. -/
def sharedView (hw : Hw) (u : CSys) : Nat → Option Nat :=
  fun cell => if hw.outsideTouches cell then some (u.uarch cell) else none

/-- What the outside sees of the shared timing cells along a run: every change of their states with the
    wall-clock time it showed, as a co-resident party with a clock probes them (Prime+Probe measures when a
    line changed, not only that it did). -/
noncomputable def sharedSeen (hw : Hw) (tr : List (Option CEv × CSys)) : List ((Nat → Option Nat) × Nat) :=
  changesOf (tr.map fun p => (sharedView hw p.2, hw.wall p.2.timeline))

/-- What the environment chooses along a run, in order: the outside's own changes to the timing cells it shares,
    the faults of registers with the address they strike at, and where transient runs start with the script of
    their choices (the predictor is trained by the environment; how far a run goes follows its script). -/
def noiseOf (tr : List (Option CEv × CSys)) : List CEv :=
  tr.filterMap fun p => match p.1 with
    | some (.noise cell w) => some (.noise cell w)
    | some (.glitch c pc r v cap) => some (.glitch c pc r v cap)
    | some (.spec c pc _ _ _ sc) => some (.spec c pc 0 0 0 sc)
    | _ => none

end Gabbro.Core.Ref
