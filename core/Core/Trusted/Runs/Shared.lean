module

public import Core.Trusted.Code

/-
  What other software on the same hardware sees. A timing cell the outside shares (`Hw.outsideTouches`) is
  read by the outside as well as written: a co-resident party probes its state (cache lines, predictor
  entries) at any time. A run of A is therefore seen with the states of the shared timing cells after
  every step, up to repetition (a probe sees changes, not how long nothing changed), and with the outside's
  own changes to them.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A finite run from `u`: every step with the state after it. -/
inductive Trace {Sys Ev : Type} (step : Sys → Option Ev → Sys → Prop) : Sys → List (Option Ev × Sys) → Prop where
  | nil (u : Sys) : Trace step u []
  | cons {u v : Sys} {e : Option Ev} {tr : List (Option Ev × Sys)} :
      step u e v → Trace step v tr → Trace step u ((e, v) :: tr)

open Classical in
/-- A list without repetitions of neighbours: what a probe that sees changes sees. -/
noncomputable def destutter {α : Type} (l : List α) : List α :=
  l.foldr (fun a acc => match acc with
    | b :: _ => if a = b then acc else a :: acc
    | [] => [a]) []

/-- The states of the timing cells the outside shares, in the state `u`. -/
def sharedView (hw : Hw) (u : CSys) : Nat → Option Nat :=
  fun cell => if hw.outsideTouches cell then some (u.uarch cell) else none

/-- What the outside sees of the shared timing cells along a run: their states after every step, up to
    repetition. -/
noncomputable def sharedSeen (hw : Hw) (tr : List (Option CEv × CSys)) : List (Nat → Option Nat) :=
  destutter (tr.map fun p => sharedView hw p.2)

/-- The outside's own changes to the timing cells it shares along a run, in order. -/
def noiseOf (tr : List (Option CEv × CSys)) : List (Nat × Nat) :=
  tr.filterMap fun p => match p.1 with
    | some (.noise cell w) => some (cell, w)
    | _ => none

end Gabbro.Core.Ref
