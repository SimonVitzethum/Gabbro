module

public import Core.Trusted.Axiomatic.Bounds

/-
  The timing of an execution of B, read off its events as machine A keeps it: the state of every timing cell
  before an event is what the last touch of an instruction, transient run or touch of the outside on that
  cell before it left (zero before any); the timeline before an event is the ticks before it, each with its
  context and duration, from which the hardware's wall clock reads; the time a domain has taken is the sum of
  the ticks charged to it. A co-resident party sees every change of the timing
  cells it shares with the time it showed, and touches them itself.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The timing cell an event leaves in a state, with that state: a touch, a transient run or a touch of the
    outside. -/
def Ev.setsCell : Ev → Option (Nat × Nat)
  | .touch _ cell w => some (cell, w)
  | .spec _ _ _ cell w _ => some (cell, w)
  | .noise cell w => some (cell, w)
  | _ => none

/-- The context and duration of a tick. -/
def Ev.tickOf : Ev → Option (Ctx × Nat)
  | .tick c d => some (c, d)
  | _ => none

/-- A choice of the environment: a touch of the outside (cell and state), the script of the choices of a
    transient run, or a fault of a register (never the address its context stands at, which may depend on a
    secret). -/
def Ev.noiseOf : Ev → Option Ev
  | .noise cell w => some (.noise cell w)
  | .spec c _ _ _ _ sc => some (.spec c 0 0 0 0 sc)
  | .glitch c _ r v h => some (.glitch c 0 r v h)
  | _ => none

/-- The state of the timing cell `cell` before event `j`: what the last touch, transient run or touch of the
    outside on it before `j` left, or zero. -/
def Execution.uarchAt (x : Execution) (j cell : Nat) : Nat :=
  (List.range j).foldl (fun w i => ((x.event i).bind Ev.setsCell).elim w fun p => if p.1 = cell then p.2 else w) 0

/-- The ticks before event `j`, each with its context and duration, in order: the program's timeline, as A
    keeps it. -/
def Execution.timelineBefore (x : Execution) (j : Nat) : List (Ctx × Nat) :=
  (List.range j).filterMap fun i => (x.event i).bind Ev.tickOf

/-- The time domain `dm` has taken before event `j` when the tick at each event `k` is charged to the domain
    `f k`: the durations of the ticks before `j` charged to `dm`. -/
def Execution.elapsedWith (x : Execution) (f : Nat → Nat) (dm j : Nat) : Nat :=
  ((List.range j).map fun k => ((x.event k).bind Ev.tickOf).elim 0 fun p => if f k = dm then p.2 else 0).sum

open Classical in
/-- The changes of a timed list: each entry whose value differs from the one before, with the time it first
    showed; what a probe that reads a clock sees. -/
noncomputable def changesB {α : Type} (l : List (α × Nat)) : List (α × Nat) :=
  l.foldr (fun a acc => match acc with
    | b :: rest => if a.1 = b.1 then a :: rest else a :: acc
    | [] => [a]) []

/-- The states of the timing cells the outside shares (`shared`) before event `j`. -/
def Execution.sharedViewAt (x : Execution) (shared : Nat → Bool) (j : Nat) : Nat → Option Nat :=
  fun cell => if shared cell then some (x.uarchAt j cell) else none

/-- What the outside sees of the timing cells it shares along the execution, as over A: every change of their
    states after an event, with the time the wall clock `wall` showed, as a co-resident party with a clock
    probes them. -/
noncomputable def Execution.sharedSeen (x : Execution) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) :
    List ((Nat → Option Nat) × Nat) :=
  changesB ((List.range x.size).map fun j => (x.sharedViewAt shared (j + 1), wall (x.timelineBefore (j + 1))))

/-- The outside's own touches of the timing cells it shares, the starts of transient runs and the faults of
    registers, in order. -/
def Execution.noiseList (x : Execution) : List Ev :=
  (List.range x.size).filterMap fun i => (x.event i).bind Ev.noiseOf

end Gabbro.Core.Axiomatic
