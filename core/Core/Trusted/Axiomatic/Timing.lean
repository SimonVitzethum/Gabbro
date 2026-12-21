module

public import Core.Trusted.Axiomatic.Bounds

/-
  The timing of an execution of B, read off its events as machine A keeps it: timing-cell states before an event, the
  ticks before it with context and duration (the hardware's wall clock reads them), and the time a domain has taken. A
  co-resident party sees every change of the timing cells it shares, with its time.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The timing cell an event leaves in a state, with that state: a touch, a transient run or a touch of the
    outside. -/
def Ev.setsCell : Ev → Option (Nat × Nat)
  | .touch _ cell w => some (cell, w)
  | .spec _ _ _ cell w _ _ => some (cell, w)
  | .noise cell w => some (cell, w)
  | _ => none

/-- The context and duration of a tick. -/
def Ev.tickOf : Ev → Option (Ctx × Nat)
  | .tick c d _ => some (c, d)
  | .spec c _ _ _ _ _ ds => some (c, ds)
  | _ => none

/-- A choice of the environment: a touch of the outside (cell and state), the script of the choices of a
    transient run, or a fault of a register (never the address its context stands at, which may depend on a
    secret). -/
def Ev.noiseOf : Ev → Option Ev
  | .noise cell w => some (.noise cell w)
  | .spec c _ n _ _ sc ds => some (.spec c 0 n 0 0 sc ds)
  | .glitch c _ r v h => some (.glitch c 0 r v h)
  | .glitchPc c _ r v h npc => some (.glitchPc c 0 r v h npc)
  | _ => none

/-- The state of the timing cell `cell` before event `j`: what the last touch, transient run or touch of the
    outside on it before `j` left, or the run's start timing state `x.ua0 cell` when none did (a crash
    keeps the cells, so the fold runs on over a crash; only the first start is seeded). -/
def Execution.uarchAt (x : Execution) (j cell : Nat) : Nat :=
  (List.range j).foldl (fun w i => ((x.event i).bind Ev.setsCell).elim w fun p => if p.1 = cell then p.2 else w)
    (x.ua0 cell)

/-- The ticks before event `j`, each with its context and duration, in order, with the entries a clock
    jump added: the program's timeline, as A keeps it. -/
def Execution.timelineBefore (x : Execution) (j : Nat) : List (Ctx × Nat) :=
  (List.range j).filterMap fun i => match x.event i with
    | some (.clockJump c d) => some (c, d)
    | ev => ev.bind Ev.tickOf

/-- The time domain `dm` has taken before event `j`, each tick charged by `f`. -/
def Execution.elapsedWith (x : Execution) (f : Nat → Nat) (dm j : Nat) : Nat :=
  ((List.range j).map fun k => ((x.event k).bind Ev.tickOf).elim 0 fun p => if f k = dm then p.2 else 0).sum

/-- The event has a tick of its own (instruction effect or tick itself); arrivals, crashes, faults, touches,
    transient runs, noise, write-backs and register faults have none and are timed when they happen. -/
def Ev.hasTick : Ev → Bool
  | .tick .. => true
  | .recv .. | .crash | .crashWarm | .fault .. | .noise .. | .writeBack .. | .spec .. | .touch .. | .glitch ..
      | .glitchPc ..
      | .clockJump .. |
      .resetDev .. => false
  | _ => true

open Classical in
/-- The wall time of event `i`: the wall clock `wall` over the timeline up to and including the tick of the
    instruction that produced the event (its effect precedes its tick); tickless events are timed when they
    happen. An outside party times an arrival by this clock, so a wait on another domain shows in it. -/
noncomputable def Execution.wallAt (x : Execution) (wall : List (Ctx × Nat) → Nat) (i : Nat) : Nat :=
  let m := if (x.event i).any Ev.hasTick then (((List.range x.size).filter fun j => i ≤ j ∧ ((x.event j).bind
    Ev.tickOf).any fun p => p.1 = (x.event i).elim 0 Ev.ctx).head?.map (· + 1)).getD i else i
  wall (x.timelineBefore m)

/-- The time at `j` as an outside observer sees it: the wall time of the ticks before `j`, since
    outside observations are timed by the wall clock, at every level. -/
noncomputable def Execution.obsTime (x : Execution) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool)
    (level : Nat → Nat) (ℓ j : Nat) : Nat :=
  wall (x.timelineBefore j)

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

/-- What the outside sees of the timing cells it shares along the execution: every change after an event,
    with the wall-clock time it showed, as a co-resident party with a clock probes them. -/
noncomputable def Execution.sharedSeen (x : Execution) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) :
    List ((Nat → Option Nat) × Nat) :=
  changesB ((List.range x.size).map fun j => (x.sharedViewAt shared (j + 1), wall (x.timelineBefore (j + 1))))

/-- The outside's touches of shared timing cells, transient starts and register faults, in order. -/
def Execution.noiseList (x : Execution) : List Ev :=
  (List.range x.size).filterMap fun i => (x.event i).bind Ev.noiseOf

open Gabbro.Core.Ref in
/-- The clock readings of the contexts of domain `d` along an execution, as machine B sees them. -/
noncomputable def Execution.clockReads (x : Execution) (d : Domain) : List Nat :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.clockRead c v) => if x.domainAtDet c i = d then some v else none
    | _ => none

open Gabbro.Core.Ref in
/-- The durations of the events of domain `d` along an execution, as machine B counts them. -/
noncomputable def Execution.domainDurations (x : Execution) (d : Domain) : List Nat :=
  (List.range x.size).filterMap fun i => (x.event i).bind fun e =>
    if x.domainAtDet e.ctx i = d then e.archDuration else none

open Gabbro.Core.Ref in
/-- Time isolation over machine B, two-run form (as `Ref.TimeIsolation` over A): in an isolated
    domain, the clock readings are a function of the domain's own event durations; no other
    domain's timing is visible. -/
noncomputable def TimeIsolation (isolated : Domain → Prop) (execs : Execution → Prop) : Prop :=
  ∀ x y, execs x → execs y → ∀ d, isolated d →
    x.domainDurations d = y.domainDurations d → x.clockReads d = y.clockReads d

end Gabbro.Core.Axiomatic
