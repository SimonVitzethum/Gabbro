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

/-- The timing cell an event leaves in a state, with that state: a touch, a transient run or a touch of the outside. -/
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

/-- A choice of the environment: a touch of the outside (cell and state), the script of the choices of a transient run,
    or a fault of a register (never the address its context stands at, which may depend on a secret). -/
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

/-- The entries the clock of context `c` goes by at event `i`: the ticks and transient runs before `i` with no crash in
    between, and in a time-partitioned domain only those of that domain (`domainAtDet`). -/
noncomputable def Execution.clockTicks (x : Execution) (isolated : Nat → Bool) (c i : Nat) : List (Ctx × Nat) :=
  ((List.range i).filter fun j => (List.range i).all fun k =>
    decide (k ≤ j) || !((x.event k).any fun e => e matches .crash | .crashWarm)).filterMap fun j =>
      ((x.event j).bind Ev.tickOf).filter fun p =>
        !isolated (x.domainAtDet c i) || x.domainAtDet p.1 j == x.domainAtDet c i

/-- The crashes before event `i`, cold and warm ones: the number of the start `i` lies in. -/
def Execution.startNo (x : Execution) (i : Nat) : Nat :=
  ((List.range i).filter fun k => (x.event k).any fun e => e matches .crash | .crashWarm).length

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

/-- The clock prefix leg over B, single-run form: a clock reading of a context whose domain (`domainAtDet`) is isolated
    is the hardware's reading `clock`, in the start the read lies in, of a list that holds, for each event of that
    domain since the last crash before the read, in order, its context and duration, and nothing else. -/
def ClockPrefix (isolated : Nat → Prop) (clock : Nat → List (Ctx × Nat) → Nat) (execs : Execution → Prop) : Prop :=
  ∀ x, execs x → ∀ i c v, x.event i = some (.clockRead c v) → isolated (x.domainAtDet c i) →
    v = clock (x.startNo i) (x.clockTicks (fun _ => true) c i)

/-- Readings go forward over B: every clock reading is below `2 ^ 64`, and of two readings with no crash event between
    them the later is no smaller, when neither domain is time-partitioned or both are the same. -/
def ClockForward (isolated : Nat → Bool) (execs : Execution → Prop) : Prop :=
  ∀ x, execs x → ∀ i c v, x.event i = some (.clockRead c v) → v < 2 ^ 64 ∧
    ∀ j c' v', i < j → x.event j = some (.clockRead c' v') →
      (∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) →
      (isolated (x.domainAtDet c i) = false ∧ isolated (x.domainAtDet c' j) = false ∨
        x.domainAtDet c i = x.domainAtDet c' j) → v ≤ v'

end Gabbro.Core.Axiomatic
