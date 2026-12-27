module

public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Decl

/-
  Confinement of components: a context of the program uses only declared channels, each the name of one party; one
  with a declared reach sends only on the channels and asks only the questions of its reach, passes no handle to an
  outside party or a declared device (the goal names devices as outside here), starts only contexts whose declared
  reach lies within its own, and forces no context out (a forced exit hands it the victim's handles, authority it was
  not granted). So a component (a library, a dependency) declared with a reach reaches nothing of the outside beyond
  it, whatever its code does, and neither do the contexts it starts; what the program itself hands it (a handle to a
  device's mailbox) is authority the program grants it.
 -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The reach `r` lies within the reach `r'`. -/
def reachWithin (r r' : List Nat × List Nat) : Prop := (∀ ch ∈ r.1, ch ∈ r'.1) ∧ ∀ q ∈ r.2, q ∈ r'.2

/-- A step keeps the declared reach of its context, and a context of the program uses declared channels only (a random
    question goes to the machine's own source, to no party). -/
def reachAt (decl : Decl) (_ : State) : Step → Prop
  | .send c _ ch _ _ => decl.mayUse c ch ∧ ∀ r, decl.reach c = some r → ch ∈ r.1
  | .ask c q => (decl.random q = [] → decl.mayUse c q) ∧ ∀ r, decl.reach c = some r → q ∈ r.2
  | .grant c d _ _ _ => ∀ r, decl.reach c = some r → decl.outside d = false
  | .share c d _ _ => ∀ r, decl.reach c = some r → decl.outside d = false
  | .spawn c c' _ => ∀ r, decl.reach c = some r → ∃ r', decl.reach c' = some r' ∧ reachWithin r' r
  | .preempt c _ shp => ∀ r, decl.reach c = some r → False
  | _ => True

/-- Reach in a run of A: every step keeps the declared reach of its context. -/
def ReachKept (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (reachAt decl)

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event keeps the declared reach of its context and uses declared channels only, as in A. -/
def reachOk (reach : Ctx → Option (List Nat × List Nat)) (outside : Ctx → Bool) (channel : Nat → Option (Ctx × Nat))
    (random : Nat → List Nat) : Ev → Prop
  | .send c _ ch _ _ => (outside c = false → (channel ch).isSome = true) ∧ ∀ r, reach c = some r → ch ∈ r.1
  | .ask c q => (random q = [] → outside c = false → (channel q).isSome = true) ∧ ∀ r, reach c = some r → q ∈ r.2
  | .grant c d _ _ _ => ∀ r, reach c = some r → outside d = false
  | .share c d _ _ => ∀ r, reach c = some r → outside d = false
  | .spawn c c' _ => ∀ r, reach c = some r → ∃ r', reach c' = some r' ∧ reachWithin r' r
  | .preempt c _ _ shp => ∀ r, reach c = some r → False
  | _ => True

/-- Reach in an execution of B: every event keeps the declared reach of its context. -/
def Execution.ReachKept (x : Execution) (reach : Ctx → Option (List Nat × List Nat)) (outside : Ctx → Bool)
    (channel : Nat → Option (Ctx × Nat)) (random : Nat → List Nat) : Prop :=
  ∀ i e, x.event i = some e → reachOk reach outside channel random e

/-- The faults of the memory in the execution hit at most `k` words, each counted once (as on S). -/
def Execution.FaultsAtMost (x : Execution) (k : Nat) : Prop :=
  ∃ ls : List Nat, ls.length ≤ k ∧ ∀ i l v, x.event i = some (.fault l v) → l ∈ ls

/-- The event at `i` marks the point `p` after a fault of the memory came: the detection of a fault. -/
def Execution.detects (x : Execution) (p : Option Nat) (i : Nat) : Bool :=
  match p, x.event i with
  | some p, some (.mark _ p') => p' == p && (List.range i).any fun j => match x.event j with
    | some (.fault ..) => true
    | _ => false
  | _, _ => false

/-- The events of context `c` in program order, read through `f`, before any context first detects a fault (all of
    them when none does). -/
def Execution.BeforeDetection (x : Execution) (f : Ev → Ev) (c : Ctx) (p : Option Nat) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise x.po ∧
    (∀ i, i ∈ is ↔ ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) ∧
    (is.takeWhile fun i => !(List.range (i + 1)).any fun j => x.detects p j).map (fun i => (x.event i).map f) =
      es.map some

/-- The first step at which some context detects a fault at the point `p`, if any. -/
def Execution.firstDetection (x : Execution) (p : Option Nat) : Option Nat :=
  (List.range x.size).find? fun i => x.detects p i

/-- The steps environment/hardware choose in an execution up to step `n` (`n` none = all), but its memory
faults, untimed, in order: crashes, register faults (no program address — the program decides it), outside
touches, write-backs, outside-party writes (outside reads follow the program: no environment choice), and
outside grants/shares/creations (handle/cell chosen by the party). Answers compared context by context
(`FaultsMasked`). Not fixed: where these fall between program steps, step durations, program cell places —
but where an outside write lands. -/
def Execution.envUpTo (x : Execution) (outside : Ctx → Bool) (n : Option Nat) : List Ev :=
  ((List.range x.size).filter fun i => match n with
    | some n => decide (i ≤ n)
    | none => true).filterMap fun i => (x.event i).bind fun e => match e with
    | .crash | .crashWarm | .noise .. | .writeBack _ => some e.untimed
    | .glitch c _ r v h => some (.glitch c 0 r v h)
    | .glitchPc c _ r v h npc => some (.glitchPc c 0 r v h npc)
    | .access _ ev _ _ => if outside ev.ctx = true ∧ ev.kind.writes = true then some e.untimed else none
    | .grant c _ _ _ _ => if outside c = true then some e.untimed else none
    | .share c _ _ _ => if outside c = true then some e.untimed else none
    | .alloc c .. | .allocFresh c .. => if outside c = true then some e.untimed else none
    | _ => none

/-- Faults of memory are masked: every execution in `E` with at most `k` memory faults has a fault-free
execution in `E` (register faults fixed to those of the faulty execution by `envUpTo`, not masked) in which
every context received/sent/passed/created/ended/erased/persisted/spawned/joined/forced-out/switched/
ended/wrapped/operated/compared/protected/locked/wrote as it did, in the same order of those events: exactly when no
context detected a fault, at least those before the first detection of any context at point `p` when one did; with `p`
none, faults are corrected undetected. After it the contexts, which may have told each other, follow the fault logic of
the program under every other guarantee.
`p` is a memory-fault detection only (no fault-free execution marks it). The comparison execution has
exactly `envUpTo`'s other environment/hardware choices (to that detection), inventing none. -/
def FaultsMasked (E : Execution → Prop) (outside : Ctx → Bool) (k : Nat) (p : Option Nat) : Prop :=
  (∀ pt, p = some pt → ∀ y, E y → (∀ i l v, y.event i ≠ some (.fault l v)) → ∀ i c, y.event i ≠ some (.mark c pt)) ∧
  ∀ x, E x → x.FaultsAtMost k → ∃ y, E y ∧ (∀ i l v, y.event i ≠ some (.fault l v)) ∧
    (match x.firstDetection p with
      | some n => x.envUpTo outside (some n) <+: y.envUpTo outside none
      | none => y.envUpTo outside none = x.envUpTo outside none) ∧
    ∀ c es es', x.BeforeDetection Ev.untimed c p es → y.ThreadIs Ev.untimed c es' →
      es.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect) <+:
        es'.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect) ∧
      ((∀ i, x.detects p i = false) →
        es.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect) =
          es'.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect))

end Gabbro.Core.Axiomatic
