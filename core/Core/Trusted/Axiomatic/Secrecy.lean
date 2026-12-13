module

public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Timing
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Platform.Hardware

/-
  Noninterference over machine B, for every observer level `ℓ`. The observer at level `ℓ` is all outside
  parties whose clearance is at most `ℓ`, together. It sees, each with the time at which it happens:
  every send of the program on a channel up to `ℓ` that is not a declared release (a release is declared for a context and a channel; a send merely marked as a release is still seen), every question the program
  asks the outside, every change the program makes to a cell the observer can read, or to memory the observer can read later before anything overwrites it (a write, a creation, an
  erasure, the end of its life, a making read-only, a wrap into it, which in A and B leaves the cell's words
  as they are, the wrapped key standing for a value that reveals nothing of the key), every word of such a
  cell the program reads (the observer shares its lines and sees which it touched), and every handle the
  program passes to one of its parties. The contexts of the program in a domain of level at most `ℓ` belong
  to the observer too: it sees every value they read and every clock they read. The observer can read a cell when one of its parties holds a handle
  to it at some event, and every cell when one of its parties is unconfined. The time of an event is the
  sum of the durations of all earlier events, since every domain delays every other on shared hardware;
  for a time-partitioned domain it is the sum over the earlier events of that domain.
  What enters a run from outside the program is an answer, a write of an outside party, and a crash or a
  fault of the memory from the hardware or the host; an answer above
  `ℓ` and a write of an outside party into a cell above `ℓ` are secret at `ℓ`. A set of executions is
  noninterferent at `ℓ` when every execution in it is matched by one in it whose secrets at `ℓ` are all
  zero, with the same inputs, outside touches, timed observations and shared cells, as over A: what the
  observer sees, and when, could have happened without any secret.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What the observer sees of the program. -/
inductive Obs where
  | sent (c : Ctx) (channel qid payload : Nat)
  | asked (c : Ctx) (qid : Nat)
  | wrote (c : Ctx) (loc value : Nat)
  | created (c : Ctx) (base size gen : Nat)
  | erased (c : Ctx) (base gen : Nat)
  | ended (c : Ctx) (base gen : Nat)
  | narrowed (c : Ctx) (base gen : Nat)
  | wrapped (c : Ctx) (dest : Nat)
  | gained (d : Ctx) (h : Handle)
  | read (c : Ctx) (loc value : Nat)
  | clock (c : Ctx) (value : Nat)
  /-- A context read the word `loc` of memory an outside party at the level can read too: the party sees
      which of its lines the context touched (Flush+Reload, a coherence probe, the trap of an emulated window). -/
  | touched (c : Ctx) (loc : Nat)
  /-- A context of the program ended (by its own stop or by being forced out): low termination is observed. -/
  | ctxEnded (c : Ctx)
  deriving DecidableEq

/-- What enters a run from outside the program: an answer, a write of an outside party, a crash or a fault
    of the memory from the hardware or the host. -/
inductive Input where
  | answer (c : Ctx) (qid label payload : Nat)
  | written (d : Ctx) (loc value : Nat)
  | crash
  | fault (loc value : Nat)
  deriving DecidableEq

/-- The outside party `d` belongs to the observer at level `ℓ`. -/
def Observer (outside : Ctx → Bool) (clearance : Ctx → Nat) (ℓ d : Nat) : Prop :=
  outside d = true ∧ Flows (clearance d) ℓ

/-- The observer at level `ℓ` can read the cell `(base, gen)`: one of its parties is unconfined, or holds a
    handle to that cell at some event. -/
def Execution.ReadableCell (x : Execution) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat)
    (base gen : Nat) : Prop :=
  ∃ d, Observer outside clearance ℓ d ∧
    (conf d = false ∨ ∃ h' j, x.Holds d h' j ∧ h'.base = base ∧ h'.gen = gen)

/-- The observer at level `ℓ` can read the location `l`: one of its parties is unconfined, or holds a
    handle at some event to a cell whose pages contain `l` (the protection maps whole pages). -/
def Execution.ReadableLoc (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat)
    (l : Nat) : Prop :=
  ∃ d, Observer outside clearance ℓ d ∧
    (conf d = false ∨ ∃ h' j a size owner label kind purpose, x.Holds d h' j ∧
      x.Created a h'.base size h'.gen owner label kind purpose ∧ OnPages hw h'.base size l)

/-- The observer at level `ℓ` can read the location `l` at event `i`: one of its parties is unconfined, or holds at
    `i` a handle to a cell whose pages contain `l` (a mapping not taken back: a party keeps reading memory it
    was given after another context freed the cell and the address was used again). -/
def Execution.ReadableLocAt (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat)
    (i l : Nat) : Prop :=
  ∃ d, Observer outside clearance ℓ d ∧
    (conf d = false ∨ ∃ h' a size owner label kind purpose, x.Holds d h' i ∧
      x.Created a h'.base size h'.gen owner label kind purpose ∧ OnPages hw h'.base size l)

/-- The cell of the handle `h` has a label above `ℓ`. -/
def Execution.CellAbove (x : Execution) (h : Handle) (ℓ : Nat) : Prop :=
  ∀ lb, x.CellLabel h lb → ¬ Flows lb ℓ

/-- The event has a tick of its own (instruction effect or tick itself); arrivals, crashes, faults, touches,
    transient runs, noise, write-backs and register faults have none and are timed when they happen. -/
def Ev.hasTick : Ev → Bool
  | .tick .. => true
  | .recv .. | .crash | .fault .. | .noise .. | .writeBack .. | .spec .. | .touch .. | .glitch .. => false
  | _ => true

open Classical in
/-- The time of event `i` as an observer sees it: the wall clock `wall` over the timeline up to and
    including the tick of the instruction that produced the event (its effect precedes its tick), since
    every domain may delay every other on shared hardware; for a time-partitioned domain (`isolated`), the
    durations of the ticks up to that tick charged to its domain (`domainAtDet`); tickless events are timed when they happen. -/
noncomputable def Execution.timeAt (x : Execution) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (i : Nat) : Nat :=
  match x.event i with
  | none => 0
  | some e =>
    let m := if e.hasTick then (((List.range x.size).filter fun j => i ≤ j ∧ ((x.event j).bind Ev.tickOf).any fun p => p.1 = e.ctx).head?.map (· + 1)).getD i else i
    if isolated (x.domainAtDet e.ctx i) = false then wall (x.timelineBefore m)
    else (((List.range m).filter fun j => decide (∃ f, x.event j = some f ∧ x.domainAtDet f.ctx j = x.domainAtDet e.ctx i)).map x.durAt).sum

open Classical in
/-- What the observer at level `ℓ` sees of an event, under the declared releases `release`: a write is seen
    where the observer can read its cell or its location then, or its location at a later event before any
    update of that location in between. -/
noncomputable def Execution.obsOf (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (ℓ i : Nat) : Option Ev → Option Obs
  | some (.send c m ch rel _) =>
    if outside c = false ∧ Flows ch ℓ then
      some (.sent c ch m.qid (if rel = true ∧ release c ch = true then 0 else m.payload))
    else none
  | some (.ask c q) => if outside c = false then some (.asked c q) else none
  | some (.access h e _ _) =>
    if outside e.ctx = false ∧ e.kind.writes = true ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        x.ReadableLocAt hw outside conf clearance ℓ i e.loc ∨
        ∃ j, i < j ∧ x.ReadableLocAt hw outside conf clearance ℓ j e.loc ∧ ∀ k, i < k → k < j → ¬ x.Updates k e.loc) then
      some (.wrote e.ctx e.loc e.value)
    else if outside e.ctx = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        x.ReadableLocAt hw outside conf clearance ℓ i e.loc) then
      some (.touched e.ctx e.loc)
    else none
  | some (.alloc c base size gen _ _ _ _ _ _) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ base gen ∨
        ∃ l, base ≤ l ∧ l < base + size ∧ x.ReadableLocAt hw outside conf clearance ℓ i l) then
      some (.created c base size gen)
    else none
  | some (.erase c h) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        ∃ l, x.Covers h l ∧ x.ReadableLocAt hw outside conf clearance ℓ i l) then
      some (.erased c h.base h.gen)
    else none
  | some (.free c h _) =>
    if outside c = false ∧ x.ReadableCell outside conf clearance ℓ h.base h.gen then some (.ended c h.base h.gen)
    else none
  | some (.quarantine c h) =>
    if outside c = false ∧ x.ReadableCell outside conf clearance ℓ h.base h.gen then some (.ended c h.base h.gen)
    else none
  | some (.revoke c h) =>
    if outside c = false ∧ x.ReadableCell outside conf clearance ℓ h.base h.gen then some (.ended c h.base h.gen)
    else none
  | some (.protect c h) =>
    if outside c = false ∧ x.ReadableCell outside conf clearance ℓ h.base h.gen then
      some (.narrowed c h.base h.gen)
    else none
  | some (.wrap c _ dest) =>
    if outside c = false ∧ x.ReadableLoc hw outside conf clearance ℓ dest then some (.wrapped c dest) else none
  | some (.grant c d h _) =>
    if outside c = false ∧ Observer outside clearance ℓ d then some (.gained d h) else none
  | some (.share c d h) =>
    if outside c = false ∧ Observer outside clearance ℓ d then some (.gained d h) else none
  | some (.endCtx c) => if outside c = false then some (.ctxEnded c) else none
  | some (.preempt _ c _) => if outside c = false then some (.ctxEnded c) else none
  | _ => none

open Classical in
/-- What enters the run from the outside at level `ℓ`, for one event. -/
noncomputable def Execution.inputOf (x : Execution) (outside : Ctx → Bool) (ℓ : Nat) : Option Ev → Option Input
  | some (.recv c m) => if Flows m.label ℓ then some (.answer c m.qid m.label m.payload) else none
  | some (.access h e _ _) =>
    if outside e.ctx = true ∧ e.kind.writes = true ∧ ¬ x.CellAbove h ℓ then some (.written e.ctx e.loc e.value)
    else none
  | some .crash => some .crash
  | some (.fault l v) => some (.fault l v)
  | _ => none

open Classical in
/-- What the contexts of the program in domains of level at most `ℓ` see at event `i`: a value they read and
    a clock they read. -/
noncomputable def Execution.viewOf (x : Execution) (outside : Ctx → Bool) (level : Nat → Nat) (ℓ i : Nat) :
    Option Obs :=
  match x.event i with
  | some (.access _ e _ _) =>
    if outside e.ctx = false ∧ e.kind ≠ .write ∧ ∃ d, x.DomainAt e.ctx i d ∧ Flows (level d) ℓ then
      some (.read e.ctx e.loc e.value)
    else none
  | some (.clockRead c v) =>
    if outside c = false ∧ ∃ d, x.DomainAt c i d ∧ Flows (level d) ℓ then some (.clock c v) else none
  | _ => none

/-- The observations at level `ℓ` with their times, in the order of the events. -/
noncomputable def Execution.lowOutputs (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (level : Nat → Nat) (isolated : Nat → Bool) (ℓ : Nat) : List (Obs × Nat) :=
  (List.range x.size).flatMap fun i =>
    ((x.obsOf hw outside conf clearance release ℓ i (x.event i)).toList ++ (x.viewOf outside level ℓ i).toList).map
      fun o => (o, x.timeAt hw.wall isolated i)

/-- The inputs at level `ℓ` with their times, in the order of the events: a matching run must let them
    arrive when they arrived, so it cannot hide a timing leak behind a later input. -/
noncomputable def Execution.lowInputs (x : Execution) (outside : Ctx → Bool) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat) :
    List (Input × Nat) :=
  (List.range x.size).filterMap fun i => (x.inputOf outside ℓ (x.event i)).map fun o => (o, x.timeAt wall isolated i)

/-- Every secret at level `ℓ` is zero: the payload of every answer above `ℓ` and the value of every write of
    an outside party into a cell above `ℓ`. -/
def Execution.SecretsZero (x : Execution) (outside : Ctx → Bool) (ℓ : Nat) : Prop :=
  (∀ i c m, x.event i = some (.recv c m) → ¬ Flows m.label ℓ → m.payload = 0) ∧
  (∀ i h e a d, x.event i = some (.access h e a d) → outside e.ctx = true → e.kind.writes = true →
    x.CellAbove h ℓ → e.value = 0)

/-- The first `j` events of `x`, with its relations restricted to them. -/
def Execution.truncate (x : Execution) (j : Nat) : Execution := { x with size := j }

open Classical in
/-- What a scheduler sees of `x` over `E`: changes of the contexts that can add an event, with the times the
    observer at `ℓ` sees, as `sharedSeen` counts timing-cell changes; stretches with no change are single entries. -/
noncomputable def Execution.enabledChangesB (x : Execution) (E : Execution → Prop) (outside : Ctx → Bool) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (level : Nat → Nat) (ℓ : Nat) : List ((Ctx → Prop) × Nat) :=
  changesB ((List.range (x.size + 1)).map fun j => ((fun c => outside c = false ∧ EnabledB E (x.truncate j) c), x.obsTime wall isolated level ℓ j))

/-- The set `E` is noninterferent at `ℓ`: every execution is matched by a secret-free one with the same
    timed inputs, outside touches of shared timing cells, transient starts, timed observations, shared
    cells and enabled-context changes (`enabledChangesB`), with no event-count condition; and every
    extension of either is matched by an extension of the other likewise, in both directions. -/
def NoninterferentAt (E : Execution → Prop) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (level : Nat → Nat) (isolated shared : Nat → Bool)
    (wall : List (Ctx × Nat) → Nat) (ℓ : Nat) : Prop :=
  ∀ x, E x → ∃ x', E x' ∧ x'.SecretsZero outside ℓ ∧ x'.lowInputs outside wall isolated ℓ = x.lowInputs outside wall isolated ℓ ∧ x'.noiseList = x.noiseList ∧
    x'.lowOutputs hw outside conf clearance release level isolated ℓ = x.lowOutputs hw outside conf clearance release level isolated ℓ ∧
    x'.sharedSeen shared wall = x.sharedSeen shared wall ∧ x'.enabledChangesB E outside wall isolated level ℓ = x.enabledChangesB E outside wall isolated level ℓ ∧
    (∀ z, E z → x.Extends z → ∃ z', E z' ∧ x'.Extends z' ∧ z'.lowInputs outside wall isolated ℓ = z.lowInputs outside wall isolated ℓ ∧ z'.noiseList = z.noiseList ∧
      z'.lowOutputs hw outside conf clearance release level isolated ℓ = z.lowOutputs hw outside conf clearance release level isolated ℓ ∧
      z'.sharedSeen shared wall = z.sharedSeen shared wall ∧ z'.enabledChangesB E outside wall isolated level ℓ = z.enabledChangesB E outside wall isolated level ℓ) ∧
    (∀ z', E z' → x'.Extends z' → ∃ z, E z ∧ x.Extends z ∧ z'.lowInputs outside wall isolated ℓ = z.lowInputs outside wall isolated ℓ ∧ z'.noiseList = z.noiseList ∧
      z'.lowOutputs hw outside conf clearance release level isolated ℓ = z.lowOutputs hw outside conf clearance release level isolated ℓ ∧
      z'.sharedSeen shared wall = z.sharedSeen shared wall ∧ z'.enabledChangesB E outside wall isolated level ℓ = z.enabledChangesB E outside wall isolated level ℓ)

/-- Releases are declared: every send marked as a release goes on a channel on which its context may release. -/
def Execution.ReleasesDeclared (x : Execution) (release : Ctx → Nat → Bool) : Prop :=
  ∀ i c m ch a, x.event i = some (.send c m ch true a) → release c ch = true

end Gabbro.Core.Axiomatic
