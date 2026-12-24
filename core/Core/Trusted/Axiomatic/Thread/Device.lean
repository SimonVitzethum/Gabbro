module
public import Core.Trusted.Axiomatic.Thread.Registers
/- A run of machine B and what it says of devices: the queue of device writes that wait to become visible, and the order
   through device memory. -/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref
/-- A finite run: `event i` for `i < size`, `po` program order, and `handoff i j` for a lock hand-over, a grant
    to its receiver's next act, an event to a later crash or a crash to a later event, or a free to a reusing
    allocation. A mark and a requirement are ordered by no hand-over: the program must synchronise them,
    as in A. `domain0 c` is `c`'s start domain; `durRegion` is the declared durable region, whose cell
    keeps its contents when it is created (`KeepsAt`). -/
structure Execution where
  size : Nat
  event : Nat → Option Ev
  po : Nat → Nat → Prop
  handoff : Nat → Nat → Prop
  domain0 : Ctx → Nat
  durRegion : Option (Nat × Nat) := none
  /-- The start image: durable contents `img0` (read inside `durRegion` by `seedVal`) and start timing state
      `ua0` (the `uarchAt` fold seed); both zero at the canonical start. -/
  img0 : Nat → Nat := fun _ => 0
  ua0 : Nat → Nat := fun _ => 0
  /-- What the environment decided at an event without the event showing it, where it is recorded. -/
  free : Nat → Option Free := fun _ => none
/-- The word `l` at the start of `x`: `x.img0 l` inside the durable region, zero outside it. -/
def Execution.seedVal (x : Execution) (l : Nat) : Nat :=
  match x.durRegion with
  | some (b, n) => if b ≤ l ∧ l < b + n then x.img0 l else 0
  | none => 0
/-- One step of the identical-entry queue simulation for the entry `(h, e)` posted at `w` at
    `l`: identical postings enter (the one at `w` marked live), a landed drain naming `(h, e)`
    removes the oldest identical entry present, a coalescing drain, crash or reset empties. -/
def identStep (event : Nat → Option Ev) (l : Nat) (h : Handle) (e : Event) (w : Nat)
    (state : Nat × Bool) (k : Nat) : Nat × Bool :=
  match event k with
  | some (.devWrite h' e') =>
      if decide (h' = h) && e'.same e then
        (state.1 + (if k < w then 1 else 0), state.2 || decide (k = w))
      else state
  | some (.drainDevTo h' e' _) =>
      if decide (h' = h) && e'.same e then
        (if 0 < state.1 then (state.1 - 1, state.2) else (0, false))
      else state
  | some (.drainDev l') => if l' = l then (0, false) else state
  | some .crash => (0, false)
  | some (.resetDev _) => (0, false)
  | _ => state
/-- The identical-entry queue state for `(h, e)` at `w` after the events below `u`. -/
def identState (event : Nat → Option Ev) (l : Nat) (h : Handle) (e : Event) (w u : Nat) : Nat × Bool :=
  (List.range u).foldl (identStep event l h e w) (0, false)
/-- Whether the posting of `(h, e)` at `w` is still queued after the events below `u`. -/
def identAlive (event : Nat → Option Ev) (l : Nat) (h : Handle) (e : Event) (w u : Nat) : Bool :=
  (identState event l h e w u).2
/-- The device write `e` through `h` at `w` is the newest unconsumed device write at `l` before `u`: writes `l`, no
    later writing device write at `l` still pending at `u` intervenes (a later one already consumed by a drain of `l`, a
    landed drain naming it, a crash or a reset does not block it), and no coalescing drain of `l`, no landed drain
    naming it, crash or reset between `w` and `u` consumed it. -/
def newestDevWriteAt (event : Nat → Option Ev) (l w u : Nat) (h : Handle) (e : Event) : Prop :=
  event w = some (.devWrite h e) ∧ e.kind.writes = true ∧ e.loc = l ∧ w < u ∧
  (∀ w' h' e', w < w' → w' < u → event w' = some (.devWrite h' e') →
    e'.kind.writes = true → e'.loc ≠ l ∨
      ∃ k, w' < k ∧ k < u ∧ (event k = some (.drainDev l) ∨ event k = some .crash ∨
        (∃ d, event k = some (.resetDev d)) ∨
        (∃ v, event k = some (.drainDevTo h' e' v) ∧
          identAlive event l h' e' w' (k + 1) = false))) ∧
  (∀ k, w < k → k < u → event k ≠ some (.drainDev l)) ∧
  (∀ k, w < k → k < u → event k ≠ some .crash) ∧
  (∀ k, w < k → k < u → ∀ d, event k ≠ some (.resetDev d)) ∧
  identAlive event l h e w u = true
/-- The device write `e` through `h` at `w` is pending at `u`: it writes `l`, no coalescing
    drain, crash or reset emptied the queue since, and fewer landed drains naming `(h, e)` stand
    than this posting's rank — a `drainDevTo` removes only the oldest identical entry. -/
def pendingDevWriteAt (event : Nat → Option Ev) (l w u : Nat) (h : Handle) (e : Event) : Prop :=
  event w = some (.devWrite h e) ∧ e.kind.writes = true ∧ e.loc = l ∧ w < u ∧
  (∀ k, w < k → k < u → event k ≠ some (.drainDev l) ∧ event k ≠ some .crash ∧
    (∀ d, event k ≠ some (.resetDev d))) ∧
  identAlive event l h e w u = true
/-- The handle `h` names a cell created as device memory before event `i`. -/
def DeviceAt (event : Nat → Option Ev) (i : Nat) (h : Handle) : Prop :=
  ∃ a c size owner label purpose d ly shp, a < i ∧ (
    event a = some (.alloc c h.base size h.gen owner label .device purpose d ly shp) ∨
    ∃ content, event a = some (.allocFresh c h.base size h.gen owner label .device purpose d ly shp content))
/-- The word `l` lies in device memory created before event `i`: without row 56 it changes at any time (`undWrite`). -/
def DeviceWord (event : Nat → Option Ev) (i l : Nat) : Prop :=
  ∃ a c b size g owner label purpose d ly shp, a < i ∧ b ≤ l ∧ l < b + size ∧ (
    event a = some (.alloc c b size g owner label .device purpose d ly shp) ∨
    ∃ content, event a = some (.allocFresh c b size g owner label .device purpose d ly shp content))
/-- What a declared device reads or writes with a device fence is device memory, so that the program never reaches a
    register as normal memory and takes its order; and what a context of the program, neither a device nor an outside
    party, reads and writes in one access is none: no vendor says what this does to a register in general. -/
def RegistersKept (x : Execution) (device outside : Ctx → Bool) : Prop :=
  ∀ i h e a d, x.event i = some (.access h e a d) →
    (device e.ctx = true → e.order = .beforeDevice ∨ e.order = .afterDevice → DeviceAt x.event i h) ∧
    (device e.ctx = false → outside e.ctx = false → e.kind = .rmw ∨ e.exch.isSome = true → ¬ DeviceAt x.event i h)
/-- Event `i` puts all its context did before it ahead of the device access `e` at `w`: `i` is that access and carries
    the order `beforeDevice`, or a fence of this order before it in program order. -/
def Execution.Ahead (x : Execution) (i w : Nat) (e : Event) : Prop :=
  (i = w ∧ e.order = .beforeDevice) ∨ (x.po i w ∧ x.event i = some (.fence e.ctx .beforeDevice))
/-- Event `j` holds all its context does after it back behind the device access `e` at `r`, as `Ahead` with the order
    `afterDevice`. -/
def Execution.Behind (x : Execution) (r j : Nat) (e : Event) : Prop :=
  (j = r ∧ e.order = .afterDevice) ∨ (x.po r j ∧ x.event j = some (.fence e.ctx .afterDevice))
/-- The only order device memory gives: a read `r` takes a word from the write `w` to a device, `i` stands ahead of the
    write and `j` behind the read. Accesses of a device without the two fences order nothing, those of one context among
    themselves included, so a write that may merge or wait (write combining) is covered. -/
def Execution.ThroughDevice (x : Execution) (i j : Nat) : Prop :=
  ∃ w r h1 e1 a1 d1 h2 e2 a2 d2, x.event w = some (.access h1 e1 a1 d1) ∧ x.event r = some (.access h2 e2 a2 d2) ∧
    e1.kind.writes = true ∧ e2.rf = some w ∧ e1.loc = e2.loc ∧ e1.part = e2.part ∧ w < r ∧ DeviceAt x.event w h1 ∧
    x.Ahead i w e1 ∧ x.Behind r j e2
end Gabbro.Core.Axiomatic
