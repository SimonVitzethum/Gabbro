module
public import Core.Trusted.Axiomatic.Thread.Registers
/- A run of machine B: a finite set of events (indices below `size`) with the relations the axioms read. Program order
orders the events of one context.
   Synchronisation is derived from the events: a release write read by an acquire read, a lock hand-over, spawn and
   join, and a question followed by its answer.
   Happens-before is the transitive closure of program order and synchronisation. -/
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
/-- Synchronises-with, as A's `stepSync` with B differences: releasing-write→acquiring-read same word without A's
    blocker/non-write condition (B currency is `ReadsFromReal` + coherence); `handoff`; spawn before every later
    non-hardware event of the new context; end→join; context events→forced exit→join; outside
    access/device-write/grant/share→revoke same handle (base+gen, no crash between; row-21 limits as in A); queued
    write→completing drain. No start separation here or in happens-before (both cross crashes along handoff edges).
    One-start guarantees name their crash condition (`LiveAt`, `HoldsLock`, `DomainAt`, legs' index conditions). -/
def Sw (x : Execution) (i j : Nat) : Prop :=
  (∃ h1 e1 a1 d1 h2 e2 a2 d2, x.event i = some (.access h1 e1 a1 d1) ∧ x.event j = some (.access h2 e2 a2 d2) ∧
      e1.kind.writes = true ∧ e1.order.releases = true ∧ e2.order.acquires = true ∧ e2.rf = some i ∧ e1.loc = e2.loc ∧
      i < j) ∨
  x.handoff i j ∨
  (∃ c c' d e, i < j ∧ x.event i = some (.spawn c c' d) ∧ x.event j = some e ∧ e.ctx = c' ∧ e.ofHw = false) ∨
  (∃ c c' shp, x.event i = some (.endCtx c' shp) ∧ x.event j = some (.join c c') ∧ i < j) ∨
  (i < j ∧ ((∃ c c' hs e shp, x.event j = some (.preempt c c' hs shp) ∧ x.event i = some e ∧
      ((e.ctx = c' ∧ e.ofHw = false) ∨ (∃ c₁ h a shp, e = .grant c₁ c' h a shp) ∨ ∃ c₁ h shp, e = .share c₁ c' h shp)) ∨
    (∃ c c' hs c'' shp, x.event i = some (.preempt c c' hs shp) ∧ x.event j = some (.join c'' c'))) ∨
  (∃ h e a d c h2 shp, x.event i = some (.access h e a d) ∧ x.event j = some (.revoke c h2 shp) ∧
      h.base = h2.base ∧ h.gen = h2.gen ∧ i < j ∧
      (∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧ e.ctx ≠ 0 ∧
      ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ e.ctx d)) ∨
  (∃ h e c h2 shp, x.event i = some (.devWrite h e) ∧ x.event j = some (.revoke c h2 shp) ∧
      h.base = h2.base ∧ h.gen = h2.gen ∧ i < j ∧
      (∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧ e.ctx ≠ 0 ∧
      ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ e.ctx d)) ∨
  (∃ h c dd a shp c' h2 shp₂, x.event i = some (.grant c dd h a shp) ∧ x.event j = some (.revoke c' h2 shp₂) ∧
      h.base = h2.base ∧ h.gen = h2.gen ∧ i < j ∧
      (∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧ c ≠ 0 ∧
      ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ c d)) ∨
  (∃ h c dd shp c' h2 shp₂, x.event i = some (.share c dd h shp) ∧ x.event j = some (.revoke c' h2 shp₂) ∧
      h.base = h2.base ∧ h.gen = h2.gen ∧ i < j ∧
      (∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧ c ≠ 0 ∧
      ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ c d)) ∨
  (∃ h e l, newestDevWriteAt x.event l i j h e ∧ x.event j = some (.drainDev l)) ∨
  (∃ h e v, x.event i = some (.devWrite h e) ∧ x.event j = some (.drainDevTo h e v) ∧
    pendingDevWriteAt x.event e.loc i j h e) ∨
  (∃ c c' hs h shp shp₂, x.event i = some (.preempt (busSide c) c hs shp) ∧ x.event j = some (.revoke c' h shp₂) ∧
    i < j ∧ ∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm))
/-- Before event `j` of the same start the device `c` was compromised, as A's `TakenOver`. -/
def Execution.TakenOver (x : Execution) (c j : Nat) : Prop :=
  ∃ k hs shp, k < j ∧ x.event k = some (.preempt (busSide c) c hs shp) ∧
    ∀ m, k < m → m < j → x.event m ≠ some .crash ∧ x.event m ≠ some .crashWarm
/-- Happens-before: the transitive closure of program order and synchronises-with. -/
inductive Hb (x : Execution) : Nat → Nat → Prop where
  | po {i j : Nat} : x.po i j → Hb x i j
  | sw {i j : Nat} : Sw x i j → Hb x i j
  | trans {i j k : Nat} : Hb x i j → Hb x j k → Hb x i k
/-- The run is well formed: events exist exactly below `size`; program order is a strict total order on each context's
    events, relating only one context's events and no index beyond them; a hand-over goes from lock release→acquire,
    question→answer, grant/share→receiver event, any event→crash, crash→any event, free→ later allocation, or
    lock wait→lock wait; every event happens-before every later crash and every crash happens-before every later event,
    so a crash separates what `LiveAt`/`Holds`/`CrashBetween` read from happens-before alone; indices follow it. -/
structure Execution.WellFormed (x : Execution) : Prop where
  domain : ∀ i, (x.event i).isSome = true ↔ i < x.size
  poSameCtx : ∀ i j e1 e2, x.po i j → x.event i = some e1 → x.event j = some e2 → e1.ctx = e2.ctx
  poIrrefl : ∀ i, ¬ x.po i i
  poTrans : ∀ i j k, x.po i j → x.po j k → x.po i k
  poTotal : ∀ i j e1 e2, i ≠ j → x.event i = some e1 → x.event j = some e2 → e1.ctx = e2.ctx →
    e1.ofHw = false → e2.ofHw = false → x.po i j ∨ x.po j i
  poProgram : ∀ i j e1 e2, x.po i j → x.event i = some e1 → x.event j = some e2 → e1.ofHw = false ∧ e2.ofHw = false
  handoffShape : ∀ i j, x.handoff i j →
    (∃ c c' l rank, x.event i = some (.lockRelease c l) ∧ x.event j = some (.lockAcquire c' l rank)) ∨
    (∃ c d h a shp e, x.event i = some (.grant c d h a shp) ∧ x.event j = some e ∧ e.ctx = d ∧ e.ofHw = false) ∨
    ((∃ e, x.event i = some e) ∧ (x.event j = some .crash ∨ x.event j = some .crashWarm)) ∨
    (∃ c d h shp e, x.event i = some (.share c d h shp) ∧ x.event j = some e ∧ e.ctx = d ∧ e.ofHw = false) ∨
    ((∃ c h d shp, x.event i = some (.free c h d shp)) ∧
      ∃ c b s g o l k p d ly shp, x.event j = some (.alloc c b s g o l k p d ly shp) ∨
        ∃ c b s g o l k p d ly shp content, x.event j = some (.allocFresh c b s g o l k p d ly shp content))
      ∨
    (∃ c q m, x.event i = some (.ask c q) ∧ x.event j = some (.recv c m) ∧ m.qid = q) ∨
    ((x.event i = some .crash ∨ x.event i = some .crashWarm) ∧ ∃ e, x.event j = some e) ∨
    (∃ c c' l, x.event i = some (.lockWait c l) ∧ x.event j = some (.lockWait c' l))
  crashIn : ∀ k i, (x.event k = some .crash ∨ x.event k = some .crashWarm) → i < k → Hb x i k
  crashOut : ∀ k j, (x.event k = some .crash ∨ x.event k = some .crashWarm) →
    (∃ e, x.event j = some e) → k < j → Hb x k j
  hbForward : ∀ i j, Hb x i j → i < j
  poIn : ∀ i j, x.po i j → i < x.size ∧ j < x.size
/-- The cell `(base, gen)` was created by event `a` with the given extent, owner, label, kind, purpose. -/
def Execution.Created (x : Execution) (a base size gen owner label : Nat) (kind : CellKind) (purpose : Nat) : Prop :=
  (∃ c dur ly shp, x.event a = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
  (∃ c dur ly shp content, x.event a = some (.allocFresh c base size gen owner label kind purpose dur ly shp content))
/-- A revoke before `f` ended the cell `(base, gen)`: a free of it at `f` ends nothing, it gives the memory back. -/
def Execution.RevokedBefore (x : Execution) (base gen f : Nat) : Prop :=
  ∃ r c h shp, r < f ∧ x.event r = some (.revoke c h shp) ∧ h.base = base ∧ h.gen = gen
/-- Event `f` ends the life of the cell `(base, gen)`: a free, a quarantine or a revoke, which quarantines the cell of
the revoked handle. -/
def Execution.Ends (x : Execution) (f base gen : Nat) : Prop :=
  (∃ c h d shp, x.event f = some (.free c h d shp) ∧ h.base = base ∧ h.gen = gen ∧ ¬ x.RevokedBefore base gen f) ∨
  (∃ c h shp, x.event f = some (.quarantine c h shp) ∧ h.base = base ∧ h.gen = gen) ∨
  (∃ c h shp, x.event f = some (.revoke c h shp) ∧ h.base = base ∧ h.gen = gen)
/-- Some event before `i` ends the life of the cell `(base, gen)`: the cell is ended there, by a revoke, a free or a
quarantine, as A's three ending steps each leave a stale device-translation entry for every holder. -/
def Execution.EndedBefore (x : Execution) (base gen i : Nat) : Prop :=
  ∃ r, r < i ∧ x.Ends r base gen
/-- Context `c` itself loses the handle `h` at `l` by granting a handle of its cell away, ending, or
taking another domain: its cached translation stays in its device cache until a flush, as in A. -/
def Execution.LosesSelf (x : Execution) (c : Ctx) (h : Handle) (l : Nat) : Prop :=
  (∃ d a shp h', x.event l = some (.grant c d h' a shp) ∧ h'.base = h.base ∧ h'.gen = h.gen) ∨
  (∃ shp, x.event l = some (.endCtx c shp)) ∨
  (∃ d shp, x.event l = some (.switchDomain c d shp))
/-- Event `i` writes the location `l`. A drain writes `l` only through the newest queued device write at `l` before it
    that no earlier drain of `l` and no crash has consumed or forgotten (as A's queue: a drain takes the newest pending
    write at its word, drops every pending write there, and a crash empties the queue), or through the one pending
    device write a `drainDevTo` names, an undeclared write writes `l` with its value (as A's `undWrite` writes word and
    durable), the same lastness `UpdateValue` gives the drained value. -/
def Execution.WritesAt (x : Execution) (i l : Nat) : Prop :=
  (∃ h e a d, x.event i = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = l) ∨
  (∃ l' w h e, x.event i = some (.drainDev l') ∧ l' = l ∧ newestDevWriteAt x.event l w i h e) ∨
  (∃ h e v w, x.event i = some (.drainDevTo h e v) ∧ e.loc = l ∧
    pendingDevWriteAt x.event e.loc w i h e) ∨
  (∃ l' v, x.event i = some (.undWrite l' v) ∧ l' = l)
/-- A crash lies between the events `a` and `b`. -/
def Execution.CrashBetween (x : Execution) (a b : Nat) : Prop :=
  ∃ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ Hb x a k ∧ Hb x k b
/-- The cell `(base, gen)` is in use at event `i`: it was created before `i` in happens-before, no crash lies between (a
crash ends every cell, as in A), and every event that ends its life is `i` itself or comes after `i`. -/
def Execution.LiveAt (x : Execution) (i base gen : Nat) : Prop :=
  ∃ a size owner label kind purpose, x.Created a base size gen owner label kind purpose ∧ Hb x a i ∧
    ¬ x.CrashBetween a i ∧ ∀ f, x.Ends f base gen → f = i ∨ Hb x i f
/-- One event's effect on the recorded cells, as A records it in its cell table. -/
def Execution.cellsStep (e : Option Ev) (cells : Nat → Option (Nat × Nat × CellState)) (b : Nat) :
    Option (Nat × Nat × CellState) :=
  match e with
  | some (.alloc _ base size gen _ _ _ _ _ _ _) =>
      if b = base then some (size, gen, CellState.live) else cells b
  | some (.allocFresh _ base size gen _ _ _ _ _ _ _ _) =>
      if b = base then some (size, gen, CellState.live) else cells b
  | some (.free _ h _ _) =>
      if b = h.base then (cells b).map fun c => (c.1, c.2.1, CellState.freed) else cells b
  | some (.quarantine _ h shp) =>
      if b = h.base then (cells b).map fun c => (c.1, c.2.1, CellState.quarantined) else cells b
  | some (.revoke _ h shp) =>
      if b = h.base then (cells b).map fun c => (c.1, c.2.1, CellState.quarantined) else cells b
  | some .crash => (cells b).map fun c => (c.1, c.2.1, CellState.freed)
  | some .crashWarm => (cells b).map fun c => (c.1, c.2.1, CellState.freed)
  | _ => cells b
/-- The cells an execution has recorded before event `i`, folded over its events in index order as A records them: an
allocation records its cell live, a free frees
    the cell at its base, a quarantine or revoke quarantines it, a crash frees every cell. -/
def Execution.cellsAt (x : Execution) : Nat → Nat → Option (Nat × Nat × CellState)
  | 0 => fun _ => none
  | i + 1 => fun b => Execution.cellsStep (x.event i) (x.cellsAt i) b
/-- The label of the youngest creation at `base` before index `n` (zero when there is none): the label the
    cell recorded at `base` was created with. -/
def Execution.youngestAllocLabel (x : Execution) (base : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => match x.event n with
      | some (.alloc _ b _ _ _ label _ _ _ _ _) =>
          if b = base then label else x.youngestAllocLabel base n
      | some (.allocFresh _ b _ _ _ label _ _ _ _ _ _) =>
          if b = base then label else x.youngestAllocLabel base n
      | _ => x.youngestAllocLabel base n
/-- The label of the cell of handle `h` before index `n`, as A's `cellLabel` reads it: the label of its creation while
    the recorded cell at its base has its generation and is not freed, and the top label (`1 <<< 64`) otherwise. -/
def Execution.createdLabelAt (x : Execution) (h : Handle) (n : Nat) : Nat :=
  match x.cellsAt n h.base with
  | some (_, g, st) => if g = h.gen ∧ st ≠ .freed then x.youngestAllocLabel h.base n else 1 <<< 64
  | none => 1 <<< 64
/-- The label of the memory shape before event `i`: the union of the `shape` fields of the allocation, free,
    grant, share, quarantine, revoke, preempt, end and domain-change events with index below `i` (an outside
    party's allocation contributes the label of its cell, which is its clearance, as on A; hardware contributes
    0). Whether a further allocation fits and which handle a `pick` sees depends on the memory shape, so an
    allocation's status register and a picked handle carry this label. -/
def Execution.shapeAt (x : Execution) : Nat → Nat
  | 0 => 0
  | i + 1 => match x.event i with
      | some (.alloc _ _ _ _ _ _ _ _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.allocFresh _ _ _ _ _ _ _ _ _ _ sh _) => joinLabel (x.shapeAt i) sh
      | some (.free _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.grant _ _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.share _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.quarantine _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.revoke _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.protect _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.endCtx _ sh) => joinLabel (x.shapeAt i) sh
      | some (.switchDomain _ _ sh) => joinLabel (x.shapeAt i) sh
      | some (.preempt _ _ _ sh) => joinLabel (x.shapeAt i) sh
      | _ => x.shapeAt i
/-- The handle `h` is lost by the context `c` at event `l`: it is granted away, ended, revoked, protected, the context
ends or is forced out, or the machine crashes (a crash loses every handle, as in A). -/
def Execution.Loses (x : Execution) (c : Ctx) (h : Handle) (l : Nat) : Prop :=
  (∃ d a shp, x.event l = some (.grant c d h a shp)) ∨
  (∃ d shp, x.event l = some (.free c h d shp)) ∨
  (∃ shp, x.event l = some (.quarantine c h shp)) ∨
  (∃ shp, x.event l = some (.revoke c h shp)) ∨
  (∃ h0 shp, x.event l = some (.protect c h0 shp) ∧ h0.base = h.base ∧ h0.gen = h.gen) ∨
  (∃ shp, x.event l = some (.endCtx c shp)) ∨
  x.event l = some .crash ∨ x.event l = some .crashWarm ∨
  x.event l = some (.resetDev c) ∨
  (∃ c₀ hs shp, x.event l = some (.preempt c₀ c hs shp)) ∨
  ∃ d shp, x.event l = some (.switchDomain c d shp)
/-- Event `s` gives the context `c` the handle `h`: the creation of the cell (a writable handle, as A gives it), a grant
or a share to `c`, a protect of a handle `c` held, or a forced exit by `c` of another context that held it. -/
def Execution.Gives (x : Execution) (c : Ctx) (h : Handle) (s : Nat) : Prop :=
  (∃ size owner label kind purpose dur ly shp,
    x.event s = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp)
    ∧
      h.write = true) ∨
  (∃ size owner label kind purpose dur ly shp content,
    x.event s = some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)
    ∧
      h.write = true) ∨
  (∃ d a shp, x.event s = some (.grant d c h a shp)) ∨ (∃ d shp, x.event s = some (.share d c h shp)) ∨
  (∃ h0 shp, x.event s = some (.protect c h0 shp) ∧ h0.base = h.base ∧ h0.gen = h.gen ∧ h.write = false) ∨
  (∃ c' hs shp, x.event s = some (.preempt c c' hs shp) ∧ c' ≠ c ∧ h ∈ hs)
/-- The context `c` holds the handle `h` at event `i`: some earlier event gave it, and no event between took it away. -/
def Execution.Holds (x : Execution) (c : Ctx) (h : Handle) (i : Nat) : Prop :=
  ∃ s, Hb x s i ∧ x.Gives c h s ∧ ∀ l, Hb x s l → Hb x l i → ¬ x.Loses c h l
/-- Context `c` may still access through a stale translation of the handle `h`'s cell at event `i`: an ending event
`r` of that cell or `c`'s own loss of `h` (`LosesSelf`) lies before `i`, with no flush by `c` of that cell and no crash
between (a crash clears the translation caches, as in A, and a flush of `c` forgets only `c`'s entries). With row 21
the translation is flushed at a revocation of the cell and at `c`'s own loss, so `r` ends the cell without a
revocation of it before `i`, and `c` still holds a handle of the cell at `i`. -/
def Execution.StaleBefore (x : Execution) (hw : Hw) (c : Ctx) (h : Handle) (i : Nat) : Prop :=
  ∃ r, r < i ∧ (x.Ends r h.base h.gen ∨ x.LosesSelf c h r) ∧
    (∀ f, r < f → f < i → x.event f ≠ some (.flushDev c h.base h.gen)) ∧
    (∀ k, r < k → k < i → x.event k ≠ some .crash) ∧
    (hw.iommuFlushOnRevoke = false ∨ (x.Ends r h.base h.gen ∧
      (∀ q c' h' shp, q < i → x.event q = some (.revoke c' h' shp) → ¬(h'.base = h.base ∧ h'.gen = h.gen)) ∧
      ∃ h', h'.base = h.base ∧ h'.gen = h.gen ∧ x.Holds c h' i))
/-- Context `c` starts in domain `d` as seen at event `i`: the last spawn of `c` before `i` in happens-before names `d`,
or there is none and `d` is its starting domain. Happens-before crosses crashes, so a spawn before a crash still names
the starting domain after it, as A's `startDom` does; the guarantees that need a spawn of the current start (such as
`ExecutionOf`'s) carry their own `CrashBetween` condition, and on executions whose switches are declared every spawn
names the starting domain, so the two readings coincide there. -/
def Execution.StartDomainAt (x : Execution) (c : Ctx) (i d : Nat) : Prop :=
  (∃ s c0, x.event s = some (.spawn c0 c d) ∧ Hb x s i ∧
      ∀ t c1 d', x.event t = some (.spawn c1 c d') → Hb x s t → ¬ Hb x t i) ∨
  ((∀ s c0 d', x.event s = some (.spawn c0 c d') → ¬ Hb x s i) ∧ x.domain0 c = d)
/-- The domain of context `c` at event `i` is `d`: the last domain switch of `c` before `i` in program order since the
last crash names `d`, or there is none and `c`
    started in `d` (a crash puts every context back into the domain it started in). -/
def Execution.DomainAt (x : Execution) (c : Ctx) (i d : Nat) : Prop :=
  (∃ s shp, x.po s i ∧ x.event s = some (.switchDomain c d shp) ∧ ¬ x.CrashBetween s i ∧
      ∀ t d' shp, x.po s t → x.po t i → x.event t ≠ some (.switchDomain c d' shp)) ∨
  ((∀ s d' shp, x.po s i → x.event s = some (.switchDomain c d' shp) → x.CrashBetween s i) ∧ x.StartDomainAt c i d)
open Classical in
/-- A fixed domain of context `c` at event `i`: the domain of the last switch of `c` in program order before `i` since
the last crash, else of the last spawn of `c` before `i` in happens-before (by index, which is then happens-before
maximal; a spawn before a crash is read across it, as A's `startDom` is, and on executions whose switches are declared
it names the starting domain), else the starting domain. Where `DomainAt` admits several domains (incomparable spawns),
this picks the index-last one: a candidate observer time, never an intersection. -/
noncomputable def Execution.domainAtDet (x : Execution) (c : Ctx) (i : Nat) : Nat :=
  let sws := (List.range i).filterMap fun s => match x.event s with
    | some (.switchDomain c' d shp) =>
        if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
    | _ => none
  match sws.getLast? with
  | some (_, d) => d
  | none =>
    let sps := (List.range i).filterMap fun s => match x.event s with
      | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
      | _ => none
    match sps.getLast? with
    | some (_, d) => d
    | none => x.domain0 c
/-- The index fold behind `domainAtIdx`: from the starting pair, the events below `n` in index order —
    a switch of `c` sets its current domain, a spawn of `c` sets both, a crash or warm restart restores
    the starting domain — exactly A's `dom`/`startDom` evolution read off the event list. -/
def Execution.domIdxFrom (x : Execution) (c : Ctx) (start : Nat) : Nat → Nat × Nat
  | 0 => (start, start)
  | n + 1 =>
    match x.event n with
    | some (.switchDomain c' d _) =>
        if c' == c then (d, (x.domIdxFrom c start n).2) else x.domIdxFrom c start n
    | some (.spawn _ c' d) => if c' == c then (d, d) else x.domIdxFrom c start n
    | some .crash => ((x.domIdxFrom c start n).2, (x.domIdxFrom c start n).2)
    | some .crashWarm => ((x.domIdxFrom c start n).2, (x.domIdxFrom c start n).2)
    | _ => x.domIdxFrom c start n
/-- The current domain of context `c` just before event `i`, by index: the domain its last switch before `i` named (a
    crash or warm restart restoring the starting domain, a spawn naming a new one), else its starting domain. Index
    order, as A's `dom` at that point — the domain a grant to `c` at `i` is judged by, though `i` is another context's
    event (where `DomainAt`/`domainAtDet`, which read program order into `i`, do not apply). -/
def Execution.domainAtIdx (x : Execution) (c : Ctx) (i : Nat) : Nat :=
  (x.domIdxFrom c (x.domain0 c) i).1
/-- The cell of the handle `h` covers the word `l`. -/
def Execution.Covers (x : Execution) (h : Handle) (l : Nat) : Prop :=
  ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
    h.base ≤ l ∧ l < h.base + size
/-- The allocation `u` creates the durable cell and keeps the contents it finds, as in A (`State.keeps`): it creates the
    declared durable region, and the last cell created at its base before it (by index), if there is one, has the same
    owner, the same kind and a label that flows into its label. -/
def Execution.KeepsAt (x : Execution) (u : Nat) : Prop :=
  ∃ c b n gen owner label kind purpose d ly shp, x.durRegion = some (b, n) ∧
    (x.event u = some (.alloc c b n gen owner label kind purpose d ly shp) ∨
      ∃ content, x.event u = some (.allocFresh c b n gen owner label kind purpose d ly shp content)) ∧
    ∀ a c' s' g' o' l' k' p' d' y' q', a < u →
      (x.event a = some (.alloc c' b s' g' o' l' k' p' d' y' q') ∨
        ∃ content, x.event a = some (.allocFresh c' b s' g' o' l' k' p' d' y' q' content)) →
      (∀ a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'', a < a' → a' < u →
        x.event a' ≠ some (.alloc c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'') ∧
        ∀ content, x.event a' ≠ some (.allocFresh c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'' content)) →
      Flows l' label ∧ o' = owner ∧ k' = kind
/-- Event `u` sets the word `l` to zero, in memory and in its durable contents: an allocation of a cell that covers `l`
and does not keep its contents, or an erasure of one. -/
def Execution.Zeroes (x : Execution) (u l : Nat) : Prop :=
  (∃ c base size gen owner label kind purpose d ly shp,
      x.event u = some (.alloc c base size gen owner label kind purpose d ly shp) ∧ base ≤ l ∧ l < base + size ∧
        ¬ x.KeepsAt u) ∨
  (∃ c h, x.event u = some (.erase c h) ∧ x.Covers h l)
/-- Event `u` creates a cell covering `l` without zeroing it (row 31 absent): the word takes the
    event's free contents, in memory and durable contents. -/
def Execution.FreshAt (x : Execution) (u l : Nat) : Prop :=
  ∃ c base size gen owner label kind purpose d ly shp content,
    x.event u = some (.allocFresh c base size gen owner label kind purpose d ly shp content) ∧
    base ≤ l ∧ l < base + size ∧ ¬ x.KeepsAt u
/-- Event `u` is a partial reset (row 30 absent) zeroing a device-created cell's word `l`, in memory
    and durable contents. -/
def Execution.ResetsAt (x : Execution) (u l : Nat) : Prop :=
  ∃ d a c base size gen owner label kind purpose,
    x.event u = some (.resetDev d) ∧ c = d ∧ base ≤ l ∧ l < base + size ∧
    ((∃ dur ly shp, x.event a = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
     (∃ dur ly shp content,
       x.event a = some (.allocFresh c base size gen owner label kind purpose dur ly shp content))) ∧
    a < u ∧
    ∀ a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'', a < a' → a' < u →
      x.event a' ≠ some (.alloc c'' base s'' g'' o'' l'' k'' p'' d'' y'' q'') ∧
      ∀ content, x.event a' ≠ some (.allocFresh c'' base s'' g'' o'' l'' k'' p'' d'' y'' q'' content)
/-- Event `u` is a fault that sets the word `l` to `v`, in memory and in its durable contents. -/
def Execution.Faults (x : Execution) (u l v : Nat) : Prop := x.event u = some (.fault l v)
/-- Event `u` updates the word `l`: a write, a zeroing, a fresh (unzeroed) creation, a partial reset
    zeroing it or a fault. -/
def Execution.Updates (x : Execution) (u l : Nat) : Prop :=
  x.WritesAt u l ∨ x.Zeroes u l ∨ x.FreshAt u l ∨ x.ResetsAt u l ∨ ∃ v, x.Faults u l v
/-- Event `u` sets the word `l` in memory and durable contents at once, as A's `Step.setsWord`: a
    zeroing, a fresh creation, a partial reset, a fault or an undeclared write. -/
def Execution.SetsWord (x : Execution) (u l : Nat) : Prop :=
  (((x.Zeroes u l ∨ x.FreshAt u l ∨ x.ResetsAt u l) ∨ ∃ v, x.Faults u l v) ∨
    ∃ l' v, x.event u = some (.undWrite l' v) ∧ l' = l)
/-- Event `u` makes word `l` and its durable contents agree again, as A's `Step.writeConverges`:
    a writing access of `l`, a zeroing or fresh creation covering `l`, an erasure covering it, or a
    fault of it. A drain, a partial reset and an undeclared write are updates of the word but do not
    reconverge it for cryptographic hygiene, exactly as on A. -/
def Execution.ConvergesAt (x : Execution) (u l : Nat) : Prop :=
  (∃ h e a d, x.event u = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = l) ∨
  x.Zeroes u l ∨ x.FreshAt u l ∨ ∃ v, x.Faults u l v
open Classical in
/-- The word `l` is unwritten fresh content at event `i` in index order (a non-keeping fresh creation,
    no crash or later update or fresh covering between); a read of it carries top label. -/
def Execution.FreshIn (x : Execution) (i l : Nat) : Prop :=
  ∃ u, x.FreshAt u l ∧ u < i ∧
    (∀ k, u < k → k < i → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧
    ∀ w, u < w → w < i →
      ((∀ l', x.event w = some (.drainDev l') → l' ≠ l) → ¬ x.Updates w l) ∧
      (∀ c base size gen owner label kind purpose d ly shp content,
        x.event w = some (.allocFresh c base size gen owner label kind purpose d ly shp content) →
        ¬ (base ≤ l ∧ l < base + size)) ∧
      (∀ l', x.event w = some (.drainDev l') → l' = l →
        ∀ w' hh' ee', x.event w' = some (.devWrite hh' ee') → ee'.kind.writes = true → ee'.loc = l → w' < w →
          ∃ k, w' < k ∧ k < w ∧ (x.event k = some (.drainDev l) ∨ x.event k = some .crash ∨
            (∃ d, x.event k = some (.resetDev d)) ∨
            ∃ h' e' v, x.event k = some (.drainDevTo h' e' v) ∧ h' = hh' ∧ e' = ee' ∧
              identAlive x.event l hh' ee' w' (k + 1) = false))
open Classical in
/-- The label a read of word `l` at `i` through a cell labelled `lb` carries: top while the word is
    unwritten fresh content, `lb` otherwise. -/
noncomputable def Execution.wordLabel (x : Execution) (i l lb : Nat) : Nat :=
  if x.FreshIn i l then 1 <<< 64 else lb
/-- Event `p` makes the current contents of the word `l` durable: a persist of a cell that covers `l`, or a write-back
of `l` by the cache. -/
def Execution.Persists (x : Execution) (p l : Nat) : Prop :=
  (∃ c h, x.event p = some (.persist c h) ∧ x.Covers h l) ∨ x.event p = some (.writeBack l)
/-- No crash lies between the events `a` and `b`. -/
def Execution.NoCrashBetween (x : Execution) (a b : Nat) : Prop :=
  ∀ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) → Hb x a k → Hb x k b → False
/-- The update `u` of `l` may be in the durable contents at the crash `k`: it sets `l` to zero, a fault or an undeclared
    write (`undWrite`, as A's sets word and durable at once), or a persist of `l` after `u` (`u < p`) that does not
    happen before `u`, with no crash between them, happens before `k`, or it is a write with no crash between it and
    `k`, which the cache may still write back as `k` strikes, or a persist after it in happens-before, with no crash
    between them, happens before `k`, so the durable contents it made survive every later crash. A write lost at an
    earlier crash stays lost: a write-back before that crash is an event of its own. -/
def Execution.MayPersist (x : Execution) (u l k : Nat) : Prop :=
  x.Zeroes u l ∨ x.FreshAt u l ∨ x.ResetsAt u l ∨ (∃ v, x.Faults u l v) ∨ (∃ p,
    x.Persists p l ∧ ¬ Hb x p u ∧ Hb x p k ∧ x.NoCrashBetween u p ∧ u < p) ∨
    (x.WritesAt u l ∧ x.NoCrashBetween u k) ∨ (∃ p, x.Persists p l ∧ Hb x u p ∧ Hb x p k ∧ x.NoCrashBetween u p) ∨
    (∃ l' v, x.event u = some (.undWrite l' v) ∧ l' = l)
/-- The update `u` of `l` is certainly made durable before the crash `k`: a persist of a cell covering `l` by the
program after `u`, with no crash between them, happens before `k`. A word-setting update (a zeroing allocation or
erasure, a fault) is not certainly durable: a crash inside the multiword step may leave this word at its earlier durable
value. A write-back of the cache is never certain (it may write back an older value, and no context orders it), as in A.
-/
def Execution.MustPersist (x : Execution) (u l k : Nat) : Prop :=
  ∃ p c h, x.event p = some (.persist c h) ∧ x.Covers h l ∧ Hb x u p ∧ Hb x p k ∧ x.NoCrashBetween u p
/-- The update `u` of `l` may still hold at event `j`: every crash between them may have kept it. -/
def Execution.Survives (x : Execution) (u l j : Nat) : Prop :=
  ∀ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) → Hb x u k → Hb x k j → x.MayPersist u l k
/-- The update `u` of `l` certainly holds at event `j` unless overwritten: every crash between them kept it. -/
def Execution.SurelySurvives (x : Execution) (u l j : Nat) : Prop :=
  ∀ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) → Hb x u k → Hb x k j → x.MustPersist u l k
/-- The value the update `u` gives the word `l`: the value of a write, zero for an allocation or erasure, the raw
content of `l` for a fresh creation, the value of a fault or of an undeclared write, or, for a drain, the value of the
newest queued device write of its word before it that no earlier drain of the word and no crash has consumed or
forgotten (as in A), or, for a `drainDevTo`, the landed value `v` it carries (the named pending entry's value, or torn
between the old word and it without row 11). -/
def Execution.UpdateValue (x : Execution) (u l v : Nat) : Prop :=
  (∃ h e a d, x.event u = some (.access h e a d) ∧ e.value = v) ∨
  ((∃ c base size gen owner label kind purpose d ly shp,
    x.event u = some (.alloc c base size gen owner label kind purpose d
    ly shp)) ∨
    (∃ c h, x.event u = some (.erase c h))) ∧ v = 0 ∨
  (∃ c base size gen owner label kind purpose d ly shp content,
    x.event u = some (.allocFresh c base size gen owner label kind purpose d ly shp content) ∧
    base ≤ l ∧ l < base + size ∧ content l = v) ∨
  (∃ m, x.ResetsAt u m ∧ v = 0) ∨
  (∃ m, x.Faults u m v) ∨
  (∃ l' w h e, x.event u = some (.drainDev l') ∧ e.value = v ∧
    newestDevWriteAt x.event l' w u h e) ∨
  (∃ h e v' w, x.event u = some (.drainDevTo h e v') ∧ v' = v ∧
    pendingDevWriteAt x.event e.loc w u h e) ∨
  (∃ l' v', x.event u = some (.undWrite l' v') ∧ v' = v)
end Gabbro.Core.Axiomatic
