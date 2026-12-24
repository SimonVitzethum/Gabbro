module

public import Core.Trusted.Event

/-
  Machine B, the axiomatic base machine. A run is not a sequence of states: it is a finite set of
  events related by program order and synchronisation, and every guarantee is a statement about that
  event graph. This file fixes the events. It shares with machine A only the access event of
  `Event`; everything else is written here independently. Nothing is computed, decided or executed.
  All numbers are natural numbers; all collections are finite lists or relations on naturals.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A handle: the authority over the allocation at `base` of one generation. -/
structure Handle where
  base : Loc
  gen : Nat
  write : Bool
  deriving DecidableEq

/-- What kind of storage an allocation provides. -/
inductive CellKind where
  | data
  | key
  | nonce
  /-- Executable memory: code, never written. -/
  | code
  /-- Device memory: the registers of a device. Every other kind is normal memory. -/
  | device
  deriving DecidableEq

/-- The kind of a cell created executable (`exec`) or not: an executable data cell is code. -/
def CellKind.withExec : CellKind → Bool → CellKind
  | .data, true => .code
  | k, _ => k

/-- A message to or from the outside, with the security label of its data. -/
structure Message where
  qid : Nat
  label : Nat
  payload : Nat
  deriving DecidableEq

/-- One event of a run. `auth` names the event (an index in the run) of the answer that authorises an
    effect; `dur` is the duration of the instruction that made the event, which the tick after it charges
    to the domain of the acting context. -/
inductive Ev where
  /-- A cell `[base, base + size)` of generation `gen` is created for `owner`, with a label, a kind,
      (for keys) a purpose and the layout of its slots: by the start convention, `layout off` gives the
      type and width of the slot beginning at `off`, and is `none` at an interior word of a slot, at
      padding and at an untyped field (see `LayoutOk`). The acting context receives the full handle. -/
  | alloc (c : Ctx) (base size gen owner label : Nat) (kind : CellKind) (purpose dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (shape : Nat)
  /-- The cell of the handle ends its life. -/
  | free (c : Ctx) (h : Handle) (dur : Nat) (shape : Nat)
  /-- A memory access through a handle. -/
  | access (h : Handle) (e : Event) (auth : Option Nat) (dur : Nat)
  /-- A send to a party that may read data up to `channel`; `released` marks a declared release. -/
  | send (c : Ctx) (m : Message) (channel : Nat) (released : Bool) (auth : Option Nat)
  /-- A message arrives from the outside. -/
  | recv (c : Ctx) (m : Message)
  /-- The handle moves from `c` to `d`. -/
  | grant (c d : Ctx) (h : Handle) (auth : Option Nat) (shape : Nat)
  /-- The cell of the handle is quarantined: no further use. -/
  | quarantine (c : Ctx) (h : Handle) (shape : Nat)
  /-- A context ends. -/
  | endCtx (c : Ctx) (shape : Nat)
  /-- A context creates the context `c'` in domain `d`. -/
  | spawn (c c' d : Nat)
  /-- A context waits for the end of `c'`. -/
  | join (c c' : Ctx)
  /-- A context changes its domain. -/
  | switchDomain (c : Ctx) (d : Nat) (shape : Nat)
  /-- A clock reading. -/
  | clockRead (c : Ctx) (observed : Nat)
  /-- A cryptographic operation with a key handle, an optional nonce (its cell and the value read from it),
      a purpose, the answer that chose its algorithm, if any, and the update the nonce was read from (none: no
      update, the word was zero). -/
  | crypto (c : Ctx) (key : Handle) (nonce : Option (Loc × Nat)) (purpose : Nat) (algoFrom : Option Nat) (dur : Nat)
      (nonceFrom : Option Nat)
  /-- A key is wrapped into the cell at `dest`, named by a held handle. -/
  | wrap (c : Ctx) (key : Handle) (dest : Loc)
  /-- A lock is acquired at a declared rank. -/
  | lockAcquire (c : Ctx) (l rank : Nat)
  /-- A lock is released. -/
  | lockRelease (c : Ctx) (l : Nat)
  /-- A question is registered with the outside. -/
  | ask (c : Ctx) (qid : Nat)
  /-- A comparison of two cells at a fixed, value-independent duration, with the updates its two words were
      read from (none: no update, the word was zero). -/
  | ctEq (c : Ctx) (a b : Handle) (dur : Nat) (aFrom bFrom told : Option Nat)
  /-- The handle is made read-only. -/
  | protect (c : Ctx) (h : Handle) (shape : Nat)
  /-- A memory fence. -/
  | fence (c : Ctx) (order : Order)
  /-- A lent handle is revoked. -/
  | revoke (c : Ctx) (h : Handle) (shape : Nat)
  /-- The contents of the handle's cell are erased to zero. -/
  | erase (c : Ctx) (h : Handle)
  /-- The context reaches the point `p`. -/
  | mark (c : Ctx) (p : Nat)
  /-- The context requires the point `p`. -/
  | require (c : Ctx) (p : Nat)
  /-- The current contents of the handle's cell become durable, whoever wrote them (as A's `persist`). -/
  | persist (c : Ctx) (h : Handle)
  /-- A crash: volatile contents are lost. -/
  | crash
  /-- The context reaches a point where a declared clause must hold; `holds` is its value. -/
  | clause (c : Ctx) (holds : Bool)
  /-- `d` gets a copy of the handle; `c` keeps it. -/
  | share (c d : Ctx) (h : Handle) (shape : Nat)
  /-- A fault of the memory: the word `l` and its durable contents become `v`; it is in no program order. -/
  | fault (l v : Nat)
  /-- Context `c` starts waiting for lock `l`. -/
  | lockWait (c : Ctx) (l : Nat)
  /-- An instruction of context `c` has taken `dur`: every instruction is followed by its tick. -/
  | tick (c : Ctx) (dur : Nat) (reads : Bool)
  /-- The instruction of context `c` leaves the timing cell `cell` of its domain in state `w`: every tick is
      followed by its touch. -/
  | touch (c : Ctx) (cell w : Nat)
  /-- The hardware runs `n` instructions of context `c` transiently from address `pc`; they leave the timing
      cell `cell` of its domain in state `w` and change nothing else. -/
  | spec (c : Ctx) (pc n cell w : Nat) (sc : List TChoice) (durSum : Nat)
  /-- The outside sets the state of the timing cell `cell` it shares to `w`; it is in no program order. -/
  | noise (cell w : Nat)
  /-- The cache writes the word `l` back to durable memory by itself; it is in no program order. -/
  | writeBack (l : Nat)
  /-- The hardware changes register `r` of context `c` by itself at address `pc`: its number to `v` and its
      handle to `h`; it is in the program order of `c`, between two of its instructions. -/
  | glitch (c : Ctx) (pc r v : Nat) (h : Handle)
  /-- Context `c` forces context `c'` out: `c'` ends between two of its instructions, and the handles `hs` it
      held pass to `c`. -/
  | preempt (c c' : Ctx) (hs : List Handle) (shape : Nat)
  /-- An allocation of `c` the provider refuses (always one no base admits): nothing is created, and the acting
      context receives the empty handle. In the program order of `c`, like an allocation. -/
  | allocFail (c : Ctx) (size : Nat) (label : Nat) (kind : CellKind) (purpose dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (owner : Nat) (shape : Nat)
  /-- A write of an outside party without coherent DMA (row 13): recorded like an outside write, but the update a later
    read reads from only once a `drainDev` of its word follows (`visibleUpdate`); before its drain visible to no
    processor (A queues it in `State.devPending`). Posted-write queue, not a per-processor cache: once drained, visible
    to every context. Row 13 is coherence and visibility after completion; required of device/outside texts, this path
    exists to make violations visible, exactly as the coherent outside write is checked. -/
  | devWrite (h : Handle) (e : Event)
  /-- The interconnect drains the queued device writes at `l`: the newest queued write to `l` becomes visible and every
    queued write at `l` is consumed (an older one is superseded, and a crash in between forgets the queue, as in A; a
    drain may instead land one named queued write, `drainDevTo`). A hardware event, in no context's program order. -/
  | drainDev (l : Nat)
  /-- An outside party flushes its own device translation cache for the cell at `l` of generation `gen`: the stale
    translation a revocation, free or quarantine left behind for it is forgotten (row 21 guarantees the flush at a
    revocation itself, in `ExecutionOf`'s stale clauses; a free or quarantine leaves the entry without that row, and a
    crash clears every cache, as in A; without the row this step may come late or never). -/
  | flushDev (c : Ctx) (l gen : Nat)
  /-- An undeclared party reads the word `l`, whose value is `v` (row 24, `noUndeclaredAccess`):
    seen at the top observer. Only hardware without the row admits it (`ExecutionOf`). -/
  | undRead (l v : Nat)
  /-- An undeclared party (row 24) or, in device memory, a stray read (row 56) writes `l` with `v`: any word, any value,
    no handle; A's `undWrite` changes the word and its durable contents, and B reads it as a write
    (`WritesAt`/`UpdateValue`). Only hardware without one of the rows admits it. -/
  | undWrite (l v : Nat)
  /-- An undeclared party sets register `r` of context `c` to `v` and its handle to `h` and the instruction pointer to
    `npc` (row 24), between two instructions of `c`, in its program order. Only hardware without the row admits it. -/
  | undSet (c : Ctx) (pc : Nat) (r v : Nat) (h : Handle) (npc : Nat)
  /-- The host copies the word `l`, whose value is `v`, out of memory to a place an observer can
    read (row 25, `residentPrivate`): swap, hibernation or snapshot page, core dump; the event
    itself is what `Typed` reads and forbids. Only hardware without the row admits it. -/
  | copyOut (l v : Nat)
  /-- A party observes the word `l`, whose value is `v`, physically — power, electromagnetic or bus measurement,
    remanence after a power loss (row 26, `noPhysicalObservation`), at observer level zero; the event itself is what
    `Typed` reads and forbids. Only hardware without the row admits it. -/
  | physObs (l v : Nat)
  /-- The host restores a snapshot of the running state (row 27, `noRestore`): a snapshot
    restore or rollback, a fork or a duplicate, key and nonce bookkeeping included; the second
    use of a rewound key is what the hygiene legs see. Only hardware without the row admits it. -/
  | restore
  /-- The clock jumps back: only hardware whose clock can show less after a further entry `(c, d)`, so without row 28
    (`monotonicClock`). In no program order. -/
  | clockJump (c d : Nat)
  /-- A partial reset of any started context `d`, program or device: on A and B the words of the cells it created become
  zero, its handles are gone, all queued device writes are forgotten and its cached translations are kept, and it starts
  again at its entry; only hardware without row 30 (`noPartialReset`) takes it. In the program order of `d`, as in A. -/
  | resetDev (d : Ctx)
  /-- An allocation whose contents are not zeroed (hardware without row 31, `zeroesFresh`): created as
    `alloc`, but its words take the free contents `content`, read at top label while unwritten. -/
  | allocFresh (c : Ctx) (base size gen owner label : Nat) (kind : CellKind) (purpose dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (shape : Nat) (content : Loc → Nat)
  /-- A warm restart (row 30): the program starts again as at a crash, but device translation caches and queued writes
    survive (`StaleBefore` does not count it as a flush). Only hardware without the row takes it. -/
  | crashWarm
  /-- An undeclared party reads register `r` of context `c`, whose value is `v` (row 24, `noUndeclaredAccess`): the
    saved control of a stopped or preempted context as readily as a running one's; in no context's program order (the
    hardware's class, like `undRead`). Only hardware without the row admits it. A thread that ends hands over its
    cleared control (`Ended` in `Thread/Base2`), so a read after its end finds every register empty; a preempted thread
    keeps its control and is protected only by this row gate. -/
  | undRegRead (c : Ctx) (r v : Nat)
  /-- The host maps the physical range `[phys, phys + size)` also at `[virt, virt + size)` (row 25, `residentPrivate`:
  remapping, merging or aliasing of pages): in no context's program order. An access at a virtual address in it (virtual
  ≠ physical) is through the foreign mapping and never typed (`Typed`). Only hardware without the row admits it. -/
  | aliasPage (virt phys size : Nat)
  /-- A party observes the control flow of context `c` physically — address `pc`, next address `next` (row 26,
    `noPhysicalObservation`): a trace decoding control flow with no word observed, at observer level zero (`Obs.physCF`
    there). In no context's program order. Only hardware without the row admits it. -/
  | physObsCF (c : Ctx) (pc next : Nat)
  /-- Firmware or privileged software flips row field `k` to `v` mid-run (row 29, `stableHw`): every guard reading the
    field reads it differently from here on. The event itself changes no execution (the flipped semantics is not
    modelled in every guard); it is visible in the graph and `Typed` refuses it. Only hardware without the row admits
    it; every accepted text selects the row. In no context's program order. -/
  | hwFlip (k v : Nat)
  /-- The host forks (clones) a snapshot of the running state (row 27, `noRestore`): both branches run on with the same
    key and nonce bookkeeping, so each may use `crypto(K, n)` again. The event itself changes no execution (the current
    branch runs on); only hardware without the row admits it, and `CryptoHygiene` forbids it as it forbids a restore. In
    no context's program order. -/
  | fork
  /-- The hardware changes register `r` of context `c` by itself at address `pc` and sets its address to `npc` (a glitch
    skipping instructions): its number to `v` and its handle to `h`, the value labelled as the register's own; in the
    program order of `c`, between two of its instructions, as `glitch`. Only hardware that faults compute or flips
    fields mid-run admits it; every accepted text selects rows 7 and 29. -/
  | glitchPc (c : Ctx) (pc r v : Nat) (h : Handle) (npc : Nat)
  /-- The interconnect drains the one named queued device write `e` through `h`: `v` becomes the word's contents and
    only the named entry leaves the queue (one occurrence: the oldest identical queued write, if several identical
    entries are queued). `v` is `e.value`, or, without row 11 (`persistAtomic8`), torn between the word's old contents
    and `e.value`; the gate is `ExecutionOf`. Posted writes of different devices land in any order, so a drain may name
    any pending entry at its word, not only the newest. In no context's program order. -/
  | drainDevTo (h : Handle) (e : Event) (v : Nat)
  /-- Context `c` asks for the start of `c'` in domain `d` and the environment refuses it: no context starts. -/
  | spawnFail (c c' d : Nat)

/-- The event is the hardware's: a crash, a fault of memory, noise or a write-back of the cache. `Ev.ctx` files
    it under context `0`, but it is in no context's program order. -/
def Ev.ofHw : Ev → Bool
  | .crash => true
  | .crashWarm => true
  | .fault .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .drainDev .. => true
  | .drainDevTo .. => true
  | .clockJump .. => true
  | .undRead .. => true
  | .undWrite .. => true
  | .copyOut .. => true
  | .physObs .. => true
  | .restore => true
  | .undRegRead .. => true
  | .aliasPage .. => true
  | .physObsCF .. => true
  | .hwFlip .. => true
  | .fork => true
  | _ => false

/-- The event is a choice of the environment against the program: a start of a context refused, a weak exchange let fail
    for no reason. -/
def Ev.refused : Ev → Bool
  | .spawnFail .. => true
  | .access _ e _ _ => e.exch == some (some true)
  | _ => false

/-- The context that acts in an event. -/
def Ev.ctx : Ev → Ctx
  | .alloc c .. => c
  | .free c .. => c
  | .access _ e .. => e.ctx
  | .send c .. => c
  | .recv c .. => c
  | .grant c .. => c
  | .quarantine c .. => c
  | .endCtx c shp => c
  | .spawn c .. => c
  | .join c .. => c
  | .switchDomain c .. => c
  | .clockRead c .. => c
  | .crypto c .. => c
  | .wrap c .. => c
  | .lockAcquire c .. => c
  | .lockRelease c .. => c
  | .ask c .. => c
  | .protect c .. => c
  | .ctEq c .. => c
  | .fence c .. => c
  | .revoke c .. => c
  | .erase c .. => c
  | .mark c .. => c
  | .require c .. => c
  | .persist c .. => c
  | .crash => 0
  | .crashWarm => 0
  | .clause c .. => c
  | .share c .. => c
  | .fault .. => 0
  | .lockWait c .. => c
  | .tick c .. => c
  | .touch c .. => c
  | .spec c .. => c
  | .noise .. => 0
  | .writeBack .. => 0
  | .glitch c .. => c
  | .preempt c .. => c
  | .allocFail c .. => c
  | .devWrite _ e => e.ctx
  | .drainDev _ => 0
  | .flushDev c .. => c
  | .clockJump .. => 0
  | .resetDev d => d
  | .allocFresh c .. => c
  | .undRead .. => 0
  | .undWrite .. => 0
  | .undSet c .. => c
  | .copyOut .. => 0
  | .physObs .. => 0
  | .restore => 0
  | .undRegRead .. => 0
  | .aliasPage .. => 0
  | .physObsCF .. => 0
  | .hwFlip .. => 0
  | .fork => 0
  | .glitchPc c .. => c
  | .drainDevTo .. => 0
  | .spawnFail c .. => c

/-- The duration an event charges to its context's domain: a tick charges the duration of its instruction;
    the duration fields of other events record the duration of their instruction, which its tick charges. -/
def Ev.duration : Ev → Nat
  | .tick _ d _ => d
  | .spec _ _ _ _ _ _ d => d
  | _ => 0

/-- The duration an event charges to a budget or hold limit: only a tick charges. -/
def Ev.archDuration : Ev → Nat
  | .tick _ d _ => d
  | _ => 0

end Gabbro.Core.Axiomatic
