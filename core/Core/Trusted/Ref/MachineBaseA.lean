module

public import Core.Trusted.Event
public import Core.Trusted.Instr


/- The reference machine `Ref` (PERFECT-MODEL §2.7): the one small vocabulary in which every guarantee is stated. It is
a TRACE semantics. A step records what
   happened and updates the state; it checks nothing. The guarantees are predicates over runs
   (`Core.Trusted.Properties`), so a run can violate them. The event
   vocabulary lives in `Event`, shared with the independent axiomatic base machine. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Function update; defined here so the trusted vocabulary imports nothing. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- A security domain. -/
abbrev Domain := Nat
/-- A label: a set of compartments, one per bit; `0` is public. Labels form a lattice: data of label `a` may flow to a
party of label `b` when every compartment of `a` is one of `b` (`Flows`), and data computed from two values carries both
their compartments (`joinLabel`). Two parties with disjoint compartments are incomparable: neither may see the other's
data. -/
abbrev Label := Nat
/-- A lock name. -/
abbrev Lock := Nat

/-- What an allocation holds: data, a key, a nonce or the registers of a device (device memory; all else is normal). -/
inductive Kind where
  | data
  | key
  | nonce
  | device
  deriving DecidableEq

/-- An allocation `[base, base + size)` with owner, generation, label, kind and (for keys) purpose. -/
structure Cell where
  size : Nat
  owner : Domain
  gen : Nat
  label : Label
  kind : Kind
  purpose : Nat
  state : CellState
  layout : Nat → Option (Nat × Nat)
  exec : Bool

/-- A handle: the authority to the allocation at `loc` in one generation. `protect` makes it read-only (clears `write`);
no further rights are carried. -/
structure Cap where
  loc : Loc
  gen : Nat
  write : Bool
  deriving DecidableEq

/-- A message to or from the outside, with the label of its data. -/
structure Msg where
  qid : Nat
  label : Label
  payload : Nat
  deriving DecidableEq

/-- The control of one context: its address and its registers. `lab` is the label of the value in each number register:
the label of the data it was computed from. It stands here, not in `Code`, so `Snap` below can name it
without any import cycle: reference state, its control and its snapshot stay in one stricter home. -/
structure Ctl where
  pc : Nat
  reg : Reg → Nat
  cap : Reg → Cap
  msg : Reg → Option Msg
  lab : Reg → Nat
  capLab : Reg → Nat := fun _ => 0
  msgLab : Reg → Nat := fun _ => 0
  ctl : List (Nat × Nat) := []
    /-- The number register holds the direct result of a release function (a keyed hash `mac`, a comparison in constant
    time): only such a value may leave as a declared release. -/
  rel : Reg → Bool
    /-- The number of answers the reference state had received in this start when the context last took into message
    register `m`: an answer received at a later position is one the context has not taken. -/
  taken : Reg → Nat := fun _ => 0

/-- A snapshot of the running state a host restore may return to (row 27, `Step.restore`): the cells, the words and
    their durable contents, the handles and domains, the locks, the key and nonce bookkeeping, the questions, answers
    and points reached, and `freshFree`, the words a fresh allocation left free — every field of `State` but the event
    list and `capCtxs` — and the control state of the contexts with the microarchitectural state, which a restore also
    sets back exactly: the replay is visible in the run (the program executes the snapshotted steps again), and
    independently the hygiene legs forbid the restore event itself, because the rewound key bookkeeping lets a key be
    used twice. The device queues are no part of a snapshot (not rewinding queued device writes is the stricter choice),
    and `devCache` stays NOT restored (device caches are not part of a state snapshot; that is the stricter model). -/
structure Snap where
  cells : Loc → Option Cell
  word : Loc → Nat
  held : Ctx → List Cap
  dom : Ctx → Domain
  ended : Ctx → Bool
  noncesSeen : List ((Loc × Nat) × Nat)
  keysUsed : List (Loc × Nat)
  keysOnce : List (Loc × Nat)
  locks : Lock → Option (Ctx × Nat)
  asked : List Nat
  marked : List Nat
  durable : Loc → Nat
  dirty : List (Loc × Nat) := []
  received : List (Ctx × Msg)
  prompted : List (Ctx × Msg) := []
  askedBy : List (Ctx × Nat) := []
  lockRank : Lock → Option Nat := fun _ => none
  secretWrites : List (Domain × Loc × Loc × Nat) := []
  written : List (Ctx × Loc)
  started : Ctx → Bool := fun c => decide (c = 0)
  acquiredAt : Lock → Nat := fun _ => 0
  acquiredDom : Lock → Domain := fun _ => 0
  sharedCells : List Loc := []
  startDom : Ctx → Domain := fun _ => 0
  nextTicket : Lock → Nat := fun _ => 0
  serving : Lock → Nat := fun _ => 0
  ticket : Ctx → Lock → Option Nat := fun _ _ => none
  bypass : List (Ctx × Loc × Nat × Bool) := []
  sinceStart : List Loc := []
  revoked : List (Loc × Nat) := []
  creator : Loc → Nat → Ctx := fun _ _ => 0
  spawner : Ctx → Option Ctx := fun _ => none
  forced : List Ctx := []
  durRegion : Option (Nat × Nat) := none
  shapeLab : Label := 0
  poolLab : Label := 0
  archElapsed : Domain → Nat := fun _ => 0
  ctl : Ctx → Ctl
  uarch : Nat → Nat
  /-- The words a fresh allocation left free and nothing has since valued (`State.freshFree`),
    restored with the snapshot as every other snapshotted field is. -/
  freshFree : List Loc := []
  /-- The foreign mappings then recorded (`State.aliases`), restored with the snapshot. -/
  aliases : List (Loc × Loc × Nat) := []
  /-- The register file then filled (`State.regOf`), restored with the snapshot. -/
  regOf : Ctx → Reg → Nat × Nat := fun _ _ => (0, 0)


/-- One step: it records an event; nothing is checked. `authBy` is the answer that authorises an effect. -/
inductive Step where
  | alloc (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (purpose : Nat) (dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (shape : Label)
  | free (c : Ctx) (via : Cap) (dur : Nat) (shape : Label)
  /-- An access through the handle `via`. -/
  | access (c : Ctx) (via : Cap) (ev : Event) (authBy : Option Msg) (dur : Nat)
  /-- A send to a party that may read data up to `channel`; `released` marks a declared release. -/
  | send (c : Ctx) (m : Msg) (channel : Label) (released : Bool) (authBy : Option Msg)
  | recv (c : Ctx) (m : Msg)
  /-- A grant moves the handle from `c` to `d`. -/
  | grant (c d : Ctx) (cap : Cap) (authBy : Option Msg) (shape : Label)
  | quarantine (c : Ctx) (via : Cap) (shape : Label)
  | endCtx (c : Ctx) (shape : Label)
  | spawn (c c' : Ctx) (d : Domain)
  | join (c c' : Ctx)
  | switchDomain (c : Ctx) (d : Domain) (shape : Label)
  | clockRead (c : Ctx) (observed : Nat)
    /-- A cryptographic operation with a key handle, an optional nonce cell, the purpose it is used for and the outside
    answer that chose its algorithm, if any. -/
  | crypto (c : Ctx) (key : Cap) (nonce : Option Loc) (purpose : Nat) (algoFrom : Option Msg) (dur : Nat)
  /-- The sanctioned way for a key to leave: wrapped into the cell at `dest`, named by a held handle. -/
  | wrap (c : Ctx) (key : Cap) (dest : Loc)
  /-- Acquire the lock `l` at the declared rank; waiting for a held lock is no step. -/
  | lockAcquire (c : Ctx) (l : Lock) (rank : Nat)
  /-- Release the lock `l`. -/
  | lockRelease (c : Ctx) (l : Lock)
  /-- Register the question `qid` with the outside. -/
  | ask (c : Ctx) (qid : Nat)
    /-- Compare two cell values at a fixed, value-independent duration. -/
  | ctEq (c : Ctx) (a b : Cap) (dur : Nat) (told : Option Nat)
    /-- Make the handle `via` read-only: a handle to pass on that its receiver (a device, another context) can read and
    not write (it may still end the cell's life by a quarantine or a revocation, as every holder may). -/
  | protect (c : Ctx) (via : Cap) (shape : Label)
  /-- A memory-ordering fence; an event without a location. -/
  | fence (c : Ctx) (order : Order)
  /-- Revoke a lent handle. -/
  | revoke (c : Ctx) (via : Cap) (shape : Label)
  /-- Erase the whole cell of `via` to zero. -/
  | erase (c : Ctx) (via : Cap)
  /-- The context reaches the point `p`; later events may require it. -/
  | mark (c : Ctx) (p : Nat)
  /-- The context requires that the point `p` was reached before. -/
  | require (c : Ctx) (p : Nat)
  /-- Make the current contents of the cell of `via` durable, whoever wrote them. -/
  | persist (c : Ctx) (via : Cap)
    /-- A crash: every cell falls back to its durable contents and ends, every handle is lost, every lock
    is free, every context is back in its starting domain, every question/answer/point is forgotten, and
    only context `0` counts as started (others run again once respawned). -/
  | crash
    /-- The context reaches a point where a declared clause must hold; `holds` is its value, which the fixed meaning of
    the `assert` instruction computes from the context's register, never the model. -/
  | clause (c : Ctx) (holds : Bool)
    /-- `d` gets a copy of the handle; `c` keeps it, so both may use the cell (shared memory, a register window a device
    and its driver both see). -/
  | share (c d : Ctx) (cap : Cap) (shape : Label)
    /-- A fault of the memory: the word `l` and its durable contents become `v` without any write (radiation, row
    hammering, wear). Only hardware without the row for reliable memory makes it. -/
  | fault (l : Loc) (v : Nat)
  /-- Context `c` starts waiting for lock `l`: it draws the lock's next ticket. -/
  | lockWait (c : Ctx) (l : Lock)
    /-- An instruction of context `c` has taken `dur`: every instruction, whether it computes in registers only or has
    an effect, is followed by its tick, which charges its duration to the domain of its context. -/
  | tick (c : Ctx) (dur : Nat) (reads : Bool)
    /-- The instruction of context `c` leaves the timing cell `cell` of its domain in state `w`; the reference state
    does not change. -/
  | touch (c : Ctx) (cell w : Nat)
    /-- The hardware runs `n` instructions of context `c` transiently from address `pc`; they leave the timing cell
    `cell` of its domain in state `w`; the reference state does not change. -/
  | spec (c : Ctx) (pc n cell w : Nat) (sc : List TChoice) (durSum : Nat)
    /-- The outside sets the state of the timing cell `cell` it shares to `w`; the reference state does not change. -/
  | noise (cell w : Nat)
    /-- The cache writes the word `l` back to durable memory by itself, at any time: its durable contents become its
    current contents. -/
  | writeBack (l : Loc)
    /-- The hardware changes register `r` of context `c` by itself at address `pc` (a fault of a register or of the
    result of an instruction): its number to `v` and its handle to `cap`; the reference state does not change. -/
  | glitch (c : Ctx) (pc r v : Nat) (cap : Cap)
    /-- Context `c` forces context `c'` out: `c'` ends between two of its instructions, and the handles it held pass to
    `c` (a hypervisor takes back what its guest held). -/
  | preempt (c c' : Ctx) (shape : Label)
    /-- An allocation of `context c` the provider refuses (always one no base admits): the instruction runs, nothing
    is created, and the handle register receives `noCap` (read-only, generation
      zero). A step of the acting context, no fault of the environment. -/
  | allocFail (c : Ctx) (size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (owner : Nat) (shape : Label)
    /-- A write of an outside party (a DMA device) not coherent with the processors: recorded, queued in
    `State.devPending` with its handle, visible only at its drain (`drainDev`). Only hardware without
    row 13 takes it; coherent hardware takes the plain `access` write. -/
  | devWrite (c : Ctx) (via : Cap) (ev : Event)
    /-- The interconnect drains the queued device writes at `l`: the newest queued value at `l`
    becomes the word's contents, and every queued write at `l` leaves the queue (an older queued
    write at the same word is superseded by the newest, as a posted-write queue coalesces them;
    a drain may instead land one named queued write, `drainDevTo`). -/
  | drainDev (l : Loc)
    /-- A device flushes its translation cache for the cell at `loc`/`gen`: its stale entries for that
    cell are forgotten, other contexts' stay. Revocation itself flushes nothing (row 21 forbids writing
    through the entries it records). -/
  | flushDev (c : Ctx) (loc : Loc) (gen : Nat)

/-- An undeclared party reads the word `l` (row 24): the reading is recorded as the event `Ev.undRead` at the top
      observer, and the state does not change. Only hardware without row 24 (`Hw.noUndeclaredAccess = false`) takes this
      step; every accepted text selects the row. -/
  | undRead (l : Loc)
    /-- An undeclared party (row 24) or, in device memory, a stray read (row 56) writes `l` with `v`: any word, any
      value, no handle. Only hardware without one of these rows takes this step. -/
  | undWrite (l : Loc) (v : Nat)
    /-- An undeclared party sets register/handle/IP of `c` between two instructions (row 24). -/
  | undReg (c : Ctx) (pc : Nat) (r v : Nat) (cap : Cap) (npc : Nat)
    /-- The host copies the word `l` out of memory to a place an observer can read (row 25: a swap, hibernation or
    snapshot page, a core dump). The step itself is the copy: no state changes, and an erasure of the word in memory
    does not reach it. Only hardware without row 25 (`Hw.residentPrivate = false`) takes this step. -/
  | copyOut (l : Loc)
    /-- A party observes the word `l` physically — by power, electromagnetic or bus measurement, or by remanence after a
    power loss (row 26); no state changes. Only hardware without row 26 (`Hw.noPhysicalObservation = false`) takes this
    step. -/
  | physObs (l : Loc)
    /-- The host restores a snapshot of the running state (row 27: a snapshot restore, a rollback, a fork or a
      duplicate): the fields of `Snap` are set back exactly, key and nonce bookkeeping included. Only hardware without
      row 27 (`Hw.noRestore = false`) takes this step, and the snapshot may be any earlier state of the run. -/
  | restore (snap : Snap)
  /-- The clock jumps back: only hardware whose clock can show less after a further entry `(c, d)` (no row 28) takes
      this step. The entry is in the outside's time only. -/
  | clockJump (c d : Nat)
    /-- A partial reset (FLR) of any started context `d`, program or device (row 30): the cells it
      created lose their contents, its handles and queued writes are forgotten, its cached
      translations kept; its control returns to its entry, the rest runs on (as S's `Thread.reset`). -/
  | resetDev (d : Ctx)
    /-- An unzeroed allocation (row 31): as `alloc`, but the words take the free `content` and stay
      labelled top where read unwritten (`State.freshFree`). -/
  | allocFresh (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (purpose : Nat) (dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (shape : Label) (content : Loc → Nat)
    /-- A warm restart (row 30): the host ends the program and it starts again as at a crash, but the
      machine and its devices stay on, so queued device writes and cached device translations
      survive. Only hardware without row 30 (`noPartialReset`) takes this step. -/
  | crashWarm
    /-- An undeclared party reads register `r` of context `c`, whose value is `v` (row 24): a debugger or tracer reads
      the saved control of a stopped or preempted context as readily as a running one; the state does not change. Only
      hardware without row 24 (`Hw.noUndeclaredAccess = false`) takes this step (the `CStep.undRegRead` step, which
      binds `v` to the register's value); every accepted text selects the row. A context that ends by `stop` hands over
      its cleared control (`Ctl.cleared`), so a read after its end finds every register empty; a preempted context keeps
      its control (though it runs no more) and is protected only by this step's row gate. -/
  | undRegRead (c : Ctx) (r : Reg) (v : Nat)
    /-- The host maps the physical range `[phys, phys + size)` also at `[virt, virt + size)` (row 25, `residentPrivate`:
      host remapping, merging or aliasing of pages): the triple is recorded in `State.aliases`, and an access at a
      virtual address in it is through the foreign mapping, which `memorySafeAt` and `TypedRun` refuse as not
      handle-based. Only hardware without row 25 (`Hw.residentPrivate = false`) takes this step; no copy out is
      involved, and kind 25 has no further step for it. -/
  | aliasPage (virt phys size : Nat)
    /-- A party observes the control flow of context `c` physically (row 26): the address `pc` it stands at and the
      address `next` control goes to, by power, electromagnetic or bus measurement, with no word observed — the trace
      that decodes a branch on a secret bit between two private cells. The step itself is the observation (as
      `undRead`'s is, no state changes). Only hardware without row 26 (`Hw.noPhysicalObservation = false`) takes this
      step, at observer level zero. -/
  | physObsCF (c : Ctx) (pc next : Nat)
    /-- Firmware or privileged software flips a row field mid-run (row 29, `stableHw`): field `k` takes value `v` from
    now on, so a guard that read the field before reads it differently after. The step itself changes no reference state
    (the flipped semantics is not modelled in every guard); it is visible in the run, and the legs refuse it
    (`TypedRun`): only hardware without row 29 takes it, or without row 18 (`imageIntact`) at field `18`: a changed
    image. Every accepted text selects both rows. -/
  | hwFlip (k v : Nat)
    /-- The host forks (clones) a snapshot of the running state (row 27, `noRestore`): both branches run on from the
      snapshot with the same key and nonce bookkeeping, so each may use `crypto(K, n)` again. The step itself changes no
      reference state (the current branch runs on; the other branch is off this trace); only hardware without row 27
      (`Hw.noRestore = false`) takes it, and the hygiene legs forbid it as they forbid a restore. -/
  | fork (snap : Snap)
    /-- The hardware changes register `r` of context `c` by itself at address `pc` and sets its address to `npc` (a
      clock or voltage glitch skipping instructions, row 7's `cpuFaults`): its number to `v` and its handle to `cap`,
      the value it leaves labelled as the register's own. Only hardware that faults compute or flips fields mid-run
      takes it (`cpuFaults = true ∨ stableHw = false`), as `glitch`; every accepted text selects rows 7 and 29, so no
      accepted run takes it. -/
  | glitchPc (c : Ctx) (pc : Nat) (r : Reg) (v : Nat) (cap : Cap) (npc : Nat)
    /-- The interconnect drains the one named queued device write `(c, via, ev)` at its word: `v` becomes the word's
      contents and only the named entry leaves the queue (one occurrence: the oldest identical queued write, if several
      are queued). `v` is `ev.value`, or, without row 11 (`persistAtomic8`), torn between the word's old contents and
      `ev.value` (`TornOf`); the gate is `OutsideStep`. Posted writes of different devices land in any order, so a drain
      may name any pending entry at its word, not only the newest. -/
  | drainDevTo (c : Ctx) (via : Cap) (ev : Event) (v : Nat)
  /-- Context `c` asks for the start of `c'` in domain `d` and the environment refuses it: no context starts. -/
  | spawnFail (c c' : Ctx) (d : Domain)

/-- The step is a choice of the environment against the program: a start of a context refused, a weak exchange let fail
    for no reason. -/
def Step.refused : Step → Bool
  | .spawnFail .. => true
  | .access _ _ e _ _ => e.exch == some (some true)
  | _ => false
