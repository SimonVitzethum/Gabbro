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
party of label `b` when every compartment of
    `a` is one of `b` (`Flows`), and data computed from two values carries both their compartments (`joinLabel`). Two
    parties with disjoint compartments are
    incomparable: neither may see the other's data. -/
abbrev Label := Nat
/-- A lock name. -/
abbrev Lock := Nat

/-- What an allocation holds: data, a key or a nonce. -/
inductive Kind where
  | data
  | key
  | nonce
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
    time): only such a value may leave as a
      declared release. -/
  rel : Reg → Bool
    /-- The number of answers the reference state had received in this start when the context last took into message
    register `m`: an answer received at a later
      position is one the context has not taken. -/
  taken : Reg → Nat := fun _ => 0

/-- A snapshot of the running state a host restore may return to (row 27, `Step.restore`): the
    cells, the words and their durable contents, the handles and domains, the locks, the key and
    nonce bookkeeping, the questions, answers and points reached and the elapsed time — every field
    of `State` but the event list and the copies and physical observations recorded so far — and the
    control state of the contexts with the microarchitectural state, which a restore also sets back
    exactly: the replay is visible in the run (the program executes the snapshotted steps again),
    and independently the hygiene legs forbid the restore event itself, because the rewound key
    bookkeeping lets a key be used twice. The device queues (`devPending`/`devCache`) are deliberately
    no part of a snapshot: a host snapshot captures the program's reference state only, and not
    rewinding queued device writes is the stricter choice (they stay drained-visible, never replayed). -/
structure Snap where
  cells : Loc → Option Cell
  word : Loc → Nat
  held : Ctx → List Cap
  dom : Ctx → Domain
  ended : Ctx → Bool
  elapsed : Domain → Nat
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
  archElapsed : Domain → Nat := fun _ => 0
  ctl : Ctx → Ctl
  uarch : Nat → Nat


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
  | quarantine (c : Ctx) (via : Cap)
  | endCtx (c : Ctx)
  | spawn (c c' : Ctx) (d : Domain)
  | join (c c' : Ctx)
  | switchDomain (c : Ctx) (d : Domain)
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
  | ctEq (c : Ctx) (a b : Cap) (dur : Nat)
    /-- Make the handle `via` read-only: a handle to pass on that its receiver (a device, another context) can read and
    not write (it may still end the cell's life by
      a quarantine or a revocation, as every holder may). -/
  | protect (c : Ctx) (via : Cap)
  /-- A memory-ordering fence; an event without a location. -/
  | fence (c : Ctx) (order : Order)
  /-- Revoke a lent handle. -/
  | revoke (c : Ctx) (via : Cap)
  /-- Erase the whole cell of `via` to zero. -/
  | erase (c : Ctx) (via : Cap)
  /-- The context reaches the point `p`; later events may require it. -/
  | mark (c : Ctx) (p : Nat)
  /-- The context requires that the point `p` was reached before. -/
  | require (c : Ctx) (p : Nat)
  /-- Make the current contents of the cell of `via` durable, whoever wrote them. -/
  | persist (c : Ctx) (via : Cap)
    /-- A crash: every cell falls back to its durable contents (the contents persisted, or written back by the cache
    with `writeBack`) and ends, every handle is lost
      (the durable cell is created again to be used), the writes outside the durable region that were not persisted or
      written back are gone (those that were stay in
      memory, architecturally unreachable: every cell ended, and a creation zeroes its words), every lock is free, every
      context is back in the domain it started in,
      every question and answer and every point reached is forgotten, and only context `0` counts as started: every
      other context runs again once it is spawned again
      (it ran once per start). -/
  | crash
    /-- The context reaches a point where a declared clause must hold; `holds` is its value, which the fixed meaning of
    the `assert` instruction computes from the
      context's register, never the model. -/
  | clause (c : Ctx) (holds : Bool)
    /-- `d` gets a copy of the handle; `c` keeps it, so both may use the cell (shared memory, a register window a device
    and its driver both see). -/
  | share (c d : Ctx) (cap : Cap) (shape : Label)
    /-- A fault of the memory: the word `l` and its durable contents become `v` without any write (radiation, row
    hammering, wear). Only hardware without the row for
      reliable memory makes it. -/
  | fault (l : Loc) (v : Nat)
  /-- Context `c` starts waiting for lock `l`: it draws the lock's next ticket. -/
  | lockWait (c : Ctx) (l : Lock)
    /-- An instruction of context `c` has taken `dur`: every instruction, whether it computes in registers only or has
    an effect, is followed by its tick, which
      charges its duration to the domain of its context. -/
  | tick (c : Ctx) (dur : Nat) (reads : Bool)
    /-- The instruction of context `c` leaves the timing cell `cell` of its domain in state `w`; the reference state
    does not change. -/
  | touch (c : Ctx) (cell w : Nat)
    /-- The hardware runs `n` instructions of context `c` transiently from address `pc`; they leave the timing cell
    `cell` of its domain in state `w`; the reference
      state does not change. -/
  | spec (c : Ctx) (pc n cell w : Nat) (sc : List TChoice) (durSum : Nat)
    /-- The outside sets the state of the timing cell `cell` it shares to `w`; the reference state does not change. -/
  | noise (cell w : Nat)
    /-- The cache writes the word `l` back to durable memory by itself, at any time: its durable contents become its
    current contents. -/
  | writeBack (l : Loc)
    /-- The hardware changes register `r` of context `c` by itself at address `pc` (a fault of a register or of the
    result of an instruction): its number to `v` and
      its handle to `cap`; the reference state does not change. -/
  | glitch (c : Ctx) (pc r v : Nat) (cap : Cap)
    /-- Context `c` forces context `c'` out: `c'` ends between two of its instructions, and the handles it held pass to
    `c` (a hypervisor takes back what its guest
      held). -/
  | preempt (c c' : Ctx)
    /-- An allocation of `context c` the provider refuses (always one no base admits): the instruction runs, nothing
    is created, and the handle register receives `noCap` (read-only, generation
      zero). A step of the acting context, no fault of the environment. -/
  | allocFail (c : Ctx) (size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool)
    /-- A write of an outside party (a DMA device) that is not coherent with the processors: the event
    is recorded and the write is queued in `State.devPending` (with its handle, so a drain can be
    checked against that handle's cell and generation); it becomes the word's contents only at its
    drain (`drainDev`). This is a posted-write queue, not an incoherent per-processor cache: once
    drained, the value is the word's contents for every context, and no stale pre-drain value can be
    read after the drain. Row 13 (`dmaCoherent`) is coherence *and* visibility after completion;
    since every text with a device or an outside party selects row 13, this queued path exists to
    make violations of the memory-safety legs visible on hardware without the row, exactly as the
    coherent `access` write is checked. Only hardware without row 13 takes this step; coherent
    hardware takes the plain `access` write, visible at once. -/
  | devWrite (c : Ctx) (via : Cap) (ev : Event)
    /-- The interconnect drains the queued device writes at `l`: the newest queued value at `l`
    becomes the word's contents, and every queued write at `l` leaves the queue (an older queued
    write at the same word is superseded by the newest, as a posted-write queue coalesces them). -/
  | drainDev (l : Loc)
    /-- A device flushes its own translation cache for the cell at `loc` of generation `gen`: its
    stale translations of that cell (which a revocation, a free or a quarantine left behind for it in
    `State.devCache`, one entry per holding context) are forgotten, so no later write of that context
    uses them; another context's entries stay. The revocation step itself flushes nothing: it records
    the stale entries, and row 21 (`iommuFlush`) then forbids writing through them (in B the flush is
    required by the revocation event itself); without the row the flush is a step the outside may
    take or not. -/
  | flushDev (c : Ctx) (loc : Loc) (gen : Nat)

/-- An undeclared party reads the word `l` (row 24): the reading is recorded as the event
      `Ev.undRead` at the top observer, and the state does not change. Only hardware without
      row 24 (`Hw.noUndeclaredAccess = false`) takes this step; every accepted text selects
      the row. -/
  | undRead (l : Loc)
    /-- An undeclared party writes the word `l` with `v` (row 24): any word, any value, no
      handle. Only hardware without row 24 takes this step. -/
  | undWrite (l : Loc) (v : Nat)
    /-- An undeclared party sets register `r` of context `c` to `v` and its handle to `cap` and
      the instruction pointer to `npc` (row 24), between two instructions of `c`, as a tracer or
      a hypervisor does (`PTRACE_SETREGS`). The reference state does not change, as at a
      `glitch`; the control state is set by the code step that takes it. Only hardware without
      row 24 takes this step. -/
  | undReg (c : Ctx) (pc : Nat) (r v : Nat) (cap : Cap) (npc : Nat)
    /-- The host copies the word `l` out of memory to a place an observer can read (row 25:
      a swap, hibernation or snapshot page, a core dump): the copy `(l, word l)` is recorded in
      `State.copies` and stays there, so an erasure of the word in memory does not reach it.
      Only hardware without row 25 (`Hw.residentPrivate = false`) takes this step. -/
  | copyOut (l : Loc)
    /-- A party observes the word `l` physically — by power, electromagnetic or bus measurement,
      or by remanence after a power loss (row 26): the observation `(l, word l)` is recorded in
      `State.physSeen`. Only hardware without row 26 (`Hw.noPhysicalObservation = false`) takes
      this step. -/
  | physObs (l : Loc)
    /-- The host restores a snapshot of the running state (row 27: a snapshot restore, a
      rollback, a fork or a duplicate): the fields of `Snap` are set back exactly, key and
      nonce bookkeeping included. Only hardware without row 27 (`Hw.noRestore = false`) takes
      this step, and the snapshot may be any earlier state of the run. -/
  | restore (snap : Snap)

/-- The state. `word` holds the contents, `dom` the domain of a context, `elapsed` the summed duration per domain,
`noncesSeen` the (key, nonce value) pairs used,
    `keysUsed` the keys (base and generation: each creation of a key cell is its own key) any cryptographic step used
    and `keysOnce` those a step without a nonce
    used, `marked` the points reached so far, `durable` the contents a crash falls back to, `received` which context
    received which answer, and `written` the
    addresses written since their cell was last zeroed, each with its writer. -/
structure State where
  cells : Loc → Option Cell
  word : Loc → Nat
  held : Ctx → List Cap
  dom : Ctx → Domain
  ended : Ctx → Bool
  events : List Event
  elapsed : Domain → Nat
  noncesSeen : List ((Loc × Nat) × Nat)
  keysUsed : List (Loc × Nat)
  keysOnce : List (Loc × Nat)
  locks : Lock → Option (Ctx × Nat)
  asked : List Nat
  marked : List Nat
  durable : Loc → Nat
    /-- The values written to each word since its cell was last made durable or zeroed: a cache may write any of them
    back to durable memory at any time, so a crash
      may fall back to any of them. -/
  dirty : List (Loc × Nat) := []
  received : List (Ctx × Msg)
    /-- The answers each context received to a question already asked when they arrived, since the last crash: the only
    answers an effect may cite. -/
  prompted : List (Ctx × Msg) := []
    /-- The questions each context asked since the last crash: an answer is the authority of an effect of a context only
    when that context asked its question. -/
  askedBy : List (Ctx × Nat) := []
  /-- The rank each lock was first acquired at; a crash keeps it, so a lock keeps one rank in every start. -/
  lockRank : Lock → Option Nat := fun _ => none
    /-- The writes of secret data (a label above zero) not yet erased: the domain of the writer, the word,
      and the base and generation of the cell written through; an erasure covering the word, a creation
      covering it that does not keep its contents, or a fault writing zero to it removes them. -/
  secretWrites : List (Domain × Loc × Loc × Nat) := []
  written : List (Ctx × Loc)
  /-- The contexts that run: context 0 from the start, every other one from its spawn on. -/
  started : Ctx → Bool := fun c => decide (c = 0)
  /-- The architectural elapsed time of its holder's domain at each lock's last acquisition. -/
  acquiredAt : Lock → Nat := fun _ => 0
  /-- The domain of its holder when each lock was last acquired: the hold time is measured there. -/
  acquiredDom : Lock → Domain := fun _ => 0
    /-- The addresses of the cells whose handle was ever shared or granted: more than one context or an outside party
    may access them (a host that granted a region it
      maps keeps reading it). They are kept by address, through later cells at the same place and through a crash, since
      a party keeps a mapping it was given (as
      noninterference reads it, `ReadableLocAt`). -/
  sharedCells : List Loc := []
    /-- The domain each context starts in: its domain at the start, or the one its last spawn names. A crash puts every
    context back into it. -/
  startDom : Ctx → Domain := fun _ => 0
  /-- The next ticket each lock hands out to a context that starts waiting for it. -/
  nextTicket : Lock → Nat := fun _ => 0
  /-- The ticket each lock serves next. -/
  serving : Lock → Nat := fun _ => 0
  /-- The ticket a context holds for a lock while it waits for it. -/
  ticket : Ctx → Lock → Option Nat := fun _ _ => none
    /-- What a load of a context may see transiently when the hardware lets it pass the context's own newer stores
    (speculative store bypass): for every update of a
      word by a context (a write, or the zeroing of an allocation or an erasure) since the machine first started (a
      crash or a restart by the host flushes no buffer
      of the core), the context, the word and the value the update overwrote (still in the cache, or an older store
      still in the buffer), and whether a fence of the
      context came after it (it ends the bypass where fences are speculation barriers). -/
  bypass : List (Ctx × Loc × Nat × Bool) := []
  /-- The cells allocated since the machine last started: what the memory of this start holds. -/
  sinceStart : List Loc := []
    /-- The cells (address and generation) the program revoked: an outside party loses its mapping of them (an
    unmapping), whatever start they belonged to. -/
  revoked : List (Loc × Nat) := []
  /-- The context that created the cell at each base and generation. -/
  creator : Loc → Nat → Ctx := fun _ _ => 0
  /-- The context that spawned each context in this start. -/
  spawner : Ctx → Option Ctx := fun _ => none
  /-- The contexts forced out in this start (`preempt`): they run nothing more until a crash. -/
  forced : List Ctx := []
    /-- The durable region the text declares, if any: its word address and number of words. The cell created at its
    address with its extent is the durable cell;
      creating it again after a crash keeps its contents. -/
  durRegion : Option (Nat × Nat) := none
    /-- The label of the memory shape so far: the union of the decision labels of every allocation and free so far
    (the `shape` fields of their steps; an outside party's allocation contributes the label of its cell, its
    clearance; hardware contributes 0). Whether a further allocation
    fits depends on the memory shape, so an allocation's status register carries this label. -/
  shapeLab : Label := 0
  /-- The architectural elapsed time per domain: the durations of ticks only. Speculative
      durations charge `elapsed` (the clock and timeline) but no budget or hold limit. -/
  archElapsed : Domain → Nat := fun _ => 0
    /-- The device translation caches, one list of per-context entries: a context, the (base,
    generation, extent) translation it still holds after the program revoked the cell, or freed or
    quarantined it while the context held its handle, until a flush step of that same context
    forgets its entries. A device may write through a cached translation of a dead generation —
    into whatever cell now stands there — unless row 21 (`iommuFlush`) holds for a revocation (a
    free or a quarantine withdraws no mapping by that row; the stale write there is an error the
    legs mark, as after a revocation without the row). -/
  devCache : List (Ctx × Loc × Nat × Nat) := []
    /-- Device writes queued in the posted-write interconnect (hardware without row 13): the writer
    context, the handle it wrote through and the recorded device-write event, newest first; a drain
    makes the newest value at its word the contents, drops every queued write at that word and
    records the drained write as an event of its own. A crash empties the queue and the caches. -/
  devPending : List (Ctx × Cap × Event) := []
    /-- The contexts that have held a handle so far (by allocating, being granted or shared one, or
    taking a forced exit's handles), in the order they first appear: the holders a revocation, free
    or quarantine must leave a stale `devCache` entry for. History, kept through a crash like
    `lockRank`; it grows only, and only in the steps that pass handles. -/
  capCtxs : List Ctx := []
    /-- The copies of words a host copied out of memory (row 25, `Step.copyOut`): each a word
      address and the value it held then. A copy stays readable after the word is erased in
      memory, which is what row 25 excludes. -/
  copies : List (Loc × Nat) := []
    /-- The words a party observed physically (row 26, `Step.physObs`): each a word address and
      the value it held then, including remanence after a crash. -/
  physSeen : List (Loc × Nat) := []

/-- The stale-translation entries ending the cell of `via` (of the given extent) leaves behind in
    `devCache`: one entry per context that has held a handle and still holds a handle of the same
    `(loc, gen)` in the state before the ending step (the write right decides only whether a stale
    write is admissible, not whether the translation was cached), as a device keeps the translation
    it cached for that cell. -/
def State.staleEntries (s : State) (via : Cap) (size : Nat) : List (Ctx × Loc × Nat × Nat) :=
  s.capCtxs.filterMap fun d => if (s.held d).any (fun x => x.loc == via.loc && x.gen == via.gen)
    then some (d, via.loc, via.gen, size) else none

/-- The start state: no allocation, no event, every context running in its domain `dom c`, with the durable region `dur`
the text declares. -/
def State.empty (dom : Ctx → Domain) (dur : Option (Nat × Nat) := none) : State where
  cells := fun _ => none
  word := fun _ => 0
  held := fun _ => []
  dom := dom
  ended := fun _ => false
  events := []
  elapsed := fun _ => 0
  noncesSeen := []
  keysUsed := []
  keysOnce := []
  locks := fun _ => none
  asked := []
  marked := []
  durable := fun _ => 0
  received := []
  written := []
  startDom := dom
  durRegion := dur

/-- The snapshot of state `s` a restore may return to (`Step.restore`). -/
def Snap.ofState (s : State) (ctl : Ctx → Ctl) (uarch : Nat → Nat) : Snap where
  cells := s.cells
  word := s.word
  held := s.held
  dom := s.dom
  ended := s.ended
  elapsed := s.elapsed
  noncesSeen := s.noncesSeen
  keysUsed := s.keysUsed
  keysOnce := s.keysOnce
  locks := s.locks
  asked := s.asked
  marked := s.marked
  durable := s.durable
  dirty := s.dirty
  received := s.received
  prompted := s.prompted
  askedBy := s.askedBy
  lockRank := s.lockRank
  secretWrites := s.secretWrites
  written := s.written
  started := s.started
  acquiredAt := s.acquiredAt
  acquiredDom := s.acquiredDom
  sharedCells := s.sharedCells
  startDom := s.startDom
  nextTicket := s.nextTicket
  serving := s.serving
  ticket := s.ticket
  bypass := s.bypass
  sinceStart := s.sinceStart
  revoked := s.revoked
  creator := s.creator
  spawner := s.spawner
  forced := s.forced
  durRegion := s.durRegion
  shapeLab := s.shapeLab
  archElapsed := s.archElapsed
  ctl := ctl
  uarch := uarch


/-- The label of the cell a handle names: the cell's label when the cell exists, is not freed and its
    generation is the handle's, and the top label (`1 <<< 64`) otherwise, as on B (`Execution.CellLabel`):
    a stale, freed or empty handle names no current cell of its generation, so what it touches is labelled
    as by nothing known, never by the label of a cell of another generation at the same base. -/
def cellLabel (s : State) (cap : Cap) : Nat :=
  match s.cells cap.loc with
  | some cell => if cell.gen = cap.gen ∧ cell.state ≠ .freed then cell.label else 1 <<< 64
  | none => 1 <<< 64

/-- The word `l` lies in the declared durable region. -/
def State.inDurable (s : State) (l : Loc) : Bool :=
  match s.durRegion with
  | some (b, n) => decide (b ≤ l ∧ l < b + n)
  | none => false

/-- The contents of the earlier cell `cell` may pass to a new cell of the owner `owner`, label `label`, kind `kind` and
executability `exec`: the same owner, the
    same kind (and, for data, the same executability), and a label of the earlier cell that flows into `label`. So a key
    never becomes data, data never a key or
    code, and no other domain receives what one domain kept. -/
def Cell.keepsFor (cell : Cell) (owner : Domain) (label : Label) (kind : Kind) (exec : Bool) : Bool :=
  decide (Flows cell.label label) && decide (cell.owner = owner) && decide (cell.kind = kind) &&
    decide (kind = .data → cell.exec = exec)

/-- Context `c` creating a cell at `base` with `size` words, label `label`, kind `kind` and executability `exec` keeps
the contents there: the cell is the declared
    durable region, and the cell created there before it may pass its contents to it (`Cell.keepsFor`). With
    no earlier cell there the creation zeroes its words: the free contents at a start act at a crash before
    any creation (the recovery invariant), not through a first allocation. Every other creation zeroes
    its words. -/
def State.keeps (s : State) (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool) : Bool :=
  match s.durRegion, s.cells base with
  | some (b, n), some cell => decide (base = b) && decide (size = n) && cell.keepsFor (s.dom c) label kind exec
  | _, _ => false

/-- The duration a step charges to the domain of its context: only a tick charges, the duration of the instruction
before it; the duration fields of other steps
    record the duration of their instruction. -/
def Step.dur : Step → Nat
  | .tick _ d _ => d
  | .spec _ _ _ _ _ _ d => d
  | _ => 0

/-- Charge the duration of a step to the domain of its context. -/
def State.charge (s : State) (c : Ctx) (dur : Nat) : State :=
  { s with elapsed := upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) }

end Gabbro.Core.Ref
