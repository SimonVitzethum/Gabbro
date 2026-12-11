module

public import Core.Trusted.Event

/-
  The reference machine `Ref` (PERFECT-MODEL §2.7): the one small vocabulary in which every guarantee is
  stated. It is a TRACE semantics. A step records what happened and updates the state; it checks nothing.
  The guarantees are predicates over runs (`Core.Trusted.Properties`), so a run can violate them.
  The event vocabulary lives in `Event`, shared with the independent axiomatic base machine.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Function update; defined here so the trusted vocabulary imports nothing. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- A security domain. -/
abbrev Domain := Nat
/-- A label: a set of compartments, one per bit; `0` is public. Labels form a lattice: data of label `a` may
    flow to a party of label `b` when every compartment of `a` is one of `b` (`Flows`), and data computed from
    two values carries both their compartments (`joinLabel`). Two parties with disjoint compartments are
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

/-- A handle: the authority to the allocation at `loc` in one generation. `protect` makes it read-only
    (clears `write`); no further rights are carried. -/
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

/-- One step: it records an event; nothing is checked. `authBy` is the answer that authorises an effect. -/
inductive Step where
  | alloc (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (purpose : Nat) (dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool)
  | free (c : Ctx) (via : Cap) (dur : Nat)
  /-- An access through the handle `via`. -/
  | access (c : Ctx) (via : Cap) (ev : Event) (authBy : Option Msg) (dur : Nat)
  /-- A send to a party that may read data up to `channel`; `released` marks a declared release. -/
  | send (c : Ctx) (m : Msg) (channel : Label) (released : Bool) (authBy : Option Msg)
  | recv (c : Ctx) (m : Msg)
  /-- A grant moves the handle from `c` to `d`. -/
  | grant (c d : Ctx) (cap : Cap) (authBy : Option Msg)
  | quarantine (c : Ctx) (via : Cap)
  | endCtx (c : Ctx)
  | spawn (c c' : Ctx) (d : Domain)
  | join (c c' : Ctx)
  | switchDomain (c : Ctx) (d : Domain)
  | clockRead (c : Ctx) (observed : Nat)
  /-- A cryptographic operation with a key handle, an optional nonce cell, the purpose it is used for and
      the outside answer that chose its algorithm, if any. -/
  | crypto (c : Ctx) (key : Cap) (nonce : Option Loc) (purpose : Nat) (algoFrom : Option Msg) (dur : Nat)
  /-- The sanctioned way for a key to leave: wrapped into the cell at `dest`. -/
  | wrap (c : Ctx) (key : Cap) (dest : Loc)
  /-- Acquire the lock `l` at the declared rank; waiting for a held lock is no step. -/
  | lockAcquire (c : Ctx) (l : Lock) (rank : Nat)
  /-- Release the lock `l`. -/
  | lockRelease (c : Ctx) (l : Lock)
  /-- Register the question `qid` with the outside. -/
  | ask (c : Ctx) (qid : Nat)
    /-- Compare two cell values at a fixed, value-independent duration. -/
  | ctEq (c : Ctx) (a b : Cap) (dur : Nat)
  /-- Make the handle `via` read-only: a handle to pass on that its receiver (a
      device, another context) can read and not write (it may still end the cell's life by a quarantine or a
      revocation, as every holder may). -/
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
  /-- A crash: every cell falls back to its durable contents (the contents persisted, or written back by the
      cache with `writeBack`) and ends, every handle is lost (the durable cell is created again to be used),
      the writes outside the durable region that were not persisted or written back are gone (those that were
      stay in memory, architecturally unreachable: every cell ended, and a creation zeroes its words), every lock is free, every context is back in the
      domain it started in, every question and answer and every point reached is forgotten, and only context
      `0` counts as started:
      every other context runs again once it is spawned again (it ran once per start). -/
  | crash
  /-- The context reaches a point where a declared clause must hold; `holds` is its value, which the
      fixed meaning of the `assert` instruction computes from the context's register, never the model. -/
  | clause (c : Ctx) (holds : Bool)
  /-- `d` gets a copy of the handle; `c` keeps it, so both may use the cell (shared memory, a register
      window a device and its driver both see). -/
  | share (c d : Ctx) (cap : Cap)
  /-- A fault of the memory: the word `l` and its durable contents become `v` without any write (radiation,
      row hammering, wear). Only hardware without the row for reliable memory makes it. -/
  | fault (l : Loc) (v : Nat)
  /-- Context `c` starts waiting for lock `l`: it draws the lock's next ticket. -/
  | lockWait (c : Ctx) (l : Lock)
  /-- An instruction of context `c` has taken `dur`: every instruction, whether it computes in registers only
      or has an effect, is followed by its tick, which charges its duration to the domain of its context. -/
  | tick (c : Ctx) (dur : Nat)
  /-- The instruction of context `c` leaves the timing cell `cell` of its domain in state `w`; the reference
      state does not change. -/
  | touch (c : Ctx) (cell w : Nat)
  /-- The hardware runs `n` instructions of context `c` transiently from address `pc`; they leave the timing
      cell `cell` of its domain in state `w`; the reference state does not change. -/
  | spec (c : Ctx) (pc n cell w : Nat) (sc : List TChoice)
  /-- The outside sets the state of the timing cell `cell` it shares to `w`; the reference state does not
      change. -/
  | noise (cell w : Nat)
  /-- The cache writes the word `l` back to durable memory by itself, at any time: its durable contents become
      its current contents. -/
  | writeBack (l : Loc)
  /-- The hardware changes register `r` of context `c` by itself at address `pc` (a fault of a register or of
      the result of an instruction): its number to `v` and its handle to `cap`; the reference state does not
      change. -/
  | glitch (c : Ctx) (pc r v : Nat) (cap : Cap)
  /-- Context `c` forces context `c'` out: `c'` ends between two of its instructions, and the handles it held
      pass to `c` (a hypervisor takes back what its guest held). -/
  | preempt (c c' : Ctx)
  /-- An allocation of `context c` that no base admits: the instruction runs, nothing is created, and the
      handle register receives `noCap` (read-only, generation zero). A step of the acting context, no fault
      of the environment. -/
  | allocFail (c : Ctx) (size : Nat) (label : Label) (kind : Kind) (purpose dur : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool)

/-- The classes of effects that the text names. -/
inductive Effect where
  | alloc | free | grant | share | quarantine | revoke | protect | erase | persist | wrap | crypto
  | spawn | join | lock | unlock | send | ask | switchDomain | clock
  /-- A declared clause is checked. -/
  | clause
  /-- A point of an order obligation is marked, or required. -/
  | mark | require
  /-- A context is forced out. -/
  | preempt
  deriving DecidableEq

/-- The effect class of a reference step, if it has one. -/
def Step.effect : Step → Option Effect
  | .alloc .. => some .alloc
  | .allocFail .. => some .alloc
  | .free .. => some .free
  | .grant .. => some .grant
  | .share .. => some .share
  | .quarantine .. => some .quarantine
  | .revoke .. => some .revoke
  | .protect .. => some .protect
  | .erase .. => some .erase
  | .persist .. => some .persist
  | .wrap .. => some .wrap
  | .crypto .. => some .crypto
  | .spawn .. => some .spawn
  | .join .. => some .join
  | .lockAcquire .. => some .lock
  | .lockWait .. => some .lock
  | .lockRelease .. => some .unlock
  | .send .. => some .send
  | .ask .. => some .ask
  | .switchDomain .. => some .switchDomain
  | .clockRead .. => some .clock
  | .clause .. => some .clause
  | .mark .. => some .mark
  | .require .. => some .require
  | .preempt .. => some .preempt
  | _ => none

/-- The state. `word` holds the contents, `dom` the domain of a context, `elapsed` the summed duration
    per domain, `noncesSeen` the (key, nonce value) pairs used, `keysUsed` the keys (base and generation: each
    creation of a key cell is its own key) any
    cryptographic step used and `keysOnce` those a step without a nonce used, `marked` the points reached so far, `durable` the contents a crash falls back to, `received` which context received
    which answer, and `written` the addresses written since their cell was last zeroed, each with its writer. -/
structure State where
  cells : Loc → Option Cell
  word : Loc → Nat
  held : Ctx → List Cap
  dom : Ctx → Domain
  ended : Ctx → Bool
  events : List Event
  answered : List Msg
  elapsed : Domain → Nat
  noncesSeen : List ((Loc × Nat) × Nat)
  keysUsed : List (Loc × Nat)
  keysOnce : List (Loc × Nat)
  locks : Lock → Option (Ctx × Nat)
  asked : List Nat
  marked : List Nat
  durable : Loc → Nat
  /-- The values written to each word since its cell was last made durable or zeroed: a cache may write any of
      them back to durable memory at any time, so a crash may fall back to any of them. -/
  dirty : List (Loc × Nat) := []
  received : List (Ctx × Msg)
  /-- The answers each context received to a question already asked when they arrived, since the last
      crash: the only answers an effect may cite. -/
  prompted : List (Ctx × Msg) := []
  /-- The questions each context asked since the last crash: an answer is the authority of an effect of a
      context only when that context asked its question. -/
  askedBy : List (Ctx × Nat) := []
  /-- The rank each lock was first acquired at; a crash keeps it, so a lock keeps one rank in every start. -/
  lockRank : Lock → Option Nat := fun _ => none
  /-- The writes of secret data (a label above zero) not yet erased: the domain of the writer, the word, and
      the base and generation of the cell written through; only an erasure of that cell removes them. -/
  secretWrites : List (Domain × Loc × Loc × Nat) := []
  written : List (Ctx × Loc)
  /-- The contexts that run: context 0 from the start, every other one from its spawn on. -/
  started : Ctx → Bool := fun c => decide (c = 0)
  /-- The elapsed time of its holder's domain when each lock was last acquired. -/
  acquiredAt : Lock → Nat := fun _ => 0
  /-- The domain of its holder when each lock was last acquired: the hold time is measured there. -/
  acquiredDom : Lock → Domain := fun _ => 0
  /-- The addresses of the cells whose handle was ever shared or granted: more than one context or an outside
      party may access them (a host that granted a region it maps keeps reading it). They are kept by address,
      through later cells at the same place and through a crash, since a party keeps a mapping it was given
      (as noninterference reads it, `ReadableLocAt`). -/
  sharedCells : List Loc := []
  /-- The domain each context starts in: its domain at the start, or the one its last spawn names. A crash
      puts every context back into it. -/
  startDom : Ctx → Domain := fun _ => 0
  /-- The next ticket each lock hands out to a context that starts waiting for it. -/
  nextTicket : Lock → Nat := fun _ => 0
  /-- The ticket each lock serves next. -/
  serving : Lock → Nat := fun _ => 0
  /-- The ticket a context holds for a lock while it waits for it. -/
  ticket : Ctx → Lock → Option Nat := fun _ _ => none
  /-- What a load of a context may see transiently when the hardware lets it pass the context's own newer stores
      (speculative store bypass): for every update of a word by a context (a write, or the zeroing of an
      allocation or an erasure) since the machine first started (a crash or a restart by the host flushes no
      buffer of the core), the context, the word and the value the update
      overwrote (still in the cache, or an older store still in the buffer), and whether a fence of the context
      came after it (it ends the bypass where fences are speculation barriers). -/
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
  /-- The durable region the text declares, if any: its word address and number of words. The cell created at
      its address with its extent is the durable cell; creating it again after a crash keeps its contents. -/
  durRegion : Option (Nat × Nat) := none

/-- The start state: no allocation, no event, every context running in its domain `dom c`, with the durable
    region `dur` the text declares. -/
def State.empty (dom : Ctx → Domain) (dur : Option (Nat × Nat) := none) : State where
  cells := fun _ => none
  word := fun _ => 0
  held := fun _ => []
  dom := dom
  ended := fun _ => false
  events := []
  answered := []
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

/-- The word `l` lies in the declared durable region. -/
def State.inDurable (s : State) (l : Loc) : Bool :=
  match s.durRegion with
  | some (b, n) => decide (b ≤ l ∧ l < b + n)
  | none => false

/-- The contents of the earlier cell `cell` may pass to a new cell of the owner `owner`, label `label`, kind
    `kind` and executability `exec`: the same owner, the same kind (and, for data, the same executability), and
    a label of the earlier cell that flows into `label`. So a key never becomes data, data never a key or code,
    and no other domain receives what one domain kept. -/
def Cell.keepsFor (cell : Cell) (owner : Domain) (label : Label) (kind : Kind) (exec : Bool) : Bool :=
  decide (Flows cell.label label) && decide (cell.owner = owner) && decide (cell.kind = kind) &&
    decide (kind = .data → cell.exec = exec)

/-- Context `c` creating a cell at `base` with `size` words, label `label`, kind `kind` and executability
    `exec` keeps the contents there: the cell is the declared durable region, and the cell created there before
    it may pass its contents to it (`Cell.keepsFor`). Every other creation zeroes its words. -/
def State.keeps (s : State) (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool) : Bool :=
  match s.durRegion, s.cells base with
  | some (b, n), some cell => decide (base = b) && decide (size = n) && cell.keepsFor (s.dom c) label kind exec
  | _, _ => false

/-- The duration a step charges to the domain of its context: only a tick charges, the duration of the
    instruction before it; the duration fields of other steps record the duration of their instruction. -/
def Step.dur : Step → Nat
  | .tick _ d => d
  | _ => 0

/-- Charge the duration of a step to the domain of its context. -/
def State.charge (s : State) (c : Ctx) (dur : Nat) : State :=
  { s with elapsed := upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) }

/-- The state after one step. A new allocation starts with all its words zero, in memory and in their
    durable contents, so no data of an earlier owner of the same addresses is visible through it, not even
    after a crash; only the durable cell created again keeps its contents (`State.keeps`), and a secret written
    into the earlier cell is then still owed its erasure. An erasure of a cell covering a word discharges every
    secret written there, whichever cell it was written through (so the durable cell created again can erase
    what was written into the earlier one, as in B and S); a new creation does not (the program erases its
    secrets itself). An erasure clears the durable contents too. -/
def Step.apply (s : State) : Step → State
  | .alloc c base size label kind purpose dur layout exec =>
      let gen : Nat := (s.cells base).elim 0 fun cell => cell.gen + 1
      let keep : Bool := s.keeps c base size label kind exec
      ({ s with
        cells := upd s.cells base (some
          { size := size, owner := s.dom c, gen := gen, label := label, kind := kind, purpose := purpose,
            state := .live, layout := layout, exec := exec })
        sinceStart := base :: s.sinceStart
        creator := fun l g => if l = base ∧ g = gen then c else s.creator l g
        bypass := if keep then s.bypass else
          (List.range size).map (fun k => (c, base + k, s.word (base + k), false)) ++ s.bypass
        word := fun l => if keep = false ∧ base ≤ l ∧ l < base + size then 0 else s.word l
        durable := fun l => if keep = false ∧ base ≤ l ∧ l < base + size then 0 else s.durable l
        dirty := s.dirty.filter fun p => keep || !decide (base ≤ p.1 ∧ p.1 < base + size)
        written := s.written.filter fun p => keep || !decide (base ≤ p.2 ∧ p.2 < base + size)
        held := upd s.held c ({ loc := base, gen := gen, write := true } :: s.held c) })
  | .free c via dur =>
      ({ s with
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .freed })
        held := upd s.held c ((s.held c).filter fun x => x ≠ via) })
  | .access c via ev _ dur =>
      ({ s with
        events := s.events ++ [ev]
        bypass := if ev.kind.writes then (c, ev.loc, s.word ev.loc, false) :: s.bypass else s.bypass
        secretWrites := if ev.kind.writes && decide (0 < ev.label) then
            (s.dom c, ev.loc, via.loc, via.gen) :: s.secretWrites else s.secretWrites
        word := if ev.kind.writes then upd s.word ev.loc ev.value else s.word
        dirty := if ev.kind.writes then (ev.loc, ev.value) :: s.dirty else s.dirty
        written := if ev.kind.writes then (c, ev.loc) :: s.written else s.written })
  | .send .. => s
  | .recv c m =>
      { s with answered := s.answered ++ [m], received := s.received ++ [(c, m)],
               prompted := if (c, m.qid) ∈ s.askedBy then s.prompted ++ [(c, m)] else s.prompted }
  | .grant c d cap _ =>
      { s with held := upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d (cap :: s.held d),
               sharedCells := cap.loc :: s.sharedCells }
  | .quarantine c via =>
      { s with
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined })
        held := upd s.held c ((s.held c).filter fun x => x ≠ via) }
  | .endCtx c => { s with ended := upd s.ended c true, held := upd s.held c [] }
  | .spawn c c' d =>
      { s with
        dom := upd s.dom c' d
        started := upd s.started c' true
        startDom := upd s.startDom c' d
        spawner := upd s.spawner c' (some c) }
  | .join .. => s
  | .switchDomain c d => { s with dom := upd s.dom c d }
  | .clockRead .. => s
  | .crypto c key nonce _ _ dur =>
      ({ s with
        noncesSeen := match nonce with
          | none => s.noncesSeen
          | some n => ((key.loc, key.gen), s.word n) :: s.noncesSeen
        keysUsed := (key.loc, key.gen) :: s.keysUsed
        keysOnce := match nonce with
          | none => (key.loc, key.gen) :: s.keysOnce
          | some _ => s.keysOnce })
  | .wrap .. => s
  | .lockAcquire c l rank =>
      { s with
        locks := upd s.locks l (some (c, rank))
        lockRank := upd s.lockRank l (some rank)
        acquiredAt := upd s.acquiredAt l (s.elapsed (s.dom c))
        acquiredDom := upd s.acquiredDom l (s.dom c)
        serving := upd s.serving l (s.serving l + 1)
        ticket := upd s.ticket c (upd (s.ticket c) l none) }
  | .lockWait c l =>
      { s with
        ticket := upd s.ticket c (upd (s.ticket c) l (some (s.nextTicket l)))
        nextTicket := upd s.nextTicket l (s.nextTicket l + 1) }
  | .lockRelease c l => { s with locks := upd s.locks l none }
  | .ask c qid => { s with asked := s.asked ++ [qid], askedBy := s.askedBy ++ [(c, qid)] }
  | .ctEq .. => s
  | .protect c via =>
      { s with held := upd s.held c ((s.held c).map fun cap =>
          if cap = via then { cap with write := false } else cap) }
  | .fence c _ => { s with bypass := s.bypass.map fun p => if p.1 = c then (p.1, p.2.1, p.2.2.1, true) else p }
  | .revoke c via =>
      { s with
        revoked := (via.loc, via.gen) :: s.revoked
        held := upd s.held c ((s.held c).filter fun x => x ≠ via)
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }) }
  | .erase c via =>
      let size : Nat := (s.cells via.loc).elim 1 fun cell => cell.size
      { s with
        bypass := (List.range size).map (fun k => (c, via.loc + k, s.word (via.loc + k), false)) ++ s.bypass
        word := fun l => if via.loc ≤ l ∧ l < via.loc + size then 0 else s.word l
        durable := fun l => if via.loc ≤ l ∧ l < via.loc + size then 0 else s.durable l
        dirty := s.dirty.filter fun p => !decide (via.loc ≤ p.1 ∧ p.1 < via.loc + size)
        written := s.written.filter fun p => !decide (via.loc ≤ p.2 ∧ p.2 < via.loc + size)
        secretWrites := s.secretWrites.filter fun p => !decide (via.loc ≤ p.2.1 ∧ p.2.1 < via.loc + size) }
  | .mark _ p => { s with marked := s.marked ++ [p] }
  | .require .. => s
  | .persist c via =>
      let size : Nat := (s.cells via.loc).elim 1 fun cell => cell.size
      { s with
        durable := fun l => if via.loc ≤ l ∧ l < via.loc + size then s.word l else s.durable l
        dirty := s.dirty.filter fun p => !decide (via.loc ≤ p.1 ∧ p.1 < via.loc + size) }
  | .crash =>
      { s with
        cells := fun l => (s.cells l).map fun cell => { cell with state := .freed }
        held := fun _ => []
        written := s.written.filter fun p => s.inDurable p.2
        secretWrites := s.secretWrites.filter fun w => s.inDurable w.2.1
        word := s.durable
        dirty := []
        locks := fun _ => none
        serving := s.nextTicket
        ticket := fun _ _ => none
        dom := s.startDom
        started := fun c => decide (c = 0)
        asked := []
        answered := []
        received := []
        prompted := []
        askedBy := []
        marked := []
        ended := fun _ => false
        spawner := fun _ => none
        forced := []
        sinceStart := [] }
  | .clause .. => s
  | .share _ d cap => { s with held := upd s.held d (cap :: s.held d), sharedCells := cap.loc :: s.sharedCells }
  | .fault l v =>
      { s with
        word := upd s.word l v
        durable := upd s.durable l v
        dirty := s.dirty.filter fun p => !decide (p.1 = l)
        written := if v = 0 then s.written.filter fun p => !decide (p.2 = l) else s.written }
  | .tick c dur => s.charge c dur
  | .touch .. => s
  | .spec .. => s
  | .noise .. => s
  | .writeBack l =>
      { s with durable := upd s.durable l (s.word l), dirty := s.dirty.filter fun p => !decide (p.1 = l) }
  | .glitch .. => s
  | .preempt c c' =>
      { s with ended := upd s.ended c' true, held := upd (upd s.held c (s.held c ++ s.held c')) c' [],
               sharedCells := (s.held c').map Cap.loc ++ s.sharedCells, forced := c' :: s.forced }
  | .allocFail .. => s

/-- A run is a list of steps. -/
abbrev Run := List Step

/-- The state after a run, applying its steps from the left. -/
def State.after (s : State) (steps : Run) : State := steps.foldl Step.apply s

/-- `P` holds at every step of the run, on the state before the step. -/
def AllSteps (init : State) (steps : Run) (P : State → Step → Prop) : Prop :=
  ∀ k st, steps[k]? = some st → P (init.after (steps.take k)) st

/-- Program order: same context, earlier index. -/
def Po (es : List Event) (i j : Nat) : Prop :=
  i < j ∧ ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ a.ctx = b.ctx

/-- Synchronises-with: a releasing write read by an acquiring read. -/
def Sw (es : List Event) (i j : Nat) : Prop :=
  ∃ w r, es[i]? = some w ∧ es[j]? = some r ∧ r.rf = some i ∧
    w.kind.writes = true ∧ w.order.releases = true ∧ r.order.acquires = true

/-- Happens-before: the transitive closure of program order and synchronises-with. -/
inductive HB (es : List Event) : Nat → Nat → Prop
  | po {i j} : Po es i j → HB es i j
  | sw {i j} : Sw es i j → HB es i j
  | trans {i j k} : HB es i j → HB es j k → HB es i k

/-- Two events of different contexts conflict on an address when one writes it. -/
def Conflict (a b : Event) : Prop :=
  a.loc = b.loc ∧ a.ctx ≠ b.ctx ∧ (a.kind.writes = true ∨ b.kind.writes = true)

/-- A data race: conflicting events, one non-atomic, unordered by happens-before. -/
def Race (es : List Event) (i j : Nat) : Prop :=
  ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ Conflict a b ∧
    (a.order.atomic = false ∨ b.order.atomic = false) ∧ ¬ HB es i j ∧ ¬ HB es j i

end Gabbro.Core.Ref
