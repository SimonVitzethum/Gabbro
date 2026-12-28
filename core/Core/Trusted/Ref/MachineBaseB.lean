module

public import Core.Trusted.Event
public import Core.Trusted.Instr
public import Core.Trusted.Ref.MachineBaseA


/- The reference machine `Ref` (PERFECT-MODEL §2.7): the one small vocabulary in which every guarantee is stated. It is
a TRACE semantics. A step records what
   happened and updates the state; it checks nothing. The guarantees are predicates over runs
   (`Core.Trusted.Properties`), so a run can violate them. The event
   vocabulary lives in `Event`, shared with the independent axiomatic base machine. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The state: `word` contents, `dom` per-context domain, `ticks` the steps clocks go by, `noncesSeen` used (key, nonce)
pairs, `keysUsed`/`keysOnce` used keys (base, generation), `marked` points reached, `durable` crash fallback contents,
`received` answers, `written` addresses since zeroing with writers. -/
structure State where
  cells : Loc → Option Cell
  word : Loc → Nat
  held : Ctx → List Cap
  dom : Ctx → Domain
  ended : Ctx → Bool
  events : List Event
  /-- The steps since the last crash that take time, each by its context, the domain it stood in and its duration. -/
  ticks : List (Ctx × Domain × Nat)
  /-- How often the machine crashed so far: the number of the start it is in. -/
  starts : Nat := 0
  noncesSeen : List ((Loc × Nat) × Nat)
  keysUsed : List (Loc × Nat)
  keysOnce : List (Loc × Nat)
  locks : Lock → Option (Ctx × Nat)
  asked : List Nat
  marked : List Nat
  durable : Loc → Nat
    /-- Values written to each word since its cell was last made durable or zeroed: a cache may
      write any of them back at any time, so a crash may fall back to any of them. -/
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
    /-- Secret writes (label above zero) not yet erased: writer domain, word, and cell base and
      generation; an erasure, a non-keeping creation, or a fault writing zero to the word removes them. -/
  secretWrites : List (Domain × Loc × Loc × Nat) := []
  written : List (Ctx × Loc)
  /-- The contexts that run: context 0 from the start, every other one from its spawn on. -/
  started : Ctx → Bool := fun c => decide (c = 0)
  /-- The architectural elapsed time of its holder's domain at each lock's last acquisition. -/
  acquiredAt : Lock → Nat := fun _ => 0
  /-- The domain of its holder when each lock was last acquired: the hold time is measured there. -/
  acquiredDom : Lock → Domain := fun _ => 0
    /-- The addresses of cells whose handle was ever shared or granted: more than one context or an
    outside party may access them (a host that granted a mapped region keeps reading it). Kept by
    address through later cells at the place and through a crash (`ReadableLocAt`). -/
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
    /-- What a load may see transiently past the context's own newer stores (speculative bypass):
    per update since first start (a crash flushes no core buffer): context, word, overwritten
    value, and whether a fence of the context followed it. -/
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
    /-- The durable region the text declares, if any: its word address and number of words. The
      cell at its address with its extent is the durable cell; creating it keeps contents (`State.keeps`). -/
  durRegion : Option (Nat × Nat) := none
    /-- The label of the memory shape so far: the union of the decision labels of every allocation
    and free so far (their `shape` fields; an outside allocation contributes its cell's label;
    hardware 0). An allocation's status register carries this label. -/
  shapeLab : Label := 0
  /-- The part of `shapeLab` the program's creations and frees left there: what the room in its pool depends on. A
      creation of an outside party takes no time of the program (`dur = 0`) and leaves nothing. -/
  poolLab : Label := 0
  /-- The architectural elapsed time per domain: the durations of ticks only. Speculative
      durations charge `ticks` (the clock and timeline) but no budget or hold limit. -/
  archElapsed : Domain → Nat := fun _ => 0
    /-- Device translation caches: per-context stale (base, generation, extent) translations left by a
    revocation, free or quarantine and by the context's own loss of a handle, until that context's flush.
    `StaleAllowed` says when a device still accesses through one (row 21). -/
  devCache : List (Ctx × Loc × Nat × Nat) := []
    /-- Device writes queued in the posted-write interconnect (no row 13), newest first; a drain makes one queued value
    at its word the contents and drops only the named entry — `drainDev` every queued write at its word, `drainDevTo`
    one occurrence, the oldest identical entry (posted writes of different devices land in any order; a drain may name
    any pending entry). A crash empties it. -/
  devPending : List (Ctx × Cap × Event) := []
    /-- Contexts that have held a handle so far, in first-appearance order: the holders a revocation,
    free or quarantine leaves a stale `devCache` entry for. Kept through a crash like `lockRank`. -/
  capCtxs : List Ctx := []
  /-- Words a fresh allocation (row 31) left free and nothing has since valued: read at top label. -/
  freshFree : List Loc := []
    /-- Foreign mappings the host made (row 25, `Step.aliasPage`): triples (virtual base, physical base, extent in
    words) under which one physical range answers at a second address. An access at a virtual address in such a triple
    (with virtual ≠ physical) is through the foreign mapping, and `memorySafeAt`/`TypedRun` refuse it as not
    handle-based. A crash clears the list, as it clears `devCache`. -/
  aliases : List (Loc × Loc × Nat) := []
  /-- The register file a transient run of A reads (`TChoice.regSample` and `TChoice.divStale`): for
    each context and number register, the value and label the control holds where the `spec` step
    stands (the `CStep.spec` step fills it from the controls; a plain reference step never reads it). -/
  regOf : Ctx → Reg → Nat × Nat := fun _ _ => (0, 0)

/-- The stale-translation entries ending the cell of `via` (of the given extent) leaves behind in `devCache`: one entry
    per context that has held a handle and still holds a handle of the same `(loc, gen)` before the ending step (the
    write right decides only whether a stale write is admissible, not whether the translation was cached). -/
def State.staleEntries (s : State) (via : Cap) (size : Nat) : List (Ctx × Loc × Nat × Nat) :=
  s.capCtxs.filterMap fun d => if (s.held d).any (fun x => x.loc == via.loc && x.gen == via.gen)
    then some (d, via.loc, via.gen, size) else none

/-- The handles of `d` once `c` passed it `cap`: a context of the program passes it to the front, an outside party
(never started) to the back, so what an outside party gives moves no handle the program picks by its place. -/
def State.given (s : State) (c d : Ctx) (cap : Cap) : List Cap :=
  if s.started c then cap :: s.held d else s.held d ++ [cap]

/-- The translation entry losing `cap` by `c` itself leaves in the device cache, whether `c` ends
the cell, grants the handle away, ends, or changes domain: the gate is held-any at the loss time
(held, not proven cached; the entry is the adversary's stale translation). -/
def State.loseEntries (s : State) (c : Ctx) (cap : Cap) : List (Ctx × Loc × Nat × Nat) :=
  match s.cells cap.loc with
  | some cell => if cap.gen = cell.gen ∧
      (s.held c).any (fun x => x.loc == cap.loc && x.gen == cap.gen) then
        [(c, cap.loc, cap.gen, cell.size)] else []
  | none => []

/-- The start state: no allocation, no event, every context running in its domain `dom c`, with the durable region `dur`
the text declares. -/
def State.empty (dom : Ctx → Domain) (dur : Option (Nat × Nat) := none) : State where
  cells := fun _ => none
  word := fun _ => 0
  held := fun _ => []
  dom := dom
  ended := fun _ => false
  events := []
  ticks := []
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
  poolLab := s.poolLab
  archElapsed := s.archElapsed
  ctl := ctl
  uarch := uarch
  freshFree := s.freshFree
  aliases := s.aliases
  regOf := s.regOf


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
    executability `exec`: the same owner, the same kind (and, for data, the same executability), and a label of the
    earlier cell that flows into `label`. So a key never becomes data, data never a key or code, and no other domain
    receives what one domain kept. -/
def Cell.keepsFor (cell : Cell) (owner : Domain) (label : Label) (kind : Kind) (exec : Bool) : Bool :=
  decide (Flows cell.label label) && decide (cell.owner = owner) && decide (cell.kind = kind) &&
    decide (kind = .data → cell.exec = exec)

/-- Context `c` creating the durable region exactly (`base`, `size`) keeps the contents it finds: without an earlier
cell of the run what an earlier start or the loader left there, else what the earlier cell passes on (`Cell.keepsFor`).
`CrashScoped` refuses every later creation that keeps nothing, so no start reads the region below its label. -/
def State.keeps (s : State) (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (exec : Bool) : Bool :=
  match s.durRegion, s.cells base with
  | some (b, n), some cell => decide (base = b) && decide (size = n) && cell.keepsFor (s.dom c) label kind exec
  | some (b, n), none => decide (base = b) && decide (size = n)
  | none, _ => false

/-- The duration a step charges to the domain of its context: only a tick charges, the duration of the instruction
    before it; the duration fields of other steps record the duration of their instruction. -/
def Step.dur : Step → Nat
  | .tick _ d _ => d
  | .spec _ _ _ _ _ _ d => d
  | _ => 0

/-- Enter the duration of a step, with its context and the domain it stands in, among the steps clocks go by. -/
def State.charge (s : State) (c : Ctx) (dur : Nat) : State := { s with ticks := s.ticks ++ [(c, s.dom c, dur)] }

/-- The steps the clock of context `c` goes by: those since the last crash, and in a time-partitioned domain only the
    steps of that domain. -/
def State.clockTicks (s : State) (isolated : Domain → Bool) (c : Ctx) : List (Ctx × Nat) :=
  (s.ticks.filter fun p => !isolated (s.dom c) || p.2.1 == s.dom c).map fun p => (p.1, p.2.2)

end Gabbro.Core.Ref
