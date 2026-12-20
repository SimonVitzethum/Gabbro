module

public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Decl
public import Core.Trusted.Decl.StepEffect

/- The guarantees over `Ref` runs (PERFECT-MODEL §2.7). Each is a predicate on a run, defined by what a single step may
do in the state before it; `NI` and
   `TimeIsolation` compare runs. Nothing here mentions `Impl`, `Base` or `Den`. Modelled among the steps and events:
   constant-time comparison (`ctEq`), forced exits
   (`preempt`), and the value labels of writes (`Event.label`; the label of data in memory is the label of its cell, and
   `NI` carries the end-to-end claim). -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The context that performs a step. -/
def Step.ctx : Step → Ctx
  | .alloc c .. => c
  | .free c .. => c
  | .access c .. => c
  | .send c .. => c
  | .recv c .. => c
  | .grant c .. => c
  | .quarantine c .. => c
  | .endCtx c => c
  | .spawn c .. => c
  | .join c .. => c
  | .switchDomain c .. => c
  | .clockRead c .. => c
  | .crypto c .. => c
  | .wrap c .. => c
  | .lockAcquire c .. => c
  | .lockRelease c .. => c
  | .ask c .. => c
  | .ctEq c .. => c
  | .protect c .. => c
  | .fence c .. => c
  | .revoke c .. => c
  | .erase c .. => c
  | .mark c .. => c
  | .require c .. => c
  | .persist c .. => c
  | .crash => 0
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
  | .devWrite c .. => c
  | .drainDev .. => 0
  | .flushDev c .. => c

/-- Context `c` holds the handle `cap`, and it names the live allocation of its generation. -/
def Usable (s : State) (c : Ctx) (cap : Cap) : Prop :=
  cap ∈ s.held c ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.state = .live ∧ cap.gen = cell.gen

/-- Memory safety: every access is inside the extent of a live allocation, at a slot its
    layout declares whose width ends inside the cell, through a held handle of its
    generation (with a write right for a write) and to an address inside the 64-bit
    address word; every layout slot has positive width, every new allocation has
    positive size, ends inside the address word, overlaps only freed cells (a live or
    quarantined cell is never reused) and lies apart from the durable region or is
    exactly it (so the cell created again at a crash holds the contents of that one
    cell only). Persist and protect also need a usable handle, a free one with the write
    right or by the cell's creator, an erase one with the write right, a cryptographic
    operation a usable handle of its key and of
    its nonce cell, a wrap a writable handle of a live cell that is not executable to
    wrap into, and a comparison needs two live cells of positive size. A grant or share
    passes only a usable handle; a spawn's once-per-start confinement is `Confinement`'s
    conjunct beside this one. Executable memory holds code only (it is of kind data)
    and is never written; A runs only the instructions of its code, never memory, so no
    written data is executed. A queued device write (`devWrite`) is checked exactly as a writing
    access, and its drain exactly as the visibility of that write: the pending entry's handle must
    still name the live cell of its generation, in extent, layout, width end and non-executability,
    so a device write through a cached translation after the cell ended (or a drain of one queued
    before the end)     breaks memory safety on the incoherent path exactly as on the coherent one. On a run
    from an admissible start the creator field names the allocating context of every live
    cell (`creator_live` in the proofs), so its default `0` at unallocated generations
    never satisfies the free clause for a live cell. -/
def memorySafeAt (s : State) : Step → Prop
  | .alloc _ base size _ kind _ _ layout exec _ =>
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
        (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ (exec = true → kind = .data) ∧
        0 < size ∧ base + size ≤ 2 ^ 64 ∧ LayoutOk size layout ∧
        ∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ size = n)
  | .access c via ev .. =>
      Usable s c via ∧ ev.loc < 2 ^ 64 ∧ ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc +
        cell.size ∧
        (ev.kind.writes = true → via.write = true) ∧ cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
        (ev.kind.writes = true → cell.exec = false) ∧ ev.loc - via.loc + ev.width ≤ cell.size
  | .free c via .. => Usable s c via ∧ (via.write = true ∨ s.creator via.loc via.gen = c)
  | .quarantine c via => Usable s c via
  | .crypto c key nonce .. => Usable s c key ∧ ∀ n, nonce = some n → ∃ ncap, Usable s c ncap ∧ ncap.loc = n
  | .wrap c key dest => Usable s c key ∧ ∃ cell, s.cells dest = some cell ∧ cell.state = .live ∧ 0 < cell.size ∧
      cell.exec = false ∧ ∃ dcap, Usable s c dcap ∧ dcap.loc = dest ∧ dcap.write = true
  | .erase c via => Usable s c via ∧ via.write = true
  | .persist c via => Usable s c via
  | .revoke c via => Usable s c via
  | .protect c via => Usable s c via
  | .ctEq c a b _ => Usable s c a ∧ Usable s c b ∧ (∃ cell, s.cells a.loc = some cell ∧ 0 < cell.size) ∧
      ∃ cell, s.cells b.loc = some cell ∧ 0 < cell.size
  | .grant c _ cap _ _ => Usable s c cap
  | .share c _ cap _ => Usable s c cap
  | .drainDev l => ∃ c via ev, s.devPending.find? (fun p => p.2.2.loc = l) = some (c, via, ev) ∧ ev.loc = l ∧
      Usable s c via ∧ via.write = true ∧
      ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧ cell.exec = false ∧
        ev.loc - via.loc + ev.width ≤ cell.size
  | .devWrite c via ev =>
      ev.kind = .write ∧ Usable s c via ∧ ev.loc < 2 ^ 64 ∧ ∃ cell, s.cells via.loc = some cell ∧
        via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧ via.write = true ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧ cell.exec = false ∧
        ev.loc - via.loc + ev.width ≤ cell.size
  | _ => True

/-- Memory safety of a run: every step satisfies `memorySafeAt` in the state before it, the steps of outside parties and
of the hardware included. -/
def MemorySafe (init : State) (steps : Run) : Prop := AllSteps init steps memorySafeAt

/-- The step is an access of memory. -/
def Step.isAccess : Step → Bool
  | .access .. => true
  | _ => false

/-- The step records an event in the state: an access, or a device write, or a drain (which
    records the drained device write, where one waits). -/
def Step.isEvent : Step → Bool
  | .access .. => true
  | .devWrite .. => true
  | .drainDev .. => true
  | _ => false

/-- The extent `(base, size)` a step allocates, if it is an allocation. -/
def Step.allocExtent : Step → Option (Loc × Nat)
  | .alloc _ base size .. => some (base, size)
  | _ => none

/-- The step may change what a read of the word `l` sees: a write of `l`, a fault of `l`, an allocation covering `l`, an
erasure of a cell starting at or below `l`
    (its end is not consulted, so it may block reads past its extent), a drain of `l` (it makes the
    pending device write of `l` the visible word), or a crash. -/
def Step.blocksRead (l : Loc) : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes && decide (ev.loc = l)
  | .alloc _ base size .. => decide (base ≤ l) && decide (l < base + size)
  | .erase _ via => decide (via.loc ≤ l)
  | .fault l' _ => decide (l' = l)
  | .drainDev l' => decide (l' = l)
  | .crash => true
  | _ => false

/-- The step is the hardware's: a crash, a fault of memory, noise or a write-back of the cache. `Step.ctx` files it
under context `0`, but it is in no context's
    program order. -/
def Step.ofHw : Step → Bool
  | .crash => true
  | .fault .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .drainDev .. => true
  | _ => false

/-- The index in the event list of the event-recording step at step `i`: the recorded events
    before it. The count includes every `drainDev` step, also one with nothing queued, which
    records no event; so the count is the event-list index of an access or device write (and of its
    drain) only in a memory-safe run, where a drain requires a queued entry
    (`memorySafeAt .drainDev`). Outside such a run the count can point past the event list. -/
def evIndex (run : Run) (i : Nat) : Nat := ((run.take i).filter Step.isEvent).length

/-- Step `i` synchronises with the later step `j` of the run: a lock released and then acquired with nothing of the lock
between, a context spawned and its steps, a
    context ended and joined, a crash and every step before or after it, a question asked and an answer to it received
    by the asking context, a free and a later
    allocation that reuses the memory of the freed cell (the cell its last allocation at that base created), two waits
    for one lock (taking a ticket is an atomic
    read-modify-write of the lock's ticket counter, so the later wait reads the earlier one's ticket), a releasing write
    read by an acquiring read that sees it
    (nothing between them can change what the read sees; B's edge has no blocker and no non-write condition, see `Sw`
    there: the orders differ on abstract executions
    and agree on readings, where the newest update is visible), every step of a context and its forced exit after it
    (the exit waits for what the context did), and a
    forced exit and a join of the context it forced out, and a grant or share to a context and its later forced exit
    (the exit reads the handles the context holds,
    which the grant or share wrote; the giver may be an outside party, which nothing else orders with the exit). These
    are edges of B's happens-before, read on the
    steps; there are no release sequences, so this order is narrower than C11's and race freedom over it stronger. A
    grant or share of a handle and a marked point do
    not synchronise here: B's executions may order them (`handoff`), but its legs hold for executions without these
    edges too, so a context that receives a handle or
     requires a point orders itself after the giver by a lock, a releasing write or a join. An access, device write,
     grant or share of an outside party through a handle and a later revoke of the same handle (same location
     and generation, no crash between) also synchronise: under row `21` (`iommuFlush`) a revoke is finished only
     once every earlier outside access through that mapping has completed. The edge reaches only as far as that
     ordering: only a revoke (not a free/quarantine), only the same generation, only before the revoke, and
     only for an outside party — a spawned context's access stays unordered unless synchronised. Without
     row `21` a device keeps writing through its stale translation cache after the revoke, so no edge is
     claimed for it here. B carries the same edge (`Sw` there). A queued device write and the drain that
      completes it also synchronise (the newest queued write at the drained word, no other drain of
      that word and no crash between): the drain is the completion of the write, so a program that
      is ordered after the write is ordered after its visibility. B carries this edge in `Sw`. -/
def stepSync (run : Run) (i j : Nat) : Prop :=
  i < j ∧
  ((∃ c c' l r, run[i]? = some (.lockRelease c l) ∧ run[j]? = some (.lockAcquire c' l r) ∧
      ∀ k, i < k → k < j → ∀ c'' r', run[k]? ≠ some (.lockRelease c'' l) ∧ run[k]? ≠ some (.lockAcquire c'' l r')) ∨
    (∃ c c' d s, run[i]? = some (.spawn c c' d) ∧ run[j]? = some s ∧ s.ctx = c') ∨
    (∃ c c', run[i]? = some (.endCtx c') ∧ run[j]? = some (.join c c') ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    ((∃ s, run[i]? = some s) ∧ run[j]? = some .crash) ∨
    (run[i]? = some .crash ∧ ∃ s, run[j]? = some s) ∨
    (∃ c q m, run[i]? = some (.ask c q) ∧ run[j]? = some (.recv c m) ∧ m.qid = q) ∨
    (∃ c cap d shp b s a asz, run[i]? = some (.free c cap d shp) ∧
      (run[j]?).bind Step.allocExtent = some (b, s) ∧ a < i ∧
      (run[a]?).bind Step.allocExtent = some (cap.loc, asz) ∧
      (∀ k, a < k → k < i → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (cap.loc, sz)) ∧
      b < cap.loc + asz ∧ cap.loc < b + s) ∨
    (∃ c c' l, run[i]? = some (.lockWait c l) ∧ run[j]? = some (.lockWait c' l)) ∨
    (∃ c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, run[i]? = some (.access c1 v1 e1 a1 d1) ∧
      run[j]? = some (.access c2 v2 e2 a2 d2) ∧ e1.kind.writes = true ∧ e1.order.releases = true ∧
      e2.order.acquires = true ∧ e2.rf = some (evIndex run i) ∧ e2.kind ≠ .write ∧ e1.loc = e2.loc ∧
      ∀ k, i < k → k < j → ∀ st, run[k]? = some st → st.blocksRead e2.loc = false) ∨
    (∃ c c' s, run[j]? = some (.preempt c c') ∧ run[i]? = some s ∧
      ((s.ctx = c' ∧ s.ofHw = false) ∨ (∃ c₁ h a shp, s = .grant c₁ c' h a shp) ∨ ∃ c₁ h shp,
        s = .share c₁ c' h shp) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    (∃ c c' c'', run[i]? = some (.preempt c c') ∧ run[j]? = some (.join c'' c') ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    (∃ c v e a d c' h, run[i]? = some (.access c v e a d) ∧ run[j]? = some (.revoke c' h) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    (∃ c v e c' h, run[i]? = some (.devWrite c v e) ∧ run[j]? = some (.revoke c' h) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    (∃ c v dd a shp c' h, run[i]? = some (.grant c dd v a shp) ∧ run[j]? = some (.revoke c' h) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    (∃ c v dd shp c' h, run[i]? = some (.share c dd v shp) ∧ run[j]? = some (.revoke c' h) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    (∃ c v e l, run[i]? = some (.devWrite c v e) ∧ run[j]? = some (.drainDev l) ∧ e.loc = l ∧
      (∀ k, i < k → k < j → ∀ c' v' e', run[k]? = some (.devWrite c' v' e') → e'.loc ≠ l) ∧
      (∀ k, i < k → k < j → run[k]? ≠ some (.drainDev l)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash))

/-- Happens-before on the steps of a run: program order (steps of one context in order, the hardware's steps in none)
and synchronisation, closed under transitivity. -/
inductive StepHb (run : Run) : Nat → Nat → Prop
  | po {i j : Nat} {a b : Step} : i < j → run[i]? = some a → run[j]? = some b → a.ctx = b.ctx →
      a.ofHw = false → b.ofHw = false → StepHb run i j
  | sync {i j : Nat} : stepSync run i j → StepHb run i j
  | trans {i j k : Nat} : StepHb run i j → StepHb run j k → StepHb run i k

/-- The handle a step uses or passes on, if any. -/
def Step.capUsed : Step → Option Cap
  | .access _ via .. => some via
  | .free _ via _ _ => some via
  | .quarantine _ via => some via
  | .protect _ via => some via
  | .crypto _ key .. => some key
  | .wrap _ key _ => some key
  | .erase _ via => some via
  | .persist _ via => some via
  | .revoke _ via => some via
  | .grant _ _ cap _ _ => some cap
  | .share _ _ cap _ => some cap
  | .devWrite _ via _ => some via
  | _ => none

/-- The handle whose cell a step ends, if any. -/
def Step.capEnded : Step → Option Cap
  | .free _ via _ _ => some via
  | .quarantine _ via => some via
  | .revoke _ via => some via
  | _ => none

/-- A word a step reads from memory besides an access: a word a comparison compares, the nonce of a cryptographic
operation. A persist reads its whole cell, which
    has no single location here; its unordered durable outcomes are `CrashImages`' claim, so it is not a `ReadsMem`
    word. -/
def Step.ReadsMem : Step → Loc → Prop
  | .ctEq _ a b _, l => l = a.loc ∨ l = b.loc
  | .crypto _ _ (some n) .., l => l = n
  | _, _ => False

/-- A word a step writes to memory besides an access: the destination of a wrap. -/
def Step.WritesMem : Step → Loc → Prop
  | .wrap _ _ dest, l => l = dest
  | _, _ => False

/-- A race between steps `i` and `j`: two accesses of different contexts to one address, one of them a write and one not
atomic, ordered by no happens-before; or a
    use of a cell and a later end of the same cell that does not happen after the use; or a wrap into a cell and a later
    end unordered; or an access through a handle
    and an erasure of its cell unordered; or a word a comparison, nonce or wrap touches and a write of it
    unordered; or
    a comparison or nonce and a later end of its
    cell unordered; or such a step and an erasure of the cell it touches unordered; or an access
    and the drain that makes a device write of another context visible at its word unordered (the
    drain is the visibility point of the queued write; the write itself synchronises with its
    drain, `stepSync`), a device write and an erasure of its cell unordered, or a drain and an
    erasure covering the drained word unordered. -/
def StepRace (init : State) (run : Run) (i j : Nat) : Prop :=
  (∃ c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, run[i]? = some (.access c1 v1 e1 a1 d1) ∧
    run[j]? = some (.access c2 v2 e2 a2 d2) ∧ Conflict e1 e2 ∧
    (e1.order.atomic = false ∨ e2.order.atomic = false) ∧ ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ u e, (run[i]?).bind Step.capUsed = some u ∧ (run[j]?).bind Step.capEnded = some e ∧ u.loc = e.loc ∧
    u.gen = e.gen ∧ i < j ∧ ¬ StepHb run i j) ∨
  (∃ c key dest e, run[i]? = some (.wrap c key dest) ∧ (run[j]?).bind Step.capEnded = some e ∧ e.loc = dest ∧
    i < j ∧ ¬ StepHb run i j) ∨
  (∃ c v ev a d c' e, run[i]? = some (.access c v ev a d) ∧ run[j]? = some (.erase c' e) ∧
    e.loc = v.loc ∧ e.gen = v.gen ∧ ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ ri l c2 v2 e2 a2 d2, run[i]? = some ri ∧ (ri.ReadsMem l ∨ ri.WritesMem l) ∧
    run[j]? = some (.access c2 v2 e2 a2 d2) ∧ e2.loc = l ∧ (e2.kind.writes = true ∨ ri.WritesMem l) ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ ri rj l, run[i]? = some ri ∧ run[j]? = some rj ∧ ri.WritesMem l ∧ (rj.ReadsMem l ∨ rj.WritesMem l) ∧ i ≠ j ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ c a b d e, run[i]? = some (.ctEq c a b d) ∧ (run[j]?).bind Step.capEnded = some e ∧
    ((e.loc = a.loc ∧ e.gen = a.gen) ∨ (e.loc = b.loc ∧ e.gen = b.gen)) ∧ i < j ∧ ¬ StepHb run i j) ∨
  (∃ c key n p al d e, run[i]? = some (.crypto c key (some n) p al d) ∧ (run[j]?).bind Step.capEnded = some e ∧
    e.loc = n ∧ i < j ∧ ¬ StepHb run i j) ∨
  (∃ ri l c' e, run[i]? = some ri ∧ (ri.ReadsMem l ∨ ri.WritesMem l) ∧ run[j]? = some (.erase c' e) ∧
    e.loc ≤ l ∧ l < e.loc + ((init.after (run.take j)).cells e.loc).elim 1 Cell.size ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ c v ev a d l cw vw ew, run[i]? = some (.access c v ev a d) ∧ run[j]? = some (.drainDev l) ∧ ev.loc = l ∧
    cw ≠ c ∧ (init.after (run.take j)).devPending.find? (fun p => p.2.2.loc = l) = some (cw, vw, ew) ∧ ew.loc = l ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ l cw vw ew c v ev a d, run[i]? = some (.drainDev l) ∧ run[j]? = some (.access c v ev a d) ∧ ev.loc = l ∧
    cw ≠ c ∧ (init.after (run.take i)).devPending.find? (fun p => p.2.2.loc = l) = some (cw, vw, ew) ∧ ew.loc = l ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ c v ev c' e, run[i]? = some (.devWrite c v ev) ∧ run[j]? = some (.erase c' e) ∧
    e.loc = v.loc ∧ e.gen = v.gen ∧ ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ l cw vw ew c' e, run[i]? = some (.drainDev l) ∧ run[j]? = some (.erase c' e) ∧
    (init.after (run.take i)).devPending.find? (fun p => p.2.2.loc = l) = some (cw, vw, ew) ∧ ew.loc = l ∧ e.loc ≤ l ∧
    l < e.loc + ((init.after (run.take j)).cells e.loc).elim 1 Cell.size ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i)

/-- Race freedom over the steps of the run, with the synchronisations of `stepSync` only (no release sequences, so it is
stronger than race freedom in the C11
    sense): locks, spawns, joins, questions, crashes, reuse of freed memory and release-acquire accesses; and every end
    of a cell happens after every earlier use of
    it, a context ends only after every end of a cell it still holds, a context leaves its domain only after every
    erasure of a secret its domain wrote, every
    erasure happens after every earlier write of a word it covers in the same start, and a context leaves its domain
    only after every end of a cell it still holds (as at its end). -/
def RaceFree (init : State) (steps : Run) : Prop :=
  (∀ i j, ¬ StepRace init steps i j) ∧
  (∀ i f c cap e, steps[i]? = some (.endCtx c) → cap ∈ (init.after (steps.take i)).held c →
    (steps[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i → StepHb steps f i) ∧
  (∀ i c d' z cz e, steps[i]? = some (.switchDomain c d') → steps[z]? = some (.erase cz e) → z < i →
    (∃ l b g, ((init.after (steps.take i)).dom c, l, b, g) ∈ (init.after (steps.take z)).secretWrites ∧ e.loc ≤ l ∧
      l < e.loc + ((init.after (steps.take z)).cells e.loc).elim 1 Cell.size) →
    StepHb steps z i) ∧
  (∀ w z c v ev a d cz e, steps[w]? = some (.access c v ev a d) → ev.kind.writes = true →
    steps[z]? = some (.erase cz e) → w < z → e.loc ≤ ev.loc →
    ev.loc < e.loc + ((init.after (steps.take z)).cells e.loc).elim 1 Cell.size →
    (∀ k, w < k → k < z → steps[k]? ≠ some .crash) → StepHb steps w z) ∧
  ∀ i f c d' cap e, steps[i]? = some (.switchDomain c d') → cap ∈ (init.after (steps.take i)).held c →
    (steps[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i → StepHb steps f i

end Gabbro.Core.Ref
