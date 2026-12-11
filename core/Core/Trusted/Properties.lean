module

public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Decl
public import Core.Trusted.Decl.StepEffect

/-
  The guarantees over `Ref` runs (PERFECT-MODEL §2.7). Each is a predicate on a run, defined by what a
  single step may do in the state before it; `NI` and `TimeIsolation` compare runs. Nothing here mentions
  `Impl`, `Base` or `Den`.

  Modelled among the steps and events: constant-time comparison (`ctEq`), forced exits (`preempt`), and
  the value labels of writes (`Event.label`; the label of data in memory is the label of its cell, and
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

/-- Context `c` holds the handle `cap`, and it names the live allocation of its generation. -/
def Usable (s : State) (c : Ctx) (cap : Cap) : Prop :=
  cap ∈ s.held c ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.state = .live ∧ cap.gen = cell.gen

/-- Memory safety: every access is inside the extent of a live allocation, through a held handle of its
    generation (with a write right for a write); a new allocation overlaps only freed cells (a live or quarantined cell is never reused), and
    lies apart from the durable region or is exactly it (so the cell created again at a crash holds the contents
    of that one cell only). Persist and protect
    also need a usable handle, a free and an erase one with the write right, a cryptographic operation a usable
    handle of its key and of its nonce cell, a wrap a writable handle of a live cell that is not
    executable to wrap into, and a comparison needs two live cells of positive size. Handles come only from
    `alloc` and `grant`, so no address is made from a number. Executable memory holds code only (it is of kind data) and is
    never written; A runs only the instructions of its code, never memory, so no written data is executed. -/
def memorySafeAt (s : State) : Step → Prop
  | .alloc _ base size _ kind _ _ layout exec =>
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
        (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
        (∀ off ty w, layout off = some (ty, w) → off + w ≤ size) ∧ (exec = true → kind = .data) ∧
        ∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ size = n)
  | .access c via ev .. =>
      Usable s c via ∧ ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧
        (ev.kind.writes = true → via.write = true) ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
        (ev.kind.writes = true → cell.exec = false)
  | .free c via .. => Usable s c via ∧ via.write = true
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
  | _ => True

/-- Memory safety of a run: every step satisfies `memorySafeAt` in the state before it, the steps of outside
    parties and of the hardware included. An unconfined outside party may write any word, and a glitch of the
    registers may move any access; so a program with an outside party that its rows do not confine
    (`declare confined C`), or a program that accesses memory without reliable registers
    (`declare reliablecompute`), has runs that break this leg, and no checker that keeps the goal accepts it. -/
def MemorySafe (init : State) (steps : Run) : Prop := AllSteps init steps memorySafeAt

/-- The step is an access of memory. -/
def Step.isAccess : Step → Bool
  | .access .. => true
  | _ => false

/-- The extent `(base, size)` a step allocates, if it is an allocation. -/
def Step.allocExtent : Step → Option (Loc × Nat)
  | .alloc _ base size .. => some (base, size)
  | _ => none

/-- The step may change what a read of the word `l` sees: a write of `l`, a fault of `l`, an allocation
    covering `l`, an erasure of a cell starting at or below `l` (the cell's end is not consulted, so an
    erasure may block reads past its extent), or a crash. -/
def Step.blocksRead (l : Loc) : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes && decide (ev.loc = l)
  | .alloc _ base size .. => decide (base ≤ l) && decide (l < base + size)
  | .erase _ via => decide (via.loc ≤ l)
  | .fault l' _ => decide (l' = l)
  | .crash => true
  | _ => false

/-- The step is the hardware's: a crash, a fault of memory, noise or a write-back of the cache. `Step.ctx`
    files it under context `0`, but it is in no context's program order. -/
def Step.ofHw : Step → Bool
  | .crash => true
  | .fault .. => true
  | .noise .. => true
  | .writeBack .. => true
  | _ => false

/-- The index in the event list of the access at step `i`: the accesses before it. -/
def evIndex (run : Run) (i : Nat) : Nat := ((run.take i).filter Step.isAccess).length

/-- Step `i` synchronises with the later step `j` of the run: a lock released and then acquired with nothing
    of the lock between, a context spawned and its steps, a context ended and joined, a crash and every step
    before or after it, a
    question asked and an answer to it received by the asking context, a free and a later allocation that reuses the memory of the freed
    cell (the cell its last allocation at that base created), two waits for one lock (taking a ticket is an
    atomic read-modify-write of the lock's ticket counter, so the later wait reads the earlier one's ticket),
    a releasing write read by an acquiring read that sees it (nothing between them can change what the read
    sees), every step of a context and its forced exit after it (the exit waits for what the context did), and a
    forced exit and a join of the context it forced out, and a grant or share to a context and its later forced
    exit (the exit reads the handles the context holds, which the grant or share wrote; the giver may be an
    outside party, which nothing else orders with the exit). These are edges of B's happens-before, read on the steps; there are no release sequences, so
    this order is narrower than C11's and race freedom over it stronger. A grant or share of a handle and a
    marked point do not synchronise here: B's executions may order them (`handoff`), but its legs hold for
    executions without these edges too, so a context that receives a handle or requires a point orders itself
    after the giver by a lock, a releasing write or a join. -/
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
    (∃ c cap d b s a asz, run[i]? = some (.free c cap d) ∧ (run[j]?).bind Step.allocExtent = some (b, s) ∧ a < i ∧
      (run[a]?).bind Step.allocExtent = some (cap.loc, asz) ∧
      (∀ k, a < k → k < i → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (cap.loc, sz)) ∧
      b < cap.loc + asz ∧ cap.loc < b + s) ∨
    (∃ c c' l, run[i]? = some (.lockWait c l) ∧ run[j]? = some (.lockWait c' l)) ∨
    (∃ c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, run[i]? = some (.access c1 v1 e1 a1 d1) ∧
      run[j]? = some (.access c2 v2 e2 a2 d2) ∧ e1.kind.writes = true ∧ e1.order.releases = true ∧
      e2.order.acquires = true ∧ e2.rf = some (evIndex run i) ∧ e2.kind ≠ .write ∧ e1.loc = e2.loc ∧
      ∀ k, i < k → k < j → ∀ st, run[k]? = some st → st.blocksRead e2.loc = false) ∨
    (∃ c c' s, run[j]? = some (.preempt c c') ∧ run[i]? = some s ∧
      ((s.ctx = c' ∧ s.ofHw = false) ∨ (∃ c₁ h a, s = .grant c₁ c' h a) ∨ ∃ c₁ h, s = .share c₁ c' h) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash) ∨
    (∃ c c' c'', run[i]? = some (.preempt c c') ∧ run[j]? = some (.join c'' c') ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash))

/-- Happens-before on the steps of a run: program order (steps of one context in order, the hardware's steps
    in none) and synchronisation, closed under transitivity. -/
inductive StepHb (run : Run) : Nat → Nat → Prop
  | po {i j : Nat} {a b : Step} : i < j → run[i]? = some a → run[j]? = some b → a.ctx = b.ctx →
      a.ofHw = false → b.ofHw = false → StepHb run i j
  | sync {i j : Nat} : stepSync run i j → StepHb run i j
  | trans {i j k : Nat} : StepHb run i j → StepHb run j k → StepHb run i k

/-- The handle a step uses or passes on, if any. -/
def Step.capUsed : Step → Option Cap
  | .access _ via .. => some via
  | .free _ via _ => some via
  | .quarantine _ via => some via
  | .protect _ via => some via
  | .crypto _ key .. => some key
  | .wrap _ key _ => some key
  | .erase _ via => some via
  | .persist _ via => some via
  | .revoke _ via => some via
  | .grant _ _ cap _ => some cap
  | .share _ _ cap => some cap
  | _ => none

/-- The handle whose cell a step ends, if any. -/
def Step.capEnded : Step → Option Cap
  | .free _ via _ => some via
  | .quarantine _ via => some via
  | .revoke _ via => some via
  | _ => none

/-- A word a step reads from memory besides an access: a word a comparison compares, the nonce of a
    cryptographic operation. -/
def Step.ReadsMem : Step → Loc → Prop
  | .ctEq _ a b _, l => l = a.loc ∨ l = b.loc
  | .crypto _ _ (some n) .., l => l = n
  | _, _ => False

/-- A word a step writes to memory besides an access: the destination of a wrap. -/
def Step.WritesMem : Step → Loc → Prop
  | .wrap _ _ dest, l => l = dest
  | _, _ => False

/-- A race between steps `i` and `j`: two accesses of different contexts to one address, one of them a write
    and one not atomic, ordered by no happens-before; or a use of a cell and a later end of the same cell that
    does not happen after the use, so the end could overtake it; or a wrap into a cell and a later end of a cell
    at that place that does not happen after the wrap; or an access through a handle and an erasure of its cell
    that happen-before does not order, so the access may see or leave half-erased data; or a word a comparison,
    a nonce or a wrap touches (`ReadsMem`, `WritesMem`) and an access or another such step that writes it,
    ordered by no happens-before; or a comparison of a cell, or the nonce of a cryptographic operation, and a
    later end of that cell that does not happen after it; or such a step and an erasure of the cell it touches,
    ordered by no happens-before. -/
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
    ¬ StepHb run i j ∧ ¬ StepHb run j i)

/-- Race freedom over the steps of the run, with the synchronisations of `stepSync` only (no release
    sequences, so it is stronger than race freedom in the C11 sense): locks, spawns, joins, questions, crashes,
    reuse of freed memory and release-acquire accesses; and every end
    of a cell happens after every earlier use of it, a context ends only after every end of a cell it still
    holds, a context leaves its domain only after every erasure of a secret its domain wrote, and every erasure
    of a cell happens after every earlier write of a word it covers in the same start (through whichever cell
    the write went), so the erasure does not overtake the write it is to clear. -/
def RaceFree (init : State) (steps : Run) : Prop :=
  (∀ i j, ¬ StepRace init steps i j) ∧
  (∀ i f c cap e, steps[i]? = some (.endCtx c) → cap ∈ (init.after (steps.take i)).held c →
    (steps[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i → StepHb steps f i) ∧
  (∀ i c d' z cz e, steps[i]? = some (.switchDomain c d') → steps[z]? = some (.erase cz e) → z < i →
    (∃ l b g, ((init.after (steps.take i)).dom c, l, b, g) ∈ (init.after (steps.take z)).secretWrites ∧ e.loc ≤ l ∧
      l < e.loc + ((init.after (steps.take z)).cells e.loc).elim 1 Cell.size) →
    StepHb steps z i) ∧
  ∀ w z c v ev a d cz e, steps[w]? = some (.access c v ev a d) → ev.kind.writes = true →
    steps[z]? = some (.erase cz e) → w < z → e.loc ≤ ev.loc →
    ev.loc < e.loc + ((init.after (steps.take z)).cells e.loc).elim 1 Cell.size →
    (∀ k, w < k → k < z → steps[k]? ≠ some .crash) → StepHb steps w z

/-- No cell reaches an outside party above its clearance: a handle granted or shared to an outside party names
    a cell whose label the party may receive, that is no key (a key leaves only by `wrap`, whatever its
    label) and that fills its pages (the party reaches whole pages, `OnPages`, so a cell beside it on a page
    would be in its reach); no outside party is started as a context of the program; and a handle a context of
    the program grants to a context of the program goes to one that runs (started and not ended), so no grant parks a cell with a context that never
    ends and thereby escapes leak freedom; and no context forces out a context that runs a declared device
    (a program cannot stop its TPM or its IOMMU and take their keys and tables). -/
def outsideClearAt (decl : Decl) (hw : Hw) (s : State) : Step → Prop
  | .grant c d cap _ => (decl.outside d = true → Flows ((s.cells cap.loc).elim 0 Cell.label) (decl.clearance d) ∧
      (∀ cell, s.cells cap.loc = some cell → cell.kind ≠ .key) ∧
      ∀ cell, s.cells cap.loc = some cell → cap.loc % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0) ∧
      (decl.outside c = false → decl.outside d = false → s.started d = true ∧ s.ended d = false)
  | .share _ d cap => decl.outside d = true → Flows ((s.cells cap.loc).elim 0 Cell.label) (decl.clearance d) ∧
      (∀ cell, s.cells cap.loc = some cell → cell.kind ≠ .key) ∧
      ∀ cell, s.cells cap.loc = some cell → cap.loc % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0
  | .spawn _ c' _ => decl.outside c' = false
  | .preempt _ c' => decl.device c' = false
  | _ => True

/-- Outside clearance in a run: every step satisfies `outsideClearAt` in the state before it. -/
def OutsideCleared (decl : Decl) (hw : Hw) (init : State) (steps : Run) : Prop := AllSteps init steps (outsideClearAt decl hw)

/-- Faithful events: an access event belongs to the context that performs the step, and a read reports
    what it really reads. A read that names a write (`rf`) names an earlier write event to the same
    address and returns its value; a read that names none returns the current word. So no event can
    invent a value or a synchronisation that hides a race. -/
def faithfulAt (s : State) : Step → Prop
  | .access c _ ev _ _ =>
      ev.ctx = c ∧
      (∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧ w.loc = ev.loc ∧
        (ev.kind = .read → ev.value = w.value)) ∧
      (ev.rf = none → ev.kind = .read → ev.value = s.word ev.loc)
  | _ => True

/-- Faithful events in a run: every step satisfies `faithfulAt` in the state before it. -/
def Faithful (init : State) (steps : Run) : Prop := AllSteps init steps faithfulAt

/-- `a` is the newest answer to its question that context `c` received. -/
def NewestAnswer (s : State) (c : Ctx) (a : Msg) : Prop :=
  ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = a.qid)).getLast?).map Prod.snd = some a

/-- No effect (an access, a send, a grant) rests on an answer that a newer answer has replaced, or on an
    answer its own context did not receive. -/
def toctouFreeAt (s : State) : Step → Prop
  | .access c _ _ (some a) _ => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | .send c _ _ _ (some a) => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | .grant c _ _ (some a) => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | _ => True

/-- TOCTOU freedom of a run: every step satisfies `toctouFreeAt` in the state before it. -/
def ToctouFree (init : State) (steps : Run) : Prop := AllSteps init steps toctouFreeAt

/-- Leak freedom of linear resources: when a context ends it holds no handle to a live allocation a context of
    the program created (one that is started: an outside party is never started; memory the outside provided
    is the outside's to take back), so every such allocation was freed, quarantined or granted away. -/
def leakFreeAt (s : State) : Step → Prop
  | .endCtx c =>
      ∀ cap ∈ s.held c, ∀ cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
        s.started (s.creator cap.loc cap.gen) = true → cell.state ≠ .live
  | _ => True

/-- Leak freedom of a run: every step satisfies `leakFreeAt` in the state before it. -/
def LeakFree (init : State) (steps : Run) : Prop := AllSteps init steps leakFreeAt

/-- No data flows down explicitly: a send respects its channel label (the label of a declared release leaves
    out its payload, the result of a release function, and keeps its question and declared label), and a
    write stores no data of a higher label than the label of its cell. The labels the machine keeps follow data;
    what a branch decides up to its join is followed by `FlowsKept` over the code, and noninterference
    (`Secure`) compares whole runs. -/
def noDownFlowAt (s : State) : Step → Prop
  | .send _ m channel .. => Flows m.label channel
  | .access _ via ev _ _ => ev.kind.writes = true → Flows ev.label ((s.cells via.loc).elim 0 Cell.label)
  | _ => True

/-- No downward flow in a run: every step satisfies `noDownFlowAt`. -/
def NoDownFlow (init : State) (steps : Run) : Prop := AllSteps init steps noDownFlowAt

/-- Cryptographic hygiene: a key cell is not read or written as data, and a constant-time comparison reads
    no key cell (its bit would be an equality oracle on the key word); a key serves only its purpose; the
    algorithm is not chosen by an outside answer; a nonce value is never used twice with the same key; a key
    used without a nonce (a keyed hash is deterministic) serves no other step, so no released result is
    compared against another under that key; a key leaves only by `wrap`, and only into a data cell (a wrap into
    a nonce cell would make a nonce repeat on the hardware, which writes the wrapped key there); key and nonce
    cells have positive size. -/
def cryptoHygienicAt (s : State) : Step → Prop
  | .access _ via .. => ∀ cell, s.cells via.loc = some cell → cell.kind ≠ .key
  | .crypto _ key nonce purpose algoFrom _ =>
      (∃ cell, s.cells key.loc = some cell ∧ cell.kind = .key ∧ cell.purpose = purpose ∧ 0 < cell.size) ∧
        algoFrom = none ∧
      (∀ n, nonce = some n →
        (∃ cell, s.cells n = some cell ∧ cell.kind = .nonce ∧ 0 < cell.size) ∧ ((key.loc, key.gen), s.word n) ∉ s.noncesSeen) ∧
      (key.loc, key.gen) ∉ s.keysOnce ∧ (nonce = none → (key.loc, key.gen) ∉ s.keysUsed)
  | .wrap _ key dest => (∃ cell, s.cells key.loc = some cell ∧ cell.kind = .key ∧ 0 < cell.size) ∧
      ∃ dcell, s.cells dest = some dcell ∧ dcell.kind = .data
  | .ctEq _ a b _ => (∀ cell, s.cells a.loc = some cell → cell.kind ≠ .key) ∧
      (∀ cell, s.cells b.loc = some cell → cell.kind ≠ .key)
  | _ => True

/-- Cryptographic hygiene of a run: every step satisfies `cryptoHygienicAt` in the state before it, and no
    step reads back the destination word of an earlier wrap before a write to that word intervenes (the
    machines leave the destination's words as they are, where the hardware writes the wrapped key, so a
    read back would observe the divergence). -/
def CryptoHygienic (init : State) (steps : Run) : Prop :=
  AllSteps init steps cryptoHygienicAt ∧
  (∀ (i j : Nat) (dest : Loc) (ev : Event), steps[i]? = some (Step.wrap _ _ dest) → steps[j]? = some (Step.access _ _ ev _ _) →
    i < j → ev.loc = dest → ev.kind.writes = false →
    ∃ k w', i < k ∧ k < j ∧ steps[k]? = some (Step.access _ _ w' _ _) ∧ w'.kind.writes = true ∧ w'.loc = dest) ∧
  (∀ (i j : Nat) (dest : Loc) (a b : Cap), steps[i]? = some (Step.wrap _ _ dest) → steps[j]? = some (Step.ctEq _ a b _) →
    i < j → ((a.loc = dest ∧ b.loc ≠ dest) ∨ (b.loc = dest ∧ a.loc ≠ dest)) →
    ∃ k w', i < k ∧ k < j ∧ steps[k]? = some (Step.access _ _ w' _ _) ∧ w'.kind.writes = true ∧ w'.loc = dest)

/-- A run with no wrap step at all satisfies the two wrap-read conjuncts of `CryptoHygienic`. -/
theorem CryptoHygienic.wrapClauses_of_noWrap {init : State} {steps : Run}
    (h : ∀ (i : Nat) (c : Ctx) (key : Cap) (dest : Loc), steps[i]? ≠ some (Step.wrap c key dest)) :
    (∀ (i j : Nat) (dest : Loc) (ev : Event), steps[i]? = some (Step.wrap _ _ dest) →
      steps[j]? = some (Step.access _ _ ev _ _) → i < j → ev.loc = dest → ev.kind.writes = false →
      ∃ k w', i < k ∧ k < j ∧ steps[k]? = some (Step.access _ _ w' _ _) ∧ w'.kind.writes = true ∧
        w'.loc = dest) ∧
    (∀ (i j : Nat) (dest : Loc) (a b : Cap), steps[i]? = some (Step.wrap _ _ dest) →
      steps[j]? = some (Step.ctEq _ a b _) → i < j →
      ((a.loc = dest ∧ b.loc ≠ dest) ∨ (b.loc = dest ∧ a.loc ≠ dest)) →
      ∃ k w', i < k ∧ k < j ∧ steps[k]? = some (Step.access _ _ w' _ _) ∧ w'.kind.writes = true ∧
        w'.loc = dest) := by
  constructor
  · intro i j dest ev hi
    exact absurd hi (h i _ _ dest)
  · intro i j dest a b hi
    exact absurd hi (h i _ _ dest)

/-- Every entry of `written` for a word of a secret allocation of the domain comes from an outside party.
    Entries leave the list when the word is zeroed (by a creation covering it that does not keep its contents,
    by an erasure covering it, or by a fault writing zero to that word) or when a crash drops the entries
    outside the durable region, which zeroes nothing. What an outside party writes (a device by DMA, the host)
    is not a secret of the domain: the outside knows it. -/
def SecretsErased (outside : Ctx → Bool) (s : State) (d : Domain) : Prop :=
  ∀ b cell, s.cells b = some cell → cell.owner = d → 0 < cell.label →
    ∀ c l, (c, l) ∈ s.written → b ≤ l → l < b + cell.size → outside c = true

/-- Erasure: when a context leaves its domain, the domain's secret allocations are erased, and every secret
    its domain wrote was erased through the cell it was written to. -/
def erasureAt (outside : Ctx → Bool) (s : State) : Step → Prop
  | .switchDomain c _ => SecretsErased outside s (s.dom c) ∧ ∀ w ∈ s.secretWrites, w.1 ≠ s.dom c
  | _ => True

/-- Erasure in a run: every step satisfies `erasureAt` in the state before it. -/
def Erasure (outside : Ctx → Bool) (init : State) (steps : Run) : Prop := AllSteps init steps (erasureAt outside)

/-- Confinement: a grant or a share passes only a handle that the giving context can use, and a spawn starts
    only a context not started in this start (a crash leaves only context `0` started, so every other context
    is spawned once per start), and a context forces out only a context it spawned in this start. -/
def confinementAt (s : State) : Step → Prop
  | .grant c _ cap _ => Usable s c cap
  | .share c _ cap => Usable s c cap
  | .spawn _ c' _ => s.started c' = false
  | .preempt c c' => s.spawner c' = some c
  | _ => True

/-- Confinement in a run: every step satisfies `confinementAt` in the state before it. -/
def Confinement (init : State) (steps : Run) : Prop := AllSteps init steps confinementAt

/-- The clock readings of the contexts of domain `d` along a run from `s`. -/
def obsOf (d : Domain) : State → Run → List Nat
  | _, [] => []
  | s, st :: rest =>
      (match st with
        | .clockRead c o => if s.dom c = d then [o] else []
        | _ => []) ++ obsOf d (st.apply s) rest

/-- The durations of the steps performed by contexts of domain `d` along a run from `s`. -/
def durOf (d : Domain) : State → Run → List Nat
  | _, [] => []
  | s, st :: rest => (if s.dom st.ctx = d then [st.dur] else []) ++ durOf d (st.apply s) rest

/-- Time isolation, two-run form: in an isolated domain, the clock readings are a function of the
    domain's own step durations; no other domain's timing is visible. A textbook form for the proofs, not a leg
    of the goal (which states timing through `Secure` and the shared timing cells). -/
def TimeIsolation (isolated : Domain → Prop) (runs : State × Run → Prop) : Prop :=
  ∀ a b, runs a → runs b → ∀ d, isolated d → durOf d a.1 a.2 = durOf d b.1 b.2 →
    obsOf d a.1 a.2 = obsOf d b.1 b.2

/-- Budgets: no domain spends more than its budget between two crashes (a crash restarts the machine, so
    each start has the whole budget): in every stretch of the run without a crash the elapsed time of the
    domain grows by at most the budget. -/
def BudgetsMet (budget : Domain → Option Nat) (init : State) (steps : Run) : Prop :=
  ∀ d b, budget d = some b → ∀ j k, j ≤ k → (∀ m, j ≤ m → m < k → steps[m]? ≠ some .crash) →
      (init.after (steps.take k)).elapsed d - (init.after (steps.take j)).elapsed d ≤ b

/-- The public inputs of a run. -/
def lowInputs (steps : Run) : List Nat :=
  steps.filterMap fun
    | .recv _ m => if m.label = 0 then some m.payload else none
    | _ => none

/-- The public outputs of a run; a declared release is not an output. -/
def lowOutputs (steps : Run) : List Nat :=
  steps.filterMap fun
    | .send _ m channel released _ => if channel = 0 ∧ released = false then some m.payload else none
    | _ => none

/-- Progress-insensitive noninterference over a set of runs of one program: runs with the same public
    inputs have prefix-comparable public outputs. A textbook form for the proofs, not a leg of the goal (which
    states noninterference as `Secure`). -/
def NI (runs : Run → Prop) : Prop :=
  ∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
    lowOutputs r₁ <+: lowOutputs r₂ ∨ lowOutputs r₂ <+: lowOutputs r₁

/-- A declared clause holds at the point it is reached. -/
def clausesHoldAt (_ : State) : Step → Prop
  | .clause _ holds => holds = true
  | _ => True

/-- Declared clauses hold in a run: every step satisfies `clausesHoldAt` in the state before it. -/
def ClausesHold (init : State) (steps : Run) : Prop := AllSteps init steps clausesHoldAt

/-- Declared bounds are met after every step, measured from the state: the live allocations of a domain
    never take more words than its declared memory limit; a held lock has not been held longer than its
    declared hold limit, measured in the domain it was acquired in, which is its holder's domain: a context
    that holds a lock with a hold limit does not switch domain (else the time it holds the lock in another
    domain would count nowhere). Nothing is reported by the machine. -/
def boundsMetAt (decl : Decl) (s : State) (r : Step) : Prop :=
  (∀ d lim, decl.memLimit d = some lim → LiveWithin (r.apply s) d lim) ∧
  (∀ l lim c rank, decl.holdLimit l = some lim → (r.apply s).locks l = some (c, rank) →
    (r.apply s).elapsed ((r.apply s).dom c) - (r.apply s).acquiredAt l ≤ lim ∧
      (r.apply s).elapsed ((r.apply s).acquiredDom l) - (r.apply s).acquiredAt l ≤ lim) ∧
  ∀ c d, r = .switchDomain c d → ∀ l lim rank, decl.holdLimit l = some lim → s.locks l ≠ some (c, rank)

/-- Declared bounds are met in a run: every step satisfies `boundsMetAt` in the state before it. -/
def BoundsMet (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (boundsMetAt decl)

/-- No conjunct is decoration: every property is violated by some run, and one non-empty run satisfies
    all trace guarantees together. -/
def RefNonEmptyStatement : Prop :=
  (∃ init steps, ¬ MemorySafe init steps) ∧
  (∃ init steps, ¬ RaceFree init steps) ∧
  (∃ init steps, ¬ ToctouFree init steps) ∧
  (∃ init steps, ¬ LeakFree init steps) ∧
  (∃ init steps, ¬ NoDownFlow init steps) ∧
  (∃ init steps, ¬ CryptoHygienic init steps) ∧
  (∃ init steps, ¬ Erasure (fun _ => false) init steps) ∧
  (∃ init steps, ¬ Confinement init steps) ∧
  (∃ isolated runs, ¬ TimeIsolation isolated runs) ∧
  (∃ budget init steps, ¬ BudgetsMet budget init steps) ∧
  (∃ runs, ¬ NI runs) ∧
  (∃ init steps, ¬ ClausesHold init steps) ∧
  (∃ decl init steps, ¬ BoundsMet decl init steps) ∧
  (∃ init steps, ¬ Faithful init steps) ∧
  (∃ decl dom dur steps, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ ClausesHold (State.empty dom dur) steps ∧
    BoundsMet decl (State.empty dom dur) steps ∧ Faithful (State.empty dom dur) steps)

end Gabbro.Core.Ref
