module

public import Core.Trusted.Properties

/- Further guarantees of the reference machine: lock discipline, answer provenance, constant-time comparison, order
obligations and crash consistency. Each is a
   predicate on a single step in the state before it (`…At`) lifted to a run with `AllSteps`, exactly like the
   guarantees in `Properties`. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every entry of `written` for a word of a secret allocation of the domain comes from an outside party. Entries leave
the list when the word is zeroed (by a
    creation covering it that does not keep its contents, by an erasure covering it, or by a fault writing zero to that
    word) or when a crash drops the entries
    outside the durable region, which zeroes nothing. What an outside party writes (a device by DMA, the host) is not a
    secret of the domain: the outside knows it. -/
def SecretsErased (outside : Ctx → Bool) (s : State) (d : Domain) : Prop :=
  ∀ b cell, s.cells b = some cell → cell.owner = d → 0 < cell.label →
    ∀ c l, (c, l) ∈ s.written → b ≤ l → l < b + cell.size → outside c = true

/-- Erasure: when a context leaves its domain, the domain's secret allocations are erased, and every secret its domain
wrote was erased through the cell it was
    written to. -/
def erasureAt (outside : Ctx → Bool) (s : State) : Step → Prop
  | .switchDomain c _ => SecretsErased outside s (s.dom c) ∧ ∀ w ∈ s.secretWrites, w.1 ≠ s.dom c
  | _ => True

/-- Erasure in a run: every step satisfies `erasureAt` in the state before it. -/
def Erasure (outside : Ctx → Bool) (init : State) (steps : Run) : Prop := AllSteps init steps (erasureAt outside)

/-- Confinement: a grant or a share passes only a handle that the giving context can use, a spawn starts only a context
not started in this start (a crash leaves
    only context `0` started), a context forces out only a context it spawned in this start, and a context joins only a
    context that has ended (by its own end or a
    forced exit, both setting `ended`). -/
def confinementAt (s : State) : Step → Prop
  | .grant c _ cap _ _ => Usable s c cap
  | .share c _ cap _ => Usable s c cap
  | .spawn _ c' _ => s.started c' = false
  | .preempt c c' => s.spawner c' = some c
  | .join _ c' => s.ended c' = true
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

/-- The durations of the steps performed by contexts of domain `d` along a run from `s`; the hardware's own steps are in
no context's program order and contribute no duration to any domain. -/
def durOf (d : Domain) : State → Run → List Nat
  | _, [] => []
  | s, st :: rest => (if st.ofHw = false ∧ s.dom st.ctx = d then [st.dur] else []) ++ durOf d (st.apply s) rest

/-- Time isolation, two-run form: in an isolated domain, the clock readings are a function of the domain's own step
durations; no other domain's timing is visible. A
    textbook form for the proofs, not a leg of the goal (which states timing through `Secure` and the shared timing
    cells). -/
def TimeIsolation (isolated : Domain → Prop) (runs : State × Run → Prop) : Prop :=
  ∀ a b, runs a → runs b → ∀ d, isolated d → durOf d a.1 a.2 = durOf d b.1 b.2 →
    obsOf d a.1 a.2 = obsOf d b.1 b.2

/-- Budgets: no domain spends more than its budget between two crashes (a crash restarts the machine, so each start has
the whole budget): in every stretch of the
    run without a crash the architectural elapsed time of the domain grows by at most the budget. Speculative durations
    charge the clock and timeline, not a
    budget: the hardware may repeat a transient run between two instructions without bound, so no budget bound over
    ticks could ever bound them. -/
def BudgetsMet (budget : Domain → Option Nat) (init : State) (steps : Run) : Prop :=
  ∀ d b, budget d = some b → ∀ j k, j ≤ k → (∀ m, j ≤ m → m < k → steps[m]? ≠ some .crash) →
      (init.after (steps.take k)).archElapsed d - (init.after (steps.take j)).archElapsed d ≤ b

/-- The public inputs of a run. -/
def lowInputs (steps : Run) : List Nat :=
  steps.filterMap fun
    | .recv _ m => if m.label = 0 then some m.payload else none
    | _ => none

/-- The public outputs of a run, each with the identifier of the question it answers, which an observer of the send
sees; a declared release is not an output. -/
def lowOutputs (steps : Run) : List (Nat × Nat) :=
  steps.filterMap fun
    | .send _ m channel released _ => if channel = 0 ∧ released = false then some (m.qid, m.payload) else none
    | _ => none

/-- Progress-insensitive noninterference over a set of runs of one program: runs with the same public inputs have
prefix-comparable public outputs. A textbook form
    for the proofs, not a leg of the goal (which states noninterference as `Secure`). -/
def NI (runs : Run → Prop) : Prop :=
  ∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
    lowOutputs r₁ <+: lowOutputs r₂ ∨ lowOutputs r₂ <+: lowOutputs r₁

/-- A declared clause holds at the point it is reached. -/
def clausesHoldAt (_ : State) : Step → Prop
  | .clause _ holds => holds = true
  | _ => True

/-- Declared clauses hold in a run: every step satisfies `clausesHoldAt` in the state before it. -/
def ClausesHold (init : State) (steps : Run) : Prop := AllSteps init steps clausesHoldAt

/-- Declared bounds are met after every step, measured from the state: the live allocations of a domain never take more
words than its declared memory limit; a held
    lock has not been held longer than its declared hold limit, measured in the domain it was acquired in, which is its
    holder's domain: a context that holds a lock
    with a hold limit does not switch domain (else the time it holds the lock in another domain would count nowhere).
    Nothing is reported by the machine. -/
def boundsMetAt (decl : Decl) (s : State) (r : Step) : Prop :=
  (∀ d lim, decl.memLimit d = some lim → LiveWithin (r.apply s) d lim) ∧
  (∀ l lim c rank, decl.holdLimit l = some lim → (r.apply s).locks l = some (c, rank) →
    (r.apply s).archElapsed ((r.apply s).dom c) - (r.apply s).acquiredAt l ≤ lim ∧
      (r.apply s).archElapsed ((r.apply s).acquiredDom l) - (r.apply s).acquiredAt l ≤ lim) ∧
  ∀ c d, r = .switchDomain c d → ∀ l lim rank, decl.holdLimit l = some lim → s.locks l ≠ some (c, rank)

/-- Declared bounds are met in a run: every step satisfies `boundsMetAt` in the state before it. -/
def BoundsMet (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (boundsMetAt decl)

/-- Crash consistency: a crash may come at any point where the hardware or the host may stop the machine, and wherever
it comes the durable contents it falls back to
    satisfy the declared recovery invariant. -/
def crashConsistentAt (decl : Decl) (s : State) : Step → Prop
  | .crash => ∀ img : Loc → Nat, (∀ l, img l = s.durable l ∨ (l, img l) ∈ s.dirty) → decl.recover img = true
  | _ => True

/-- Crash consistency of a run: every step satisfies `crashConsistentAt` in the state before it. -/
def CrashConsistent (decl : Decl) (init : State) (steps : Run) : Prop :=
  AllSteps init steps (crashConsistentAt decl)


/-- No cell reaches an outside party above its clearance: a handle granted or shared to an outside party names a cell
whose label the party may receive, that is no
    key (a key leaves only by `wrap`), and that fills its pages; no outside party is started as a context of the
    program; a grant or share to a context of the
    program goes to one that runs; and no context forces out a context that runs a declared device. -/
def outsideClearAt (decl : Decl) (hw : Hw) (s : State) : Step → Prop
  | .grant c d cap _ _ => (decl.outside d = true → (∃ cell, s.cells cap.loc = some cell) ∧
    Flows ((s.cells cap.loc).elim 0 Cell.label) (decl.clearance d) ∧
      (∀ cell, s.cells cap.loc = some cell → cell.kind ≠ .key) ∧
      ∀ cell, s.cells cap.loc = some cell → cap.loc % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0) ∧
      (decl.outside c = false → decl.outside d = false → s.started d = true ∧ s.ended d = false)
  | .share c d cap _ => (decl.outside d = true → (∃ cell, s.cells cap.loc = some cell) ∧ Flows ((s.cells cap.loc).elim 0
    Cell.label) (decl.clearance d) ∧
      (∀ cell, s.cells cap.loc = some cell → cell.kind ≠ .key) ∧
      ∀ cell, s.cells cap.loc = some cell → cap.loc % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0) ∧
      (decl.outside c = false → decl.outside d = false → s.started d = true ∧ s.ended d = false)
  | .spawn _ c' _ => decl.outside c' = false
  | .preempt _ c' => decl.device c' = false
  | _ => True

/-- Outside clearance in a run: every step satisfies `outsideClearAt` in the state before it. -/
def OutsideCleared (decl : Decl) (hw : Hw) (init : State) (steps : Run) : Prop := AllSteps init steps (outsideClearAt
  decl hw)

/-- Faithful events: an access event belongs to the context that performs the step, and a read reports what it really
reads. A read or read-modify-write that names a
    write (`rf`) names the last write event to the same address: an earlier write event whose value is still the
    current word and after which no write event of the word follows, and a read returns that
    value; a read that names none returns the current word. So no event can invent a value or a synchronisation that
    hides a race. -/
def faithfulAt (s : State) : Step → Prop
  | .access c _ ev _ _ =>
      ev.ctx = c ∧
      (∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧ w.loc = ev.loc ∧
        (ev.kind ≠ .write → w.value = s.word ev.loc) ∧ (ev.kind = .read → ev.value = w.value) ∧
        (∀ j w', i < j → s.events[j]? = some w' → w'.kind.writes = true → w'.loc ≠ ev.loc)) ∧
      (ev.rf = none → ev.kind = .read → ev.value = s.word ev.loc)
  | .devWrite c _ ev => ev.ctx = c ∧ ev.rf = none
  | _ => True

/-- Faithful events in a run: every step satisfies `faithfulAt` in the state before it. -/
def Faithful (init : State) (steps : Run) : Prop := AllSteps init steps faithfulAt

/-- `a` is the newest answer to its question that context `c` received. -/
def NewestAnswer (s : State) (c : Ctx) (a : Msg) : Prop :=
  ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = a.qid)).getLast?).map Prod.snd = some a

/-- No effect (an access, a send, a grant — the steps that carry an `authBy`) rests on an answer that a newer answer has
replaced, or on an answer its own context
    did not receive. A share or a forced exit carries no answer here; the goal's `AnswersCurrent` leg over the code
    shadow binds those. -/
def toctouFreeAt (s : State) : Step → Prop
  | .access c _ _ (some a) _ => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | .send c _ _ _ (some a) => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | .grant c _ _ (some a) _ => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | _ => True

/-- TOCTOU freedom of a run: every step satisfies `toctouFreeAt` in the state before it. -/
def ToctouFree (init : State) (steps : Run) : Prop := AllSteps init steps toctouFreeAt

/-- Leak freedom of linear resources: when a context ends or changes its domain it holds no handle to a live
    allocation a context of the program created (one that is started: an outside party is never started; memory
    the outside provided is the outside's to take back), no lock and no outstanding ticket, so every
    such allocation was freed, quarantined or granted away and no successor waits on the dead
    context. When a context is forced out, its handles pass to the context forcing it out; the
    clause checks only that it holds no lock and no outstanding ticket. A domain change loses the
    context's handles as an end does, so it owes the same clause. -/
def leakFreeAt (s : State) : Step → Prop
  | .endCtx c =>
      (∀ cap ∈ s.held c, ∀ cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
        s.started (s.creator cap.loc cap.gen) = true → cell.state ≠ .live) ∧
      (∀ l r, s.locks l ≠ some (c, r)) ∧ (∀ l, s.ticket c l = none)
  | .switchDomain c _ =>
      (∀ cap ∈ s.held c, ∀ cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
        s.started (s.creator cap.loc cap.gen) = true → cell.state ≠ .live) ∧
      (∀ l r, s.locks l ≠ some (c, r)) ∧ (∀ l, s.ticket c l = none)
  | .preempt _ c' =>
      (∀ l r, s.locks l ≠ some (c', r)) ∧ (∀ l, s.ticket c' l = none)
  | _ => True

/-- Leak freedom of a run: every step satisfies `leakFreeAt` in the state before it. -/
def LeakFree (init : State) (steps : Run) : Prop := AllSteps init steps leakFreeAt

/-- No data flows down explicitly: a send respects its channel label (the label of a declared release leaves out its
payload, the result of a release function, and
    keeps its question and declared label), and a write stores no data of a higher label than the label of its cell. -/
def noDownFlowAt (s : State) : Step → Prop
  | .send _ m channel .. => Flows m.label channel
  | .access _ via ev _ _ => ev.kind.writes = true → Flows ev.label (cellLabel s via)
  | .devWrite _ via ev => ev.kind.writes = true → Flows ev.label (cellLabel s via)
  | _ => True

/-- No downward flow in a run: every step satisfies `noDownFlowAt`. -/
def NoDownFlow (init : State) (steps : Run) : Prop := AllSteps init steps noDownFlowAt

/-- Cryptographic hygiene: a key cell is not read or written as data, and a constant-time comparison
    reads no key cell (its bit would be an equality oracle on the key word); a key serves only its
    purpose, the algorithm is not chosen by an outside answer, a nonce value is never used twice with
    the same key, a key serves either only with nonces, or exactly once without a nonce and for
    nothing else, a key leaves only by `wrap` into a data cell outside the durable region, and key
    and nonce cells have positive size. -/
def cryptoHygienicAt (s : State) : Step → Prop
  | .access _ via .. => ∀ cell, s.cells via.loc = some cell → cell.kind ≠ .key
  | .crypto c key nonce purpose algoFrom _ =>
      (∃ cell, s.cells key.loc = some cell ∧ cell.kind = .key ∧ cell.purpose = purpose ∧ 0 < cell.size) ∧
        algoFrom = none ∧
      (∀ n, nonce = some n →
        (∃ cell, s.cells n = some cell ∧ cell.kind = .nonce ∧ 0 < cell.size) ∧
        (∃ ncap, Usable s c ncap ∧ ncap.loc = n) ∧ ((key.loc, key.gen), s.word n) ∉ s.noncesSeen) ∧
      (key.loc, key.gen) ∉ s.keysOnce ∧ (nonce = none → (key.loc, key.gen) ∉ s.keysUsed)
  | .wrap c key dest => (∃ cell, s.cells key.loc = some cell ∧ cell.kind = .key ∧ 0 < cell.size) ∧
      ∃ dcell, s.cells dest = some dcell ∧ dcell.kind = .data ∧ s.inDurable dest = false ∧
        ∃ dcap, Usable s c dcap ∧ dcap.loc = dest ∧ dcap.write = true
  | .ctEq _ a b _ => (∀ cell, s.cells a.loc = some cell → cell.kind ≠ .key) ∧
      (∀ cell, s.cells b.loc = some cell → cell.kind ≠ .key)
  | _ => True

/-- In the state `s` before it, the step makes word `l` and its durable contents agree again: a write of `l`, an
allocation covering `l` that does not keep its
    contents, an erasure of a cell covering it, or a fault of `l`. -/
def Step.writeConverges (s : State) (l : Loc) : Step → Prop
  | .access _ _ ev _ _ => ev.kind.writes = true ∧ ev.loc = l
  | .alloc c base size label kind _ _ _ exec _ => s.keeps c base size label kind exec = false ∧
    base ≤ l ∧ l < base + size
  | .erase _ via => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size
  | .fault l' _ => l' = l
  | _ => False

/-- Cryptographic hygiene of a run: every step satisfies `cryptoHygienicAt` in the state before it, and
    no read, read-modify-write or persist reaches the destination word of an earlier wrap before the
    word has converged again (`Step.writeConverges`), nor does a comparison that compares that word
    against a different word, since the machines leave that word as it is at a wrap; a comparison of
    the destination word against itself is excepted, as it reads the same word twice. A write-back
    needs no clause: a wrap destination lies outside the durable region, which no other creation covers. -/
def CryptoHygienic (init : State) (steps : Run) : Prop :=
  AllSteps init steps cryptoHygienicAt ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₁ : Ctx) (via₀ : Cap) (ev : Event)
      (authBy₀ : Option Msg) (dur₀ : Nat),
    steps[i]? = some (Step.wrap c₀ key₀ dest) → steps[j]? = some (Step.access c₁ via₀ ev authBy₀ dur₀) →
    i < j → ev.loc = dest → ev.kind ≠ .write →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ steps[k]? = some r ∧
      r.writeConverges (init.after (steps.take k)) dest) ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₂ : Ctx) (a b : Cap) (dur₁ : Nat),
    steps[i]? = some (Step.wrap c₀ key₀ dest) → steps[j]? = some (Step.ctEq c₂ a b dur₁) →
    i < j → ((a.loc = dest ∧ b.loc ≠ dest) ∨ (b.loc = dest ∧ a.loc ≠ dest)) →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ steps[k]? = some r ∧
      r.writeConverges (init.after (steps.take k)) dest) ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₂ : Ctx) (via : Cap),
    steps[i]? = some (Step.wrap c₀ key₀ dest) → steps[j]? = some (Step.persist c₂ via) →
    i < j → via.loc = dest →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ steps[k]? = some r ∧
      r.writeConverges (init.after (steps.take k)) dest)

/-- No conjunct is decoration: every property is violated by some run, and one non-empty run satisfies the trace
    guarantees listed in the witness below together for the pinned declaration (recovery `img 0 = 0`, limits 64 and
    1000), contains a crash, and contains an access or an allocation step. -/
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
  (∃ decl dom dur, ∃ steps : Run, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
    decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some
      Step.crash) ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ ClausesHold (State.empty dom dur) steps ∧
    CrashConsistent decl (State.empty dom dur) steps ∧
    BoundsMet decl (State.empty dom dur) steps ∧ Faithful (State.empty dom dur) steps)

/-- Lock discipline: a lock is acquired only when it is free, at a rank above every rank the context already holds and
at the one rank the lock keeps, and in ticket
    order (the context's ticket is the one serving next); a context waits for a lock only while it holds no ticket for
    it, and a lock is released only by its owner. -/
def lockDisciplineAt (s : State) : Step → Prop
  | .lockAcquire c l rank =>
      (∀ l' r', s.locks l' = some (c, r') → r' < rank) ∧ s.locks l = none ∧
        (∀ r, s.lockRank l = some r → r = rank) ∧ s.ticket c l = some (s.serving l)
  | .lockWait c l => s.ticket c l = none
  | .lockRelease c l => ∃ r, s.locks l = some (c, r)
  | _ => True

/-- Lock discipline of a run: every step satisfies `lockDisciplineAt` in the state before it. -/
def LockDiscipline (init : State) (steps : Run) : Prop := AllSteps init steps lockDisciplineAt

/-- Answer provenance: the outside may send any message at any time, so the program takes an answer as
    the authority of an effect only when its context received it to a question that context had already
    asked when it arrived, and it asks a question only when no question of the same context to the same
    question is still unanswered, so every answer it relies on belongs to exactly one asking. -/
def askProvenanceAt (s : State) : Step → Prop
  | .ask c qid => s.askedBy.count (c, qid) ≤ s.received.countP (fun p => p.1 == c && p.2.qid == qid)
  | .send c _ _ _ (some a) => (c, a) ∈ s.prompted
  | .grant c _ _ (some a) _ => (c, a) ∈ s.prompted
  | .access c _ _ (some a) _ => (c, a) ∈ s.prompted
  | .crypto c _ _ _ (some a) _ => (c, a) ∈ s.prompted
  | _ => True

/-- Answer provenance in a run: every step satisfies `askProvenanceAt` in the state before it. -/
def AskProvenance (init : State) (steps : Run) : Prop := AllSteps init steps askProvenanceAt

/-- Constant time: when a fixed duration is declared, every comparison step carries it. -/
def ctEqDurAt (d : Option Nat) (_ : State) : Step → Prop
  | .ctEq _ _ _ dur => ∀ n, d = some n → dur = n
  | _ => True

/-- Constant time in a run: when a duration `d` is declared, every comparison takes it (`ctEqDurAt`). This leg carries a
hardware row into the run and adds nothing
    of its own: `declare consttime N` selects the row `compare` (every comparison instruction takes `N`), so it holds
    under that assumption. That secrets do not
    change when anything happens is the timed noninterference of the goal, not this leg. -/
def ConstTime (d : Option Nat) (init : State) (steps : Run) : Prop := AllSteps init steps (ctEqDurAt d)

/-- Order obligations: a required point was marked before, in this start (a crash forgets every point). -/
def requiredAt (s : State) : Step → Prop
  | .require _ p => p ∈ s.marked
  | _ => True

/-- Every requirement has a mark of its point before it in happens-before, with no crash between, as in B and S: a mark
another context makes reaches the requirement
    only through a synchronisation, not by the order in which the trace happens to list them. -/
def RequiredOrdered (steps : Run) : Prop :=
  ∀ i c p, steps[i]? = some (.require c p) → ∃ j c', steps[j]? = some (.mark c' p) ∧ StepHb steps j i ∧
    ∀ k, j < k → k < i → steps[k]? ≠ some .crash

/-- Order obligations in a run: every step satisfies `requiredAt` in the state before it, and every requirement follows
a mark of its point in happens-before
    (`RequiredOrdered`). -/
def Required (init : State) (steps : Run) : Prop := AllSteps init steps requiredAt ∧ RequiredOrdered steps

/-- No conjunct is decoration: every new property is violated by some run, and one non-empty run satisfies the
    guarantees listed in the witness below together for the pinned declaration (recovery `img 0 = 0`, limits 64 and
    1000), its run containing an access or allocation step, a crash and a lock cycle. Kept beside the original for
    file size. -/
def RefNonEmptyStatement2 : Prop :=
  (∃ init steps, ¬ LockDiscipline init steps) ∧
  (∃ init steps, ¬ AskProvenance init steps) ∧
  (∃ d init steps, ¬ ConstTime d init steps) ∧
  (∃ init steps, ¬ Required init steps) ∧
  (∃ decl init steps, ¬ CrashConsistent decl init steps) ∧
  (∃ init steps, ¬ ClausesHold init steps) ∧
  (∃ decl init steps, ¬ BoundsMet decl init steps) ∧
  (∃ decl dom dur, ∃ steps : Run, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
    decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some
      Step.crash) ∧
    (∃ i j : Nat, ∃ c l r, steps[i]? = some (Step.lockAcquire c l r) ∧ steps[j]? = some (Step.lockRelease c l) ∧ i < j)
      ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ LockDiscipline (State.empty dom dur) steps ∧
    AskProvenance (State.empty dom dur) steps ∧
    ConstTime (some 7) (State.empty dom dur) steps ∧
    Required (State.empty dom dur) steps ∧
    CrashConsistent decl (State.empty dom dur) steps ∧ ClausesHold (State.empty dom dur) steps ∧
    BoundsMet decl (State.empty dom dur) steps ∧
    Faithful (State.empty dom dur) steps)

/-- Releases are declared: a send marked as a release goes on a channel on which the program declares that its context
may release. -/
def releaseDeclaredAt (decl : Decl) (_ : State) : Step → Prop
  | .send c _ channel released _ => released = true → decl.release c channel = true
  | _ => True

/-- Releases are declared in a run: every step satisfies `releaseDeclaredAt`. -/
def ReleasesDeclared (decl : Decl) (init : State) (steps : Run) : Prop :=
  AllSteps init steps (releaseDeclaredAt decl)

/-- Domain changes are declared: a context switches to a domain only where the text lets its current domain go (`declare
switch`), so a budget, share or limit of its
    domain is not escaped by a change the text does not name; and a context is spawned only into the domain the text
    declares for it (its start domain), as S starts
    every thread of a context in that domain, so a spawn changes no domain the text does not fix. -/
def switchDeclaredAt (decl : Decl) (s : State) : Step → Prop
  | .switchDomain c d => decl.switches (s.dom c) d = true
  | .spawn _ c' d => d = s.startDom c'
  | _ => True

/-- Declared domain changes in a run. -/
def SwitchesDeclared (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (switchDeclaredAt decl)

/-- A crash ends the memory of its start, as on S: a step of a program context uses no cell created before the last
crash, only the cell of the handle's generation
    created in this start (the durable cell is created again after a crash, and keeps its contents); and every cell that
    overlaps the durable region the text
    declares (`dur`: word address and number of words) is that region. -/
def CrashScoped (dur : Option (Nat × Nat)) (outside : Ctx → Bool) (init : State) (steps : Run) : Prop :=
  AllSteps init steps fun s st => (outside st.ctx = false → ∀ cap, st.capUsed = some cap →
    cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
    ∀ c base size label kind purpose d ly ex shp b n, st = .alloc c base size label kind purpose d ly ex shp →
      dur = some (b, n) → base < b + n → b < base + size → base = b ∧ size = n
end Gabbro.Core.Ref
