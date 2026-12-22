module

public import Core.Trusted.Properties
/- Further reference-machine guarantees (lock discipline, answer provenance, constant-time comparison, order
   obligations, crash consistency), each a per-step predicate (`…At`) lifted by `AllSteps`, exactly as in
   `Properties`. -/

@[expose] public section

namespace Gabbro.Core.Ref
/-- Every `written` entry for a word of a secret allocation of the domain comes from an outside party.
    Entries leave on zeroing (non-keeping creation, erasure, or fault writing zero to that word) or when a
    crash drops entries outside the durable region (zeroing nothing). Outside-written data (device DMA,
    host) is no domain secret: the outside knows it. -/
def SecretsErased (outside : Ctx → Bool) (s : State) (d : Domain) : Prop :=
  ∀ b cell, s.cells b = some cell → cell.owner = d → 0 < cell.label →
    ∀ c l, (c, l) ∈ s.written → b ≤ l → l < b + cell.size → outside c = true
/-- One cell's secrets are erased: every word written into the cell `via` (of a secret generation) by an
    inside party was overwritten since, and no secret-write record of the cell remains. -/
def CellErased (outside : Ctx → Bool) (s : State) (via : Cap) : Prop :=
  (∀ cell, s.cells via.loc = some cell → cell.gen = via.gen → 0 < cell.label →
    ∀ c l, (c, l) ∈ s.written → via.loc ≤ l → l < via.loc + cell.size → outside c = true) ∧
  ∀ w ∈ s.secretWrites, w.2.2.1 ≠ via.loc ∨ w.2.2.2 ≠ via.gen
/-- Erasure: when a context leaves its domain, the domain's secret allocations are erased, and every secret its domain
    wrote was erased through the cell it was written to; and when a cell's life ends (a free, a quarantine
    or a revoke of it), the cell's secret words are erased before the step, so no trace of a secret outlives
    its cell. -/
def erasureAt (outside : Ctx → Bool) (s : State) : Step → Prop
  | .switchDomain c _ shp => SecretsErased outside s (s.dom c) ∧ ∀ w ∈ s.secretWrites, w.1 ≠ s.dom c
  | .free _ via _ _ => CellErased outside s via
  | .quarantine _ via _ => CellErased outside s via
  | .revoke _ via _ => CellErased outside s via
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
  | .preempt c c' shp => s.spawner c' = some c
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
    textbook form for the proofs; the goal states the stronger prefix form (`ClockPrefix` below), under which the
    readings are the start's elapsed time plus the domain's own durations before each read. -/
def TimeIsolation (isolated : Domain → Prop) (runs : State × Run → Prop) : Prop :=
  ∀ a b, runs a → runs b → ∀ d, isolated d → durOf d a.1 a.2 = durOf d b.1 b.2 →
    obsOf d a.1 a.2 = obsOf d b.1 b.2
/-- The clock prefix leg over A, single-run and stronger than any pair form: a clock reading of a context
    of an isolated domain `d` equals the start's elapsed time of `d` plus the sum of the durations
    (`Step.dur`: ticks and transient runs, hardware steps excluded as in `durOf`) of `d`'s steps strictly
    before the read. -/
def ClockPrefix (isolated : Domain → Prop) (runs : State × Run → Prop) : Prop :=
  ∀ sr, runs sr → ∀ k c v, sr.2[k]? = some (.clockRead c v) →
    isolated ((sr.1.after (sr.2.take k)).dom c) →
    v = sr.1.elapsed ((sr.1.after (sr.2.take k)).dom c) +
      (durOf ((sr.1.after (sr.2.take k)).dom c) sr.1 (sr.2.take k)).sum
/-- Budgets: no domain spends more than its budget between crashes (a crash restarts the machine; each start
    has the whole budget): in every crash-free stretch the domain's architectural elapsed time grows by at
    most the budget. Speculative durations charge clock/timeline, not budget: hardware may repeat a transient
    run between two instructions unboundedly, so no tick budget could bound them. -/
def BudgetsMet (budget : Domain → Option Nat) (init : State) (steps : Run) : Prop :=
  ∀ d b, budget d = some b → ∀ j k, j ≤ k → (∀ m, j ≤ m → m < k →
    steps[m]? ≠ some .crash ∧ steps[m]? ≠ some .crashWarm) →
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
/-- Declared bounds met after every step, measured from the state: a domain's live allocations never exceed
    its declared memory limit; a held lock never held longer than its declared hold limit, measured in its
    acquiring (= holder's) domain — a holder of a hold-limited lock does not switch domain (else holding time
    in another domain would count nowhere). The machine reports nothing. -/
def boundsMetAt (decl : Decl) (s : State) (r : Step) : Prop :=
  (∀ d lim, decl.memLimit d = some lim → LiveWithin (r.apply s) d lim) ∧
  (∀ l lim c rank, decl.holdLimit l = some lim → (r.apply s).locks l = some (c, rank) →
    (r.apply s).archElapsed ((r.apply s).dom c) - (r.apply s).acquiredAt l ≤ lim ∧
      (r.apply s).archElapsed ((r.apply s).acquiredDom l) - (r.apply s).acquiredAt l ≤ lim) ∧
  ∀ c d shp, r = .switchDomain c d shp → ∀ l lim rank, decl.holdLimit l = some lim → s.locks l ≠ some (c, rank)
/-- Declared bounds are met in a run: every step satisfies `boundsMetAt` in the state before it. -/
def BoundsMet (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (boundsMetAt decl)
/-- `v` is torn from the values satisfying `vals`: every byte of `v` is the byte at that position of some such
value — the closure of repeated within-word tears (a crash during write-back without row 11). -/
def TornOf (vals : Nat → Prop) (v : Nat) : Prop :=
  ∀ i, ∃ a, vals a ∧ (v / 256 ^ i) % 256 = (a / 256 ^ i) % 256
/-- Crash consistency: a crash may come at any point where the hardware or the host may stop the machine, and wherever
it comes the durable contents it falls back to
    satisfy the declared recovery invariant. Without word atomicity (`atomic = false`) a word may
    be torn byte-wise between its durable contents and a dirty write. -/
def crashConsistentAt (decl : Decl) : Bool → State → Step → Prop
  | true, s, .crash => ∀ img : Loc → Nat, (∀ l, img l = s.durable l ∨ (l, img l) ∈ s.dirty) →
      decl.recover img = true
  | true, s, .crashWarm => ∀ img : Loc → Nat, (∀ l, img l = s.durable l ∨ (l, img l) ∈ s.dirty) →
      decl.recover img = true
  | false, s, .crash => ∀ img : Loc → Nat,
      (∀ l, TornOf (fun a => a = s.durable l ∨ (l, a) ∈ s.dirty) (img l)) → decl.recover img = true
  | false, s, .crashWarm => ∀ img : Loc → Nat,
      (∀ l, TornOf (fun a => a = s.durable l ∨ (l, a) ∈ s.dirty) (img l)) → decl.recover img = true
  | _, _, _ => True
/-- Crash consistency of a run: every step satisfies `crashConsistentAt` in the state before it. -/
def CrashConsistent (decl : Decl) (init : State) (steps : Run) (atomic : Bool) : Prop :=
  AllSteps init steps (crashConsistentAt decl atomic)

/-- The program passes no cell to an outside party or declared device above its clearance: a handle it grants/shares to
    one names a cell whose label the party may receive, no key (a key leaves only by `wrap`), filling its pages; what an
    outside party passes on is its own act, seen by `Secure`; no outside party is started as a program context;
    the program's grant/share to a program context goes to one that runs; no context forces out a declared-device
    context. -/
def outsideClearAt (decl : Decl) (hw : Hw) (s : State) : Step → Prop
  | .grant c d cap _ _ => decl.outside c = false →
      ((decl.outside d = true ∨ decl.device d = true) → (∃ cell, s.cells cap.loc = some cell) ∧
    Flows ((s.cells cap.loc).elim 0 Cell.label)
      (if decl.outside d then decl.clearance d else decl.level (s.dom d)) ∧
      (∀ cell, s.cells cap.loc = some cell → cell.kind ≠ .key) ∧
      ∀ cell, s.cells cap.loc = some cell → cap.loc % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0) ∧
      (decl.outside d = false → s.started d = true ∧ s.ended d = false)
  | .share c d cap _ => decl.outside c = false →
      ((decl.outside d = true ∨ decl.device d = true) → (∃ cell, s.cells cap.loc = some cell) ∧
    Flows ((s.cells cap.loc).elim 0 Cell.label) (if decl.outside d then decl.clearance d else decl.level (s.dom d)) ∧
      (∀ cell, s.cells cap.loc = some cell → cell.kind ≠ .key) ∧
      ∀ cell, s.cells cap.loc = some cell → cap.loc % hw.pageWords = 0 ∧ cell.size % hw.pageWords = 0) ∧
      (decl.outside d = false → s.started d = true ∧ s.ended d = false)
  | .spawn _ c' _ => decl.outside c' = false
  | .preempt _ c' shp => decl.device c' = false
  | _ => True
/-- Outside clearance in a run: every step satisfies `outsideClearAt` in the state before it. -/
def OutsideCleared (decl : Decl) (hw : Hw) (init : State) (steps : Run) : Prop := AllSteps init steps (outsideClearAt
  decl hw)
/-- Faithful events: an access event belongs to the performing context; a read reports what it really reads.
    A read/RMW naming a write (`rf`) names the last write event to that address (value still current, no
    later write event of the word) and returns that value; naming none returns the current word. No event
    invents a value or a race-hiding synchronisation. -/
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
/-- No effect (access/send/grant, the `authBy` carriers) rests on an answer a newer one replaced, or one its
    own context did not receive. Share/forced-exit carry no answer here; the goal's `AnswersCurrent` leg over
    the code shadow binds those. -/
def toctouFreeAt (s : State) : Step → Prop
  | .access c _ _ (some a) _ => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | .send c _ _ _ (some a) => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | .grant c _ _ (some a) _ => NewestAnswer s c a ∧ (c, a) ∈ s.received
  | _ => True
/-- TOCTOU freedom of a run: every step satisfies `toctouFreeAt` in the state before it. -/
def ToctouFree (init : State) (steps : Run) : Prop := AllSteps init steps toctouFreeAt
/-- Leak freedom of linear resources: at end/domain-change a context owes no handle to a live allocation a
    program context created (started: an outside party is never started; outside-provided memory is the
    outside's to take back), no lock, no outstanding ticket — every such allocation freed/quarantined/granted
    away, no successor waits on the dead context. Forced out: handles pass to the forcer; the clause checks
    only no lock/ticket. Domain change loses handles as an end does, owing the same clause.
    `owes`: the handles owed in the state (`Owes`; what the outside pushed on a context is not). -/
def leakFreeAt (owes : Ctx → Cap → Prop) (s : State) : Step → Prop
  | .endCtx c shp =>
      (∀ cap, owes c cap → ∀ cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
        s.started (s.creator cap.loc cap.gen) = true → cell.state ≠ .live) ∧
      (∀ l r, s.locks l ≠ some (c, r)) ∧ (∀ l, s.ticket c l = none)
  | .switchDomain c _ shp =>
      (∀ cap, owes c cap → ∀ cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
        s.started (s.creator cap.loc cap.gen) = true → cell.state ≠ .live) ∧
      (∀ l r, s.locks l ≠ some (c, r)) ∧ (∀ l, s.ticket c l = none)
  | .preempt _ c' shp =>
      (∀ l r, s.locks l ≠ some (c', r)) ∧ (∀ l, s.ticket c' l = none)
  | _ => True
/-- Leak freedom of a run: every step satisfies `leakFreeAt` in the state before it. -/
def LeakFree (init : State) (steps : Run) : Prop :=
  ∀ k st, steps[k]? = some st → leakFreeAt (Owes init steps k) (init.after (steps.take k)) st
/-- No explicit downward flow: a send respects its channel label (a declared release's label leaves out its
    payload, the release function's result, keeping question and declared label); a write stores no data
    above its cell's label. -/
def noDownFlowAt (s : State) : Step → Prop
  | .send _ m channel .. => Flows m.label channel
  | .access _ via ev _ _ => ev.kind.writes = true → Flows ev.label (cellLabel s via)
  | .devWrite _ via ev => ev.kind.writes = true → Flows ev.label (cellLabel s via)
  | _ => True
/-- No downward flow in a run: every step satisfies `noDownFlowAt`. -/
def NoDownFlow (init : State) (steps : Run) : Prop := AllSteps init steps noDownFlowAt
/-- Cryptographic hygiene: a key cell is not read/written as data; constant-time comparison reads no key
    cell (one bit would be an equality oracle on the key word); a key serves only its purpose, its algorithm
    is not chosen by an outside answer, a nonce value is never reused with the same key, a key serves only
    with nonces or exactly once nonce-less and for nothing else, a key leaves only by `wrap` into a data
    cell outside the durable region, key/nonce cells have positive size. -/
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
  /- Row 27: a restore rewinds the key bookkeeping, so the run is never hygienic; a fork (clone)
    duplicates it onto a second branch, so the run is never hygienic either. -/
  | .restore _ => False
  | .fork _ => False
  | _ => True
/-- In the state `s` before it, the step makes word `l` and its durable contents agree again: a write of `l`, an
allocation covering `l` that does not keep its
    contents, an erasure of a cell covering it, or a fault of `l`. -/
def Step.writeConverges (s : State) (l : Loc) : Step → Prop
  | .access _ _ ev _ _ => ev.kind.writes = true ∧ ev.loc = l
  | .alloc c base size label kind _ _ _ exec _ => s.keeps c base size label kind exec = false ∧
    base ≤ l ∧ l < base + size
  | .allocFresh c base size label kind _ _ _ exec _ _ => s.keeps c base size label kind exec = false ∧
    base ≤ l ∧ l < base + size
  | .erase _ via => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size
  | .fault l' _ => l' = l
  | _ => False
/-- Run hygiene: every step satisfies `cryptoHygienicAt` before it; no read/RMW/persist reaches an earlier
    wrap's destination word before it reconverges (`Step.writeConverges`), nor a comparison of that word
    against a different word (machines leave it as at wrap; self-comparison excepted — same word twice). No
    write-back clause: wrap destinations lie outside the durable region, which no other creation covers. -/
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
    1000), contains a crash, and contains an access or an allocation step. The crash-consistency conjunct is the
    torn one (`atomic = false`, no row 11): the pinned witness's word 0 is torn only from 0, so it holds torn
    as well. -/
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
    CrashConsistent decl (State.empty dom dur) steps false ∧
    BoundsMet decl (State.empty dom dur) steps ∧ Faithful (State.empty dom dur) steps)
/-- Lock discipline: acquired only when free, at a rank above every held rank and the lock's one kept rank,
    in ticket order (context's ticket serving next); waiting only while holding no ticket for it; released
    only by its owner. -/
def lockDisciplineAt (s : State) : Step → Prop
  | .lockAcquire c l rank =>
      (∀ l' r', s.locks l' = some (c, r') → r' < rank) ∧ s.locks l = none ∧
        (∀ r, s.lockRank l = some r → r = rank) ∧ s.ticket c l = some (s.serving l)
  | .lockWait c l => s.ticket c l = none
  | .lockRelease c l => ∃ r, s.locks l = some (c, r)
  | _ => True
/-- Lock discipline of a run: every step satisfies `lockDisciplineAt` in the state before it. -/
def LockDiscipline (init : State) (steps : Run) : Prop := AllSteps init steps lockDisciplineAt
/-- Answer provenance: though the outside may send anything anytime, an effect takes an answer as authority
    only if its context received it to a question that context had already asked at arrival; a question is
    asked only when none from that context to it is still unanswered — every relied-on answer belongs to
    exactly one asking. -/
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
/-- Constant time in a run: with duration `d` declared every comparison takes it (`ctEqDurAt`). This leg
    carries a hardware row into the run, adding nothing: `declare consttime N` selects row `compare` (every
    comparison takes `N`), so it holds under that assumption. Secrets not changing when things happen is the
    goal's timed noninterference, not this leg. -/
def ConstTime (d : Option Nat) (init : State) (steps : Run) : Prop := AllSteps init steps (ctEqDurAt d)
/-- Order obligations: a required point was marked before, in this start (a crash forgets every point). -/
def requiredAt (s : State) : Step → Prop
  | .require _ p => p ∈ s.marked
  | _ => True
/-- Every requirement has its point's mark before it in happens-before, no crash between, as in B and S: another
    context's mark reaches it only through synchronisation, not trace listing order. -/
def RequiredOrdered (steps : Run) : Prop :=
  ∀ i c p, steps[i]? = some (.require c p) → ∃ j c', steps[j]? = some (.mark c' p) ∧ StepHb steps j i ∧
    ∀ k, j < k → k < i → steps[k]? ≠ some .crash ∧ steps[k]? ≠ some .crashWarm
/-- Order obligations in a run: every step satisfies `requiredAt` in the state before it, and every requirement follows
a mark of its point in happens-before
    (`RequiredOrdered`). -/
def Required (init : State) (steps : Run) : Prop := AllSteps init steps requiredAt ∧ RequiredOrdered steps
/-- No conjunct is decoration: every new property is violated by some run, and one non-empty run satisfies the
    guarantees listed in the witness below together for the pinned declaration (recovery `img 0 = 0`, limits 64 and
    1000), its run containing an access or allocation step, a crash and a lock cycle. Kept beside the original for
    file size. The refutation is at `atomic = true` (refuting the smaller word-atomic image set is the stronger
    claim); the satisfying conjunct is torn (`atomic = false`), as above. -/
def RefNonEmptyStatement2 : Prop :=
  (∃ init steps, ¬ LockDiscipline init steps) ∧
  (∃ init steps, ¬ AskProvenance init steps) ∧
  (∃ d init steps, ¬ ConstTime d init steps) ∧
  (∃ init steps, ¬ Required init steps) ∧
  (∃ decl init steps, ¬ CrashConsistent decl init steps true) ∧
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
    CrashConsistent decl (State.empty dom dur) steps false ∧ ClausesHold (State.empty dom dur) steps ∧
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
/-- Domain changes are declared: a switch only where the text lets the current domain go (`declare switch`),
    so no budget/share/limit of its domain is escaped by an unnamed change; a spawn only into the text-declared
    start domain, as S starts every thread of a context there — a spawn changes no unfixed domain. -/
def switchDeclaredAt (decl : Decl) (s : State) : Step → Prop
  | .switchDomain c d shp => decl.switches (s.dom c) d = true
  | .spawn _ c' d => d = s.startDom c'
  | _ => True
/-- Declared domain changes in a run. -/
def SwitchesDeclared (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (switchDeclaredAt decl)
/-- A crash ends its start's memory, as on S: a program-context step uses no cell created before the last
    crash, only this start's cell of the handle's generation (the durable cell is recreated after a crash,
    keeping contents); every cell overlapping the text-declared durable region (`dur`: word address, word
    count) is that region. -/
def CrashScoped (dur : Option (Nat × Nat)) (outside : Ctx → Bool) (init : State) (steps : Run) : Prop :=
  AllSteps init steps fun s st => (outside st.ctx = false → ∀ cap, st.capUsed = some cap →
    cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
    ∀ c base size label kind purpose d ly ex shp b n, st = .alloc c base size label kind purpose d ly ex shp →
      dur = some (b, n) → base < b + n → b < base + size → base = b ∧ size = n
end Gabbro.Core.Ref
