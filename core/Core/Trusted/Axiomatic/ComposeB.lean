module

public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Runs.Compose

/-
  Programs running together over links, each as a B execution, without A (notions as in `Runs.Compose`). Executions
  are tied by deliveries: a linked send arrives, if at all, as an answer at its wire context (`dlv` relation; a send
  may arrive repeatedly as duplicates). With `authenticLink` the wire delivers in order, without a gap, exactly as
  sent, at most once. Each end sees its sends + arrivals walk the session from every clean cut of the link
  (`CleanCutB`). Ranking/stuck clauses as in `Runs.Compose`. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
/-- The wire of program `k` on channel `ch`, if the channel is linked. -/
def wireOf (w : Wiring) (k ch : Nat) : Option Wire :=
  (w.out k).find? fun x => x.channel == ch
/-- The wire over which event `i` of program `k` sends, if it is a send on a linked channel. -/
def sendWire (w : Wiring) (xs : Nat → Execution) (k i : Nat) : Option Wire :=
  match (xs k).event i with
  | some (.send _ _ ch _ _) => wireOf w k ch
  | _ => none
/-- A delivery relation on B: `dlv k i j = true` means the send at event `i` of program `k` arrives at event `j` of the
    program its wire leads to. As a relation it binds every arrival to the send it duplicates: without `authenticLink`
    one send may arrive at many events; with it, exactly here, a send arrives at most once (the uniqueness clause of
    `SysExecB`). -/
abbrev DlvB := Nat → Nat → Nat → Bool
/-- The executions `xs` of `n` programs run together over the links `w`, the linked send at event `i` of program `k`
    arriving at event `j` of the program its wire leads to exactly when `dlv k i j = true`: each is an execution of its
    program (`E k`); a send arrives as an answer of its wire's question at its wire's context (not ended nor forced out
    before the arrival; it may end after), with its payload and the receiver's declared label, or, without
    `authenticLink` at the receiver, corrupted, and may arrive repeatedly, each arrival bound by `dlv`; with
    `authenticLink`, a send over a wire arrives only after every earlier send over it has arrived, no send arrives
    twice, no arrival is of two sends, every answer on a fed question is such an arrival; and the system ran in one
    causal order (`rank`): each program's events in index order, every send before its arrivals. Read only under
    `DualSessions`: one wire per channel and dual sessions are not stated here (`wireOf` takes the first wire), nor
    receiver-started-since-crash (from `E k`). -/
def SysExecB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Execution) (dlv : DlvB) : Prop :=
  (∀ k, k < n → E k (xs k)) ∧
  (∀ k i j, dlv k i j = true → k < n ∧ ∃ c m ch r a x, (xs k).event i = some (.send c m ch r a) ∧
    wireOf w k ch = some x ∧
    (∀ i' shp, i' < j → ((xs x.prog).event i' = some (.endCtx x.dst shp) ∨
      ∃ c₀ hs shp, (xs x.prog).event i' = some (.preempt c₀ x.dst hs shp)) →
      ∃ k', i' < k' ∧ k' < j ∧ ((xs x.prog).event k' = some .crash ∨ (xs x.prog).event k' = some .crashWarm)) ∧
    ∃ m'', (xs x.prog).event j = some (.recv x.dst m'') ∧ m''.qid = x.qid ∧
      m''.label = qlabel x.prog x.qid ∧ (auth x.prog = true → m''.payload = m.payload)) ∧
  (∀ k i i' j', dlv k i' j' = true → sendWire w xs k i = sendWire w xs k i' → i < i' →
    (sendWire w xs k i).map (fun x => auth x.prog) = some true → ∃ j, j < j' ∧ dlv k i j = true) ∧
  (∀ k k' i i' j j', dlv k i j = true → dlv k' i' j' = true →
    (sendWire w xs k i).map Wire.prog = (sendWire w xs k' i').map Wire.prog →
    (sendWire w xs k i).map (fun x => auth x.prog) = some true →
    (j = j' → k = k' ∧ i = i') ∧ (k = k' ∧ i = i' → j = j')) ∧
  (∀ j idx c m, j < n → (xs j).event idx = some (.recv c m) → (∃ k' x, x ∈ w.out k' ∧ x.prog = j ∧ x.dst = c ∧ x.qid =
    m.qid) → auth j = true →
    ∃ k i, dlv k i idx = true ∧ (sendWire w xs k i).map Wire.prog = some j) ∧
  ∃ rank : Nat → Nat → Nat, (∀ k i j, k < n → i < j → j < (xs k).size → rank k i < rank k j) ∧
    ∀ k i j x, dlv k i j = true → sendWire w xs k i = some x → rank k i < rank x.prog j
/-- The question of the send at event `i` of `x`, if it sends on channel `ch`. -/
def sentQid (x : Execution) (ch i : Nat) : Option Nat :=
  match x.event i with
  | some (.send _ m ch' _ _) => if ch' = ch then some m.qid else none
  | _ => none
/-- The event of program `peer` whose send on `ch` arrives at event `i`, if any. -/
def arrivalFrom (xs : Nat → Execution) (dlv : DlvB) (peer ch i : Nat) : Option Nat :=
  (List.range (xs peer).size).find? fun i' => dlv peer i' i && (sentQid (xs peer) ch i').isSome
/-- The two ends of link `l` as program `k` sees them: its direction, its channel, its peer and the peer's
    channel. -/
def linkSide (l : Link) (k : Nat) : Bool × Nat × Nat × Nat :=
  if k = l.a then (false, l.ch₁, l.b, l.ch₂) else (true, l.ch₂, l.a, l.ch₁)
/-- The session step event `i` of program `k` makes on link `l` as `k` sees it: a send on its channel in its
    direction, an arrival of the peer's send in the other, each with the question its sender gave. -/
def endStep (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k i : Nat) :
    Option (Bool × Nat) :=
  match linkSide l k with
  | (dir, mine, peer, peerCh) =>
    match sentQid (xs k) mine i with
    | some q => some (dir, q)
    | none => ((arrivalFrom xs dlv peer peerCh i).bind (sentQid (xs peer) peerCh)).map fun q => (!dir, q)
/-- The session steps program `k` sees on link `l` from its event `i` on, before its event `m`, in event order. -/
def endStretch (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k i m : Nat) : List (Bool × Nat) :=
  ((List.range m).drop i).filterMap (endStep l xs dlv k)
/-- From its event `i₀` on, before its event `i`, program `k` has not crashed and has seen every session of link `l`
    complete: what it saw walks from state `0` to state `0` (a message its peer sent and lost is not seen). -/
def SeesDoneB (decls : Nat → Decl) (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k i₀ i : Nat) : Prop :=
  i₀ ≤ i ∧ i ≤ (xs k).size ∧ (∀ m, i₀ < m → m < i → isCrash ((xs k).event m) = false) ∧
    ∃ q ts, (decls l.a).session l.ch₁ = some (q, false, ts) ∧ walksSession ts 0 (endStretch l xs dlv k i₀ i) = some 0
/-- No message of link `l` sent before the cut at events `i` of program `k` and `j` of its peer arrives after it, nor
    the other way round. -/
def UncrossedB (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k i j : Nat) : Prop :=
  match linkSide l k with
  | (_, mine, peer, peerCh) => ∀ i' j', (dlv k i' j' = true ∧ (sentQid (xs k) mine i').isSome) ∨
      (dlv peer j' i' = true ∧ (sentQid (xs peer) peerCh j').isSome) → (i' < i ↔ j' < j)
/-- Events `i` of program `k` and `j` of its peer are a clean cut of link `l` (as A's `CleanCut`), which no message
    crosses: each is the start or a crash of its program (`fresh`), or, after a clean cut, one is a crash and the other
    end lives on and has seen every session since complete (`again` where `k` lives on, `peer` where its peer does). -/
inductive CleanCutB (decls : Nat → Decl) (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k : Nat) :
    Nat → Nat → Prop where
  | fresh {i j : Nat} : (i = 0 ∨ isCrash ((xs k).event i) = true) →
      (j = 0 ∨ isCrash ((xs (linkSide l k).2.2.1).event j) = true) → UncrossedB l xs dlv k i j →
      CleanCutB decls l xs dlv k i j
  | again {i₀ j₀ i j : Nat} : CleanCutB decls l xs dlv k i₀ j₀ → SeesDoneB decls l xs dlv k i₀ i → j₀ ≤ j →
      isCrash ((xs (linkSide l k).2.2.1).event j) = true → UncrossedB l xs dlv k i j → CleanCutB decls l xs dlv k i j
  | peer {i₀ j₀ i j : Nat} : CleanCutB decls l xs dlv k i₀ j₀ → i₀ ≤ i → isCrash ((xs k).event i) = true →
      SeesDoneB decls l xs dlv (linkSide l k).2.2.1 j₀ j → UncrossedB l xs dlv k i j → CleanCutB decls l xs dlv k i j
/-- Before its event `m` program `k` knows of no crash after the cut `(i, j)` of link `l`: it has not crashed itself and
    has received no message its peer sent after a crash of the peer (the surviving end sees a crash only there). -/
def UnawareB (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k i j m : Nat) : Prop :=
  match linkSide l k with
  | (_, _, peer, peerCh) => ∀ m', m' < m → (i < m' → isCrash ((xs k).event m') = false) ∧
      ∀ i' c, i ≤ m' → arrivalFrom xs dlv peer peerCh m' = some i' → j < c → c < i' →
        isCrash ((xs peer).event c) = false
/-- No crash has touched the session the ends of link `l` stand in (as A's `SessionWhole`): neither end crashed after
    its side of some clean cut of the link. -/
def SessionWholeB (decls : Nat → Decl) (l : Link) (xs : Nat → Execution) (dlv : DlvB) : Prop :=
  ∃ i j, CleanCutB decls l xs dlv l.a i j ∧ (∀ i', i < i' → isCrash ((xs l.a).event i') = false) ∧
    ∀ j', j < j' → isCrash ((xs l.b).event j') = false
/-- The session of link `l` is complete as program `k` sees it: its walk from the last clean cut to the end of the
    execution stands in state `0`. -/
def SessionDoneB (decls : Nat → Decl) (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k : Nat) : Prop :=
  ∃ i j, CleanCutB decls l xs dlv k i j ∧ (∀ i' j', CleanCutB decls l xs dlv k i' j' → i' ≤ i) ∧
    SeesDoneB decls l xs dlv k i (xs k).size
/-- Context `c` of program `k` waits at the end of `x` for a linked message from program `k'`: it has started in this
    start, has not ended since the last crash (as every context of `WaitingB` has not), and come to a take of a question
    that a link from `k'` feeds to `c` (`Feeds`, context-exact, as arrivals land only at the wire's `dst`) that is open
    or of which every answer since the last crash is one it has taken, in any round of the session. -/
def WaitsOnB (w : Wiring) (code : Code) (hw : Hw) (k k' : Nat) (x : Execution) (c : Ctx) : Prop :=
  ∃ evs t0 u m q, x.StartedThisStart c ∧ x.NotEnded c ∧ x.EventsOf c evs ∧ RestartTCtlOk code c t0 ∧
    Visits x code hw c t0 evs u [] ∧
    u.owed = none ∧ code.instr u.pc = some (.take m q) ∧ w.Feeds k' k c (u.reg q) ∧
    (x.OpenAsk x.size c (u.reg q) ∨ ∀ j msg, x.event j = some (.recv c msg) → msg.qid = u.reg q →
      x.CutBefore j x.size ∨ ∃ j' msg', u.msg m = some (j', msg') ∧ (j' = j ∨ Hb x j j'))
/-- Context `c` of program `k` waits at the end of `x` at question `qid` for a linked message
    from program `k'`: `WaitsOnB` with the waiting question named (`u.reg q = qid`). -/
def WaitsOnBQ (w : Wiring) (code : Code) (hw : Hw) (k k' : Nat) (x : Execution) (c qid : Ctx) : Prop :=
  ∃ evs t0 u m q, x.StartedThisStart c ∧ x.NotEnded c ∧ x.EventsOf c evs ∧ RestartTCtlOk code c t0 ∧
    Visits x code hw c t0 evs u [] ∧
    u.owed = none ∧ code.instr u.pc = some (.take m q) ∧ u.reg q = qid ∧ w.Feeds k' k c qid ∧
    (x.OpenAsk x.size c qid ∨ ∀ j msg, x.event j = some (.recv c msg) → msg.qid = u.reg q →
      x.CutBefore j x.size ∨ ∃ j' msg', u.msg m = some (j', msg') ∧ (j' = j ∨ Hb x j j'))
/-- A send at event `i` of chain step `t` by program `k` over wire `x` is *expected* by waiting context `(x.prog,
    x.dst)` from `t₀` on if at some chain step `t' ≥ t₀` that context waits (`WaitsOnBQ`) at question `x.qid` for a
    linked message from `k`: a loss or crash elsewhere excuses no eternal waiting. -/
def ExpectedSendB (w : Wiring) (codes : Nat → Code) (hws : Nat → Hw)
    (xs : Nat → Nat → Execution) (t₀ t k i : Nat) (x : Wire) : Prop :=
  sendWire w (xs t) k i = some x ∧
  ∃ t', t₀ ≤ t' ∧ WaitsOnBQ w (codes x.prog) (hws x.prog) x.prog k (xs t' x.prog) x.dst x.qid
/-- Nothing of the system executions `xs` is broken: no program crashes and every linked send arrived. -/
def SysIntactB (w : Wiring) (n : Nat) (xs : Nat → Execution) (dlv : DlvB) : Prop :=
  ∀ k i, k < n → (xs k).event i ≠ some .crash ∧ (xs k).event i ≠ some .crashWarm ∧
    ((sendWire w xs k i).isSome → ∃ j, dlv k i j = true)
/-- An infinite chain of system executions: each is a system execution, and from one to the next exactly one
    program's execution grows by one event while the others stay and every delivery stays. -/
def SysChainB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Nat → Execution)
    (dlvs : Nat → DlvB) : Prop :=
  ∀ t, SysExecB E qlabel auth n w (xs t) (dlvs t) ∧
    (∀ k i j, dlvs t k i j = true → dlvs (t + 1) k i j = true) ∧
    ∃ k, k < n ∧ (xs t k).Extends (xs (t + 1) k) ∧ (xs (t + 1) k).size = (xs t k).size + 1 ∧
      ∀ k', k' ≠ k → xs (t + 1) k' = xs t k'
/-- Context `c` of program `k` can act next in the system: some system execution extends `xs` by one action of
    `c` in program `k` alone, or by the touch its last instruction still owes (as `EnabledB`), keeping every
    delivery. -/
def EnabledSysB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Execution)
    (dlv : DlvB) (k : Nat) (c : Ctx) : Prop :=
  ∃ ys dlv' e, SysExecB E qlabel auth n w ys dlv' ∧
    (∀ k i j, dlv k i j = true → dlv' k i j = true) ∧
    (xs k).Extends (ys k) ∧ (ys k).size = (xs k).size + 1 ∧ (∀ k', k' ≠ k → ys k' = xs k') ∧
    (ys k).event (xs k).size = some e ∧ e.ctx = c ∧ (e.acts = true ∨ ∃ cell w, e = .touch c cell w)
/-- A strongly fair chain of system executions: a context that can act again and again does act again and
    again, and every update reaches every context of its program after some time (as in `FairChainB`). -/
def FairSysChainB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Nat → Execution)
    (dlvs : Nat → DlvB) (delivers : Nat → Ctx → Bool := fun _ _ => false) (delivered : Nat → Bool := fun _ => true) :
    Prop :=
  (∀ k, k < n → LinesKept (fun t => xs t k) (delivers k) (delivered k) ∧
    Settles fun t => xs t k) ∧
  ∀ k c, k < n → (delivers k c = false ∨ delivered k = true) →
    (∀ t, ∃ t', t ≤ t' ∧ EnabledSysB E qlabel auth n w (xs t') (dlvs t') k c) →
    ∀ t, ∃ t' e, t ≤ t' ∧ (xs (t' + 1) k).event (xs t' k).size = some e ∧ e.ctx = c ∧
      (e.acts = true ∨ ∃ cell w, e = .touch c cell w)
/-- A chain of system executions is fair (`SystemFairB`): it is a strongly fair chain (`FairSysChainB`). On B there is
    no delivery duty in fairness: a loss is the absence of every delivery of the send in the chain, a fair network
    outcome here (as the discard is on A, where loss is its own step and `BufferFair` does require delivery or that
    step). The delivery duties on B live in the stuck clause (expected sends arrive, unless lost or an end crashed) and
    in the extension clause. -/
def SystemFairB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Nat → Execution) (dlvs : Nat → DlvB)
    (delivers : Nat → Ctx → Bool := fun _ _ => false) (delivered : Nat → Bool := fun _ => true) : Prop :=
  FairSysChainB E qlabel auth n w xs dlvs delivers delivered
/-- A system of `n` programs over declared links, in B: each end of every link sees the link walk its session from every
    clean cut up to the first crash the end knows of (`UnawareB`); and, for every system execution where a group of
    contexts waits for a linked message from another member's program over links whose sessions no crash touched
    (`SessionWholeB`), the executions extend (each program's own, earlier arrivals kept, nothing crashing from the end
    on, no fault/glitch, every send from there arriving) until a member advances; delivered labels flow into arrival
    labels; and on every fair infinite chain (`SystemFairB`, scheduler fairness only) no group waits for ever where no
    member crashes, no feeding sender crashes from sending, no expected message is lost (of those no clean cut of their
    link follows) and every awaited link is `SessionWholeB` (eternal waiting excused only by loss of an awaited send, a
    crash that broke the session of an awaited link or, where the peer's context has ended, a complete session of the
    link that feeds the wait, `SessionDoneB`). Read only under `DualSessions decls n w` (dual sessions, one wire per
    channel). -/
def SystemKeptB (E : Nat → Execution → Prop) (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw)
    (n : Nat) (w : Wiring) : Prop :=
  (∀ xs dlv, SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlv →
    (∀ l ∈ w, (hws l.a).authenticLink = true → (hws l.b).authenticLink = true →
      ∀ q ts, (decls l.a).session l.ch₁ = some (q, false, ts) →
      ∀ k ∈ [l.a, l.b], ∀ i j m, CleanCutB decls l xs dlv k i j → UnawareB l xs dlv k i j m →
        (walksSession ts 0 (endStretch l xs dlv k i m)).isSome) ∧
    (∀ g : List (Nat × Ctx), g ≠ [] →
      (∀ p ∈ g, p.1 < n ∧ ∃ p' ∈ g, WaitsOnB w (codes p.1) (hws p.1) p.1 p'.1 (xs p.1) p.2) →
      (∀ l ∈ w, ∀ p ∈ g, ∀ p' ∈ g, WaitsOnB [l] (codes p.1) (hws p.1) p.1 p'.1 (xs p.1) p.2 →
        SessionWholeB decls l xs dlv) →
      ∃ ys dlv', SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w ys dlv' ∧
        (∀ k i, k < n → (xs k).size ≤ i → (ys k).event i ≠ some .crash ∧ (ys k).event i ≠ some .crashWarm ∧
          ((sendWire w ys k i).isSome → ∃ j, dlv' k i j = true)) ∧
        (∀ k, k < n → (xs k).Extends (ys k)) ∧
        (∀ k i j, dlv k i j = true → dlv' k i j = true) ∧
        (∀ k i, k < n → (xs k).size ≤ i → (∀ l v, (ys k).event i ≠ some (.fault l v)) ∧
          (∀ c pc r v h, (ys k).event i ≠ some (.glitch c pc r v h)) ∧
          (∀ c pc r v h npc, (ys k).event i ≠ some (.glitchPc c pc r v h npc))) ∧
        ∃ p ∈ g, ∃ i, (xs p.1).size ≤ i ∧ (ys p.1).AdvancesIn (decls p.1).outside p.2 i)) ∧
  (∀ xs dlv, SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlv →
    ∀ k i j c m ch r a x, dlv k i j = true →
    (xs k).event i = some (.send c m ch r a) → wireOf w k ch = some x → Flows m.label ((decls x.prog).qlabel x.qid)) ∧
  (∀ xs dlvs, SysChainB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlvs →
    SystemFairB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlvs
      (fun k => (decls k).delivers) (fun k => (hws k).lineDelivered) →
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
      (∀ t, t₀ ≤ t → ∀ p ∈ g, ∀ i, (xs t₀ p.1).size ≤ i →
        (xs t p.1).event i ≠ some .crash ∧ (xs t p.1).event i ≠ some .crashWarm) ∧
      (∀ t k i x, (∃ p ∈ g, p.1 = x.prog ∧ p.2 = x.dst) →
        ExpectedSendB w codes hws xs t₀ t k i x →
        (∀ l ∈ w, sendWire [l] (xs t) k i = some x → ∀ t' i' j', CleanCutB decls l (xs t') (dlvs t') k i' j' → i' ≤ i) →
        (∀ s i', t ≤ s → (xs t k).size ≤ i' → (xs s k).event i' ≠ some .crash ∧ (xs s k).event i' ≠ some .crashWarm) ∧
        (∃ t' j, dlvs t' k i j = true)) ∧ ∀ p ∈ g, p.1 < n ∧
      ((∃ p' ∈ g, (∀ t i msg, t₀ ≤ t → (xs t₀ p.1).size ≤ i → (xs t p.1).event i = some (.recv p.2 msg) →
          ¬ w.Feeds p'.1 p.1 p.2 msg.qid) ∧
        (∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnB w (codes p.1) (hws p.1) p.1 p'.1 (xs t' p.1) p.2) ∧
        ∀ l ∈ w, ∀ t, t₀ ≤ t → WaitsOnB [l] (codes p.1) (hws p.1) p.1 p'.1 (xs t p.1) p.2 →
          SessionWholeB decls l (xs t) (dlvs t)) ∨
      (∃ l ∈ w, ∃ x ∈ Wiring.out [l] p.1, (∀ t i msg, t₀ ≤ t → (xs t₀ p.1).size ≤ i →
          (xs t p.1).event i = some (.recv p.2 msg) → ¬ Wiring.Feeds [l] x.prog p.1 p.2 msg.qid) ∧
        (∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnB [l] (codes p.1) (hws p.1) p.1 x.prog (xs t' p.1) p.2) ∧
        (∀ t, t₀ ≤ t → ¬ (xs t x.prog).NotEnded x.dst ∧ SessionWholeB decls l (xs t) (dlvs t)) ∧
        ¬ ∃ t₁, ∀ t, t₁ ≤ t → SessionDoneB decls l (xs t) (dlvs t) p.1)))

end Gabbro.Core.Axiomatic
