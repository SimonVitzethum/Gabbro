module

public import Core.Trusted.Platform.S.Prob

/-
  A device is part of the host on S (`OutsideKeeps` below), and every system call the code makes is one
  the contract classifies (an input, output, mapping, window, spawn or exit).
  Faults the program declares masked are masked (`FaultsMasked` below). Programs linked by sessions
  they declare dually, each on its own S under the operating system that carries the links (in order,
  exactly once and uncorrupted only where the receiving program's hardware carries the authentic-link
  row, `authenticLink`), keep their sessions (the messages over a link walk it where both ends carry
  that row, as each end sees them) and progress: when the links go
  up from lower to higher programs, a thread that has not exited advances again in an extension of the
  system run.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Effects on S reach the outside only through the host contract: every system call the code makes is one the
    contract classifies (an input, an output, a mapping or an unmapping of memory, a request for the memory of a range,
    the start, the exit, the stop or the awaited end of a thread, or, only under row 28, a reading of the time), so the
    code has no effect on a device or the host that the program text does not name through its channels, questions and
    mappings. That every effect of the program comes from a site of its text, and every site acts as it names, is
    stated over A (`EffectsFaithful`) and carried to S by `Goal.SRealises`, which makes each context of S realise the
    operations of A in order. -/
def EffectsFaithful (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ tr, RunsWithin img os hw tr → ∀ (i : Nat) (s : SState) k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) →
    (img.io.output n args).isSome ∨ (img.io.input n args).isSome ∨ img.io.mapsKind n args ∨
    (img.io.grants n args).isSome ∨ (img.io.revokes n args).isSome ∨ img.io.spawns n = true ∨ os.exits n = true ∨
    img.io.stops n = true ∨ (img.io.unmaps n args).isSome ∨ (img.io.awaits n args).isSome ∨
    (img.io.commits n args).isSome ∨
    img.clock = true ∧ img.io.times n = true

/-- What context `c` sent and received, in order: outputs (channel, question, payload, and the memory sent with
    it) and inputs (question, answer, and the stores the host made with it: address, length and bytes of each). -/
def exchanges (img : SImage) (tr : STrace) (c : Nat) : List (Bool × Nat × Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (s, SEv.call k n args r ps) =>
      if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c then
        match img.io.output n args, img.io.input n args with
        | some (ch, q, v), _ => some (true, ch, q, v, sentBytes img s k n args)
        | none, some q => some (false, 0, q, word r, ps.flatMap fun p => p.addr :: p.bytes.length :: p.bytes)
        | none, none => none
      else none
    | _ => none

/-- Everything the contexts sent and received, in order, each with its context: what the system calls of the trace
    exchanged with the outside, the memory sent with an output included, every stop call that signals a started, not yet
    ended thread not already under a pending stop (the first such signal per victim; a repeated stop of an already
    signalled thread is coalesced, as in `callState`), emitted at the call (as `Goal.aExchangesAll`: an input on channel
    `2` naming the context forced out; the later `stopNow` that stands the victim still emits nothing, a
    machine-internal step with no A counterpart). Threads attributed to no context (`ctxOf` none) and victims attributed
    to none drop out of the exchange list, as `SRealises` states for unattributed threads (`CtxKnown` excludes them for
    accepted programs), and every crash (as `Ref.crashExchange`: context `0`, an input on channel `1`, which no input
    uses); a trap is coded on channel `3`, which no input uses either, and A has no trap image, so the exchange equality
    forbids traps in forward runs. -/
def exchangesAll (img : SImage) (tr : STrace) : List (Nat × Bool × Nat × Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (s, SEv.call k n args r ps) => match (s.threads k).bind (fun t => img.decl.ctxOf t.entry) with
      | some c =>
        if img.io.stops n = true ∧ args.getD 0 0 ≠ k ∧
            args.getD 0 0 ∉ s.stopping.map Prod.fst ∧
            ((s.threads (args.getD 0 0)).map Thread.done = some false) then
          ((s.threads (args.getD 0 0)).bind fun u => img.decl.ctxOf u.entry).map fun c' =>
            (c, false, 2, c', 0, [])
        else match img.io.output n args, img.io.input n args with
        | some (ch, q, v), _ => some (c, true, ch, q, v, sentBytes img s k n args)
        | none, some q => some (c, false, 0, q, word r, ps.flatMap fun p => p.addr :: p.bytes.length :: p.bytes)
        | none, none => none
      | none => none
    | some (_, SEv.crash) => some (0, false, 1, 0, 0, [])
    | some (_, SEv.crashWarm) => some (0, false, 1, 0, 0, [])
    | some (_, SEv.trap _) => some (0, false, 3, 0, 0, [])
    | _ => none

/-- The first step at which some context marks the point `p` after a fault came, if any. -/
def detection (img : SImage) (tr : STrace) (p : Nat) : Option Nat :=
  (List.range tr.length).find? fun i =>
    decide (tr.op img i = some (.mark p)) &&
      (List.range i).any fun m => match tr[m]? with
        | some (_, SEv.fault ..) => true
        | _ => false

/-- The steps of the environment and the hardware a fault-free run that stands for a run with faults must take alike, in
    order: those of `envSeq` but its faults of memory, the write-backs of the cache, and the window hand-ons (`giveWin`:
    a fault step may stand where one is taken, and a hand-on is history a `WindowOpen.transfer` rests on, as an outside
    grant/share is named in B's `envUpTo`) (as A's and B's `envUpTo`). Not fixed: where these steps fall between the
    steps of the program, and the places of the program's own cells, but where a write of a confined party or a store of
    the host lands. A step of the environment after the first detection (of any context) is not compared: from there the
    contexts follow the fault logic of the program and the environment answers it. -/
def envMasked (tr : STrace) : List SEv :=
  tr.filterMap fun p => match p.2 with
    | .outside .. | .crash | .crashWarm | .glitch .. | .glitchPc .. | .evict _ | .evictTorn .. | .giveWin .. => some p.2
    | _ => none


/-- The region of the program the byte `a` lies in before step `i`, and the offset of the byte in it. A region is named
    by the context that made it and how many it made before, as a run of A can name its cell too; private memory of the
    image has no name. -/
def cellAt (img : SImage) (tr : STrace) (i a : Nat) : Option ((Nat × Nat) × Nat) :=
  let made (j : Nat) : Option (Nat × Nat × Nat) := match tr.op img j, (tr.thread j).bind (tr.ctx img j) with
    | some (.alloc b s _ kd _ _), some c => if kd = privateKind then none else some (c, b, s)
    | _, _ => none
  (List.range i).reverse.findSome? fun j => (made j).bind fun q =>
    if q.2.1 ≤ a ∧ a < q.2.1 + q.2.2 then
      some ((q.1, (List.range j).countP fun m => (made m).any (·.1 == q.1)), a - q.2.1)
    else none

/-- What the threads of context `c` store into regions of the program, in order: region and offset, value. A fault may
    hit the word after a correct store, so what a party reads there is not compared. -/
def stores (img : SImage) (tr : STrace) (c : Nat) : List (((Nat × Nat) × Nat) × Nat) :=
  (List.range tr.length).filterMap fun i => match tr.access img i with
    | some a => if a.writes = true ∧ tr.ctx img i a.thread = some c then
        (cellAt img tr i a.addr).map fun q => (q, a.value) else none
    | none => none

/-- Faults are masked on S: with the declared bound `k` and detection point `p`, every run with at most `k` faults has a
    fault-free run in which every context sent, received and stored what it did, in order: exactly that when no context
    detected
    a fault, and at least what it did up to the first point at which some context detected one after one came.
    The fault-free run takes the steps `envMasked` lists of the run, in that order (not where they fall between the
    steps of the program), up to that detection (all of them when none came): after it the contexts follow the fault
    logic of the program and the environment answers what they do. As in A and B, no fault-free run marks the
    detection point, so it detects faults only. -/
def FaultsMasked (img : SImage) (os : Os) (hw : SHw) : Prop :=
  (∀ k pt, img.decl.faults = some (k, some pt) → ∀ tr, Runs img os hw tr → faultsIn tr = 0 →
    ∀ i, tr.op img i ≠ some (.mark pt)) ∧
  ∀ k p, img.decl.faults = some (k, p) → ∀ tr, Runs img os hw tr → faultsIn tr ≤ k →
    ∃ tr', Runs img os hw tr' ∧ faultsIn tr' = 0 ∧
      match p.bind (detection img tr) with
        | some n => envMasked (tr.take (n + 1)) <+: envMasked tr' ∧
          ∀ c, exchanges img (tr.take n) c <+: exchanges img tr' c ∧ stores img (tr.take n) c <+: stores img tr' c
        | none => envMasked tr' = envMasked tr ∧
          ∀ c, exchanges img tr c = exchanges img tr' c ∧ stores img tr c = stores img tr' c

/-- A link: channel `ch₁` of program `a` joined to channel `ch₂` of program `b`, with the wire contexts: `c₂` is the
    context of `b` the wire names for messages `a` sends (as `Wire.dst` on A and B), `c₁` that of `a` for messages `b`
    sends; every wiring names both. An uncoupled context choice makes more receipts forgeable: the universal clauses get
    stronger, the extension clauses (∃ a run) weaker; the goal quantifies over all wirings, so the coupled ones, in
    which the named contexts are those the receiving threads stand in, carry the full guarantee. No coupling premise is
    put on `DualLink`/`CallersBelow`, which would weaken every clause. -/
structure SLink where
  a : Nat
  ch₁ : Nat
  b : Nat
  ch₂ : Nat
  c₁ : Nat
  c₂ : Nat
/-- The wire context of link end `e` of link `l`: the context of the receiving program the wire
    names for this direction (`c₂` for sends from `l.a`, `c₁` for sends from `l.b`). Under `DualLink` the two ends
    are distinct (one channel cannot have `side` and `!side`), so `(e.1, e.2.1)` tells the direction there. -/
def SLink.dstOf (l : SLink) (e : Nat × Nat × Nat × Nat) : Nat :=
  if e.1 = l.a ∧ e.2.1 = l.ch₁ then l.c₂ else l.c₁
/-- The two ends of a link, each with its program, channel, peer program and peer channel. -/
def SLink.ends (l : SLink) : List (Nat × Nat × Nat × Nat) := [(l.a, l.ch₁, l.b, l.ch₂), (l.b, l.ch₂, l.a, l.ch₁)]
/-- The two programs of a link declare its session dually (same transitions, opposite sides), and the link
    respects labels, as A's `LinksFlow`: each sending channel's level flows into the peer's arrival label. -/
def DualLink (imgs : Nat → SImage) (l : SLink) : Prop :=
  ∃ q q' side ts, (imgs l.a).decl.session l.ch₁ = some (q, side, ts) ∧
    (imgs l.b).decl.session l.ch₂ = some (q', !side, ts) ∧
    LFlows ((imgs l.a).decl.channelLevel l.ch₁) ((imgs l.b).decl.qlabel l.ch₂) ∧
    LFlows ((imgs l.b).decl.channelLevel l.ch₂) ((imgs l.a).decl.qlabel l.ch₁)
/-- At most one link out of each (program, channel), as A's `DualSessions` keeps one wire out of each
    program and channel; feeding a channel from several links stays allowed. -/
def SourceUnique (w : List SLink) : Prop :=
  ∀ l ∈ w, ∀ l' ∈ w, ∀ e ∈ l.ends, ∀ e' ∈ l'.ends,
    e.1 = e'.1 → e.2.1 = e'.2.1 → e = e'
/-- The step at `i` of a trace outputs `v` on channel `ch`. -/
def SendsOn (img : SImage) (tr : STrace) (i ch v : Nat) : Prop := ∃ k q, tr.output img i k ch q v
/-- The call at `j` of a trace gives thread `k` the value `v` as an answer to the question `q`: a signal that ends the
    wait (`SEv.intr`, `-EINTR`) brings no message. -/
def Receives (img : SImage) (tr : STrace) (j k q v : Nat) : Prop :=
  ∃ l, tr.input img j k q l v ∧ ∀ s, tr[j]? ≠ some (s, SEv.intr k)
/-- Some thread receives the value `v` at the call at `j` on the linked channel `ch`. -/
def RecvsOn (img : SImage) (tr : STrace) (j ch v : Nat) : Prop := ∃ k, Receives img tr j k ch v
/-- The links go up from lower to higher programs with the caller below, each end declaring the session
    dually (side `false` at the lower program, side `true` at the higher, the same transitions), as A's and
    B's ranked wirings with dual sessions: no cycle of callers waits on itself. -/
def CallersBelow (imgs : Nat → SImage) (w : List SLink) : Prop :=
  ∀ l ∈ w, l.a < l.b ∧ ∃ q q' ts, (imgs l.a).decl.session l.ch₁ = some (q, false, ts) ∧
    (imgs l.b).decl.session l.ch₂ = some (q', true, ts)
/-- Thread `k` at step `j` of trace `tr` stands in context `c` of its image. -/
def ThreadCtxAt (img : SImage) (tr : STrace) (j k c : Nat) : Prop :=
  ∃ s ev t, tr[j]? = some (s, ev) ∧ s.threads k = some t ∧ img.decl.ctxOf t.entry = some c
/-- A system run: a run of each program (a link to an index outside the system has no program behind it: its trace is
    empty and it delivers nothing), and a delivery of linked sends: every delivered send arrives as a receipt on the
    peer channel (of the same value where the receiving program's hardware carries `authenticLink`), sends on one
    channel arrive in order and with no gap only where that row holds at the receiver (a send on the channel whose
    receiver carries it arrives only after every earlier send on it, and later), every receipt on a linked channel by a
    thread standing in the wire's context (`SLink.dstOf`, static in the wiring as `Wire.dst` on A and B) is a delivered
    send where that row holds at the receiver (receipts by other contexts may be forged, as on A and B; under that row
    one receipt index binds at most one send), and the system ran in one causal order (`rank`): each program's steps in
    trace order and every delivered send before its receipt (as in A and B). -/
def SysRun (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink)
    (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) : Prop :=
  (∀ k, k < n → Runs (imgs k) (oss k) (hws k) (trs k)) ∧ (∀ k, n ≤ k → trs k = [] ∧ ∀ i, dlv k i = none) ∧
  (∀ l ∈ w, ∀ e ∈ l.ends,
    (∀ i j v, dlv e.1 i = some j → SendsOn (imgs e.1) (trs e.1) i e.2.1 v →
      ∃ v', RecvsOn (imgs e.2.2.1) (trs e.2.2.1) j e.2.2.2 v' ∧
        ((hws e.2.2.1).authenticLink = true → v' = v)) ∧
    (∀ i i' j' v v', i < i' → SendsOn (imgs e.1) (trs e.1) i e.2.1 v → SendsOn (imgs e.1) (trs e.1) i' e.2.1 v' →
      dlv e.1 i' = some j' → (hws e.2.2.1).authenticLink = true →
        ∃ j, dlv e.1 i = some j ∧ j < j') ∧
    (∀ j v, RecvsOn (imgs e.2.2.1) (trs e.2.2.1) j e.2.2.2 v → (hws e.2.2.1).authenticLink = true →
      (∀ k ps, (trs e.2.2.1).input (imgs e.2.2.1) j k e.2.2.2 ps v →
        ThreadCtxAt (imgs e.2.2.1) (trs e.2.2.1) j k (SLink.dstOf l e) →
        ∃ i, dlv e.1 i = some j ∧ SendsOn (imgs e.1) (trs e.1) i e.2.1 v)) ∧
    (∀ l' ∈ w, ∀ e' ∈ l'.ends, e.2.2.1 = e'.2.2.1 → e.2.2.2 = e'.2.2.2 →
      (hws e.2.2.1).authenticLink = true →
      ∀ i i' j, dlv e.1 i = some j → dlv e'.1 i' = some j → e.1 = e'.1 ∧ i = i')) ∧
  ∃ rank : Nat → Nat → Nat, (∀ k i j, k < n → i < j → j < (trs k).length → rank k i < rank k j) ∧
    ∀ l ∈ w, ∀ e ∈ l.ends, ∀ i j v, dlv e.1 i = some j → SendsOn (imgs e.1) (trs e.1) i e.2.1 v →
      rank e.1 i < rank e.2.2.1 j
/-- The session steps (direction, question) walk the transitions `ts` (state, direction, question, next state) from the
    first state to the last: existential, so a state and question with several transitions may go on by any. -/
inductive SessionWalks (ts : List (Nat × Bool × Nat × Nat)) : Nat → List (Bool × Nat) → Nat → Prop where
  | nil (s : Nat) : SessionWalks ts s [] s
  | step {s : Nat} {d : Bool} {q s' : Nat} {rest : List (Bool × Nat)} {z : Nat} :
      (s, d, q, s') ∈ ts → SessionWalks ts s' rest z → SessionWalks ts s ((d, q) :: rest) z
/-- Step `i` of a trace is a crash, cold or warm. -/
def crashAt (tr : STrace) (i : Nat) : Bool :=
  match tr[i]? with
  | some (_, .crash) | some (_, .crashWarm) => true
  | _ => false
/-- The question of the send at step `i` of a trace, if it outputs on channel `ch`. -/
def sentAt (img : SImage) (tr : STrace) (ch i : Nat) : Option Nat :=
  match tr[i]? with
  | some (_, .call _ n args _ _) => (img.io.output n args).bind fun o => if o.1 = ch then some o.2.1 else none
  | _ => none
/-- The step of the peer whose send on the link of end `e` arrives at step `i`, if any. -/
def arrivalAt (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) (e : Nat × Nat × Nat × Nat)
    (i : Nat) : Option Nat :=
  (List.range (trs e.2.2.1).length).find? fun i' =>
    dlv e.2.2.1 i' == some i && (sentAt (imgs e.2.2.1) (trs e.2.2.1) e.2.2.2 i').isSome
/-- The session steps the end `e` sees from its step `i` on, before its step `m`: its sends in its direction, the
    arrivals of the peer's sends in the other, each with the question its sender gave. -/
def endStretch (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat)
    (e : Nat × Nat × Nat × Nat) (side : Bool) (i m : Nat) : List (Bool × Nat) :=
  ((List.range m).drop i).filterMap fun n => match sentAt (imgs e.1) (trs e.1) e.2.1 n with
    | some q => some (side, q)
    | none => ((arrivalAt imgs trs dlv e n).bind (sentAt (imgs e.2.2.1) (trs e.2.2.1) e.2.2.2)).map fun q => (!side, q)
/-- From its step `i₀` on, before its step `i`, the end `e` has not crashed and has seen every session of its link
    complete: what it saw walks from state `0` to state `0` (a message its peer sent and lost is not seen). -/
def SeesDone (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) (e : Nat × Nat × Nat × Nat)
    (i₀ i : Nat) : Prop :=
  i₀ ≤ i ∧ i ≤ (trs e.1).length ∧ (∀ m, i₀ < m → m < i → crashAt (trs e.1) m = false) ∧
    ∃ q side ts, (imgs e.1).decl.session e.2.1 = some (q, side, ts) ∧
      SessionWalks ts 0 (endStretch imgs trs dlv e side i₀ i) 0
/-- No message of the link of end `e` sent before the cut at steps `i` of its program and `j` of its peer arrives after
    it, nor the other way round. -/
def Uncrossed (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) (e : Nat × Nat × Nat × Nat)
    (i j : Nat) : Prop :=
  ∀ i' j', (dlv e.1 i' = some j' ∧ (sentAt (imgs e.1) (trs e.1) e.2.1 i').isSome) ∨
    (dlv e.2.2.1 j' = some i' ∧ (sentAt (imgs e.2.2.1) (trs e.2.2.1) e.2.2.2 j').isSome) → (i' < i ↔ j' < j)
/-- Steps `i` of the program of end `e` and `j` of its peer are a clean cut of the link (as in A and B), which no
    message crosses: each is the start or a crash of its program (`fresh`), or, after a clean cut, one is a crash and
    the other end lives on and has seen every session since complete (`again` where `e` does, `peer` its peer). -/
inductive CleanCut (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat)
    (e : Nat × Nat × Nat × Nat) : Nat → Nat → Prop where
  | fresh {i j : Nat} : (i = 0 ∨ crashAt (trs e.1) i = true) → (j = 0 ∨ crashAt (trs e.2.2.1) j = true) →
      Uncrossed imgs trs dlv e i j → CleanCut imgs trs dlv e i j
  | again {i₀ j₀ i j : Nat} : CleanCut imgs trs dlv e i₀ j₀ → SeesDone imgs trs dlv e i₀ i → j₀ ≤ j →
      crashAt (trs e.2.2.1) j = true → Uncrossed imgs trs dlv e i j → CleanCut imgs trs dlv e i j
  | peer {i₀ j₀ i j : Nat} : CleanCut imgs trs dlv e i₀ j₀ → i₀ ≤ i → crashAt (trs e.1) i = true →
      SeesDone imgs trs dlv (e.2.2.1, e.2.2.2, e.1, e.2.1) j₀ j → Uncrossed imgs trs dlv e i j →
      CleanCut imgs trs dlv e i j
/-- Before its step `m` the end `e` knows of no crash after the cut `(i, j)`: it has not crashed itself and has received
    no message its peer sent after a crash of the peer (the surviving end sees a crash only there). -/
def Unaware (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) (e : Nat × Nat × Nat × Nat)
    (i j m : Nat) : Prop :=
  ∀ m', m' < m → (i < m' → crashAt (trs e.1) m' = false) ∧
    ∀ i' c, i ≤ m' → arrivalAt imgs trs dlv e m' = some i' → j < c → c < i' → crashAt (trs e.2.2.1) c = false
/-- No crash has touched the session the ends of the link of `e` stand in (as in A and B): neither end crashed after its
    side of some clean cut. -/
def SessionWhole (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat)
    (e : Nat × Nat × Nat × Nat) : Prop :=
  ∃ i j, CleanCut imgs trs dlv e i j ∧ (∀ i', i < i' → crashAt (trs e.1) i' = false) ∧
    ∀ j', j < j' → crashAt (trs e.2.2.1) j' = false
/-- The session is complete as end `e` sees it: the walk from the last clean cut to the end of the traces stands in
    state `0` (as B's `SessionDoneB`). -/
def SessionDone (imgs : Nat → SImage) (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat)
    (e : Nat × Nat × Nat × Nat) : Prop :=
  ∃ i j, CleanCut imgs trs dlv e i j ∧ (∀ i' j', CleanCut imgs trs dlv e i' j' → i' ≤ i) ∧
    SeesDone imgs trs dlv e i (trs e.1).length
/-- Thread `t` advances at step `i` of a trace: a system call of it that reaches the outside or starts or ends a
    thread (as `Advances`), or an instruction or system call of it that realises a synchronising operation of
    the language, a give only of a region the party has no window onto yet. -/
def AdvancesAt (img : SImage) (os : Os) (hw : SHw) (tr : STrace) (i t : Nat) : Prop :=
  (∃ s n args r ps, tr[i]? = some (s, SEv.call t n args r ps) ∧ ((img.io.output n args).isSome ∨
    (img.io.input n args).isSome ∨ (os.spawn s.hist n args).isSome ∨ os.exits n = true)) ∨
  ∃ o, tr.thread i = some t ∧ tr.op img i = some o ∧
    o.synchronizes (fun pt => img.decl.outside pt && !img.decl.device pt) = true ∧
    ∀ pt base keep w, o = .give pt base keep w → ¬ WindowOpen tr img hw pt base i false
/-- Thread `t` of program `k` stands as `th` at the end of its trace: in the state after the trace's last step
    (the start where the trace is empty). -/
def AtEndS (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (trs : Nat → STrace) (k t : Nat)
    (th : Thread) : Prop :=
  ∃ s, SRun (imgs k) (oss k) (hws k) (SState.start (oss k)) (trs k) s ∧ s.threads t = some th
/-- Thread `t` of program `k` is under a pending stop at the end of its trace: in the state after
    the trace's last step it stands signalled (it executes nothing and ends at its `stopNow`, as a
    context forced out is `ended` on A). -/
def PendingAtEndS (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (trs : Nat → STrace)
    (k t : Nat) : Prop :=
  ∃ s, SRun (imgs k) (oss k) (hws k) (SState.start (oss k)) (trs k) s ∧
    t ∈ s.stopping.map Prod.fst
/-- Thread `t` of program `k` waits at the end of the traces for a linked message from program `k'`: it is at a
    system call that asks the question of a channel linked from `k'`, and every send of `k'` on that link has
    arrived already (`dlv`), so nothing is there for it to receive, in any round of the session. -/
def WaitsOnS (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (w : List SLink) (trs : Nat → STrace)
    (dlv : Nat → Nat → Option Nat) (k k' t : Nat) : Prop :=
  ∃ th q, AtEndS imgs oss hws trs k t th ∧ th.done = false ∧
    (imgs k).code th.rip = some .syscall ∧ (imgs k).io.input (th.reg .rax) th.args = some q ∧
    ∃ lk ∈ w, ∃ e ∈ lk.ends, e.1 = k ∧ e.2.1 = q ∧ e.2.2.1 = k' ∧
      ∀ i v, SendsOn (imgs k') (trs k') i e.2.2.2 v → (dlv k' i).isSome
/-- Thread `t` of program `k` stands at the input of channel `q`, the receiving channel of link end `e` from `k'`
    (whether or not every send of `k'` has arrived: a lost send stays expected). On S any thread of the receiving
    program may take an input on the channel; the wire context (`SLink.dstOf`) decides only which receipts are authentic
    (`SysRun`), not who awaits. Expected on S is a send over any link that feeds the waiting member's channel (an input
    takes from all of them; A and B have one feeder per question by `DualSessions`). -/
def WaitsOnSQ (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (w : List SLink)
    (trs : Nat → STrace) (k k' t q : Nat) (lk : SLink) (e : Nat × Nat × Nat × Nat) : Prop :=
  ∃ th, AtEndS imgs oss hws trs k t th ∧ th.done = false ∧
    (imgs k).code th.rip = some .syscall ∧ (imgs k).io.input (th.reg .rax) th.args = some q ∧
    lk ∈ w ∧ e ∈ lk.ends ∧ e.1 = k' ∧ e.2.2.1 = k ∧ e.2.2.2 = q
/-- A send on link end `e` of link `lk` at step `i` of chain step `t` is *expected* by waiting
    thread `kt` of the receiving program from `t₀` on if at some chain step `t' ≥ t₀` that thread
    waits (`WaitsOnSQ`) on the receiving channel of `e`. The excuses are those of A and B (`SystemKept` below), never
    a loss of a send no member's waiting channel is fed by, nor a crash elsewhere. -/
def ExpectedSendS (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (w : List SLink)
    (trs : Nat → Nat → STrace) (t₀ t i : Nat) (lk : SLink) (e : Nat × Nat × Nat × Nat) (v kt : Nat) : Prop :=
  lk ∈ w ∧ e ∈ lk.ends ∧ SendsOn (imgs e.1) (trs t e.1) i e.2.1 v ∧
  ∃ t', t₀ ≤ t' ∧ WaitsOnSQ imgs oss hws w (trs t') e.2.2.1 e.1 kt e.2.2.2 lk e
/-- An infinite chain of system runs: each is a system run, and from one to the next exactly one program's
    trace grows by one step while the others stay and every delivery stays. -/
def SysChainS (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink)
    (trs : Nat → Nat → STrace) (dlvs : Nat → Nat → Nat → Option Nat) : Prop :=
  ∀ t, SysRun imgs oss hws n w (trs t) (dlvs t) ∧ (∀ k i j, dlvs t k i = some j → dlvs (t + 1) k i = some j) ∧
    ∃ k p, k < n ∧ trs (t + 1) k = trs t k ++ [p] ∧ ∀ k', k' ≠ k → trs (t + 1) k' = trs t k'
/-- Thread `th` of program `k` can step next in the system: some system run extends the traces by one step of
    it in program `k` alone, keeping every delivery. -/
def EnabledSysS (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink)
    (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) (k th : Nat) : Prop :=
  ∃ trs' dlv' p, SysRun imgs oss hws n w trs' dlv' ∧ (∀ k i j, dlv k i = some j → dlv' k i = some j) ∧
    trs' k = trs k ++ [p] ∧ (∀ k', k' ≠ k → trs' k' = trs k') ∧ p.2.thread = some th
/-- A strongly fair chain of system runs: a thread that can step again and again does step again and again,
    a thread whose buffer holds a store at the end of its program's trace has it drain later (or the program
    crashes, or the buffer empties otherwise: a stop drains it), and an issued flush completes later (or the
    program crashes), thread by thread, as `Fair` asks of one run. There is no delivery duty: a loss is the absence of
    every delivery of the send in the chain (on A it is a step of its own, and `BufferFair` demands delivery or it). -/
def FairSysS (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink)
    (trs : Nat → Nat → STrace) (dlvs : Nat → Nat → Nat → Option Nat) : Prop :=
  (∀ k th, k < n → (∀ t, ∃ t', t ≤ t' ∧ EnabledSysS imgs oss hws n w (trs t') (dlvs t') k th) →
    ∀ t, ∃ t' p, t ≤ t' ∧ trs (t' + 1) k = trs t' k ++ [p] ∧ p.2.thread = some th) ∧
  (∀ k t th, k < n → (∀ s, SRun (imgs k) (oss k) (hws k) (SState.start (oss k)) (trs t k) s →
      ∃ u, s.threads th = some u ∧ u.buf ≠ []) →
    ∃ t' p, t ≤ t' ∧ trs (t' + 1) k = trs t' k ++ [p] ∧
      ((∃ q, p.2 = .drain th q) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨
        ∀ s, SRun (imgs k) (oss k) (hws k) (SState.start (oss k)) (trs (t' + 1) k) s →
          ∀ u, s.threads th = some u → u.buf = [])) ∧
  ∀ k t th a, k < n → (∀ s, SRun (imgs k) (oss k) (hws k) (SState.start (oss k)) (trs t k) s →
      (th, a) ∈ s.flushing) →
    ∃ t' p, t ≤ t' ∧ trs (t' + 1) k = trs t' k ++ [p] ∧ (p.2 = .flushDone th a ∨ p.2 = .crash ∨ p.2 = .crashWarm)
/-- The system run `trs'` extends `trs`: every delivery is kept, and no step after the ends of the traces is a crash, a
    fault or a glitch. -/
def SysExtends (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink)
    (trs : Nat → STrace) (dlv : Nat → Nat → Option Nat) (trs' : Nat → STrace) (dlv' : Nat → Nat → Option Nat) : Prop :=
  SysRun imgs oss hws n w trs' dlv' ∧ (∀ k' i j, dlv k' i = some j → dlv' k' i = some j) ∧ ∀ k', k' < n →
    trs k' <+: trs' k' ∧ ∀ (i : Nat) (s : SState), (trs k').length ≤ i → crashAt (trs' k') i = false ∧
      (∀ a v, (trs' k')[i]? ≠ some (s, SEv.fault a v)) ∧ (∀ q r v, (trs' k')[i]? ≠ some (s, SEv.glitch q r v)) ∧
      ∀ q r v npc fl, (trs' k')[i]? ≠ some (s, SEv.glitchPc q r v npc fl)
/-- The system kept on S: when every link is declared dually and label-respecting (`DualLink`), at most one link leaves
    each channel (`SourceUnique`), messages flow into the peer's arrival label (as A's `LinksFlow`) and, from every
    clean cut (`CleanCut`) up to the first crash an end knows of (`Unaware`), walk the session from its start state, as
    each end sees them (as in A and B), where both ends' hardware carries `authenticLink`; and when moreover the links
    go up from lower to higher programs, in a system run without a crash a thread that has not exited and is not under a
    pending stop (in the state after the last step of its trace) advances again in an extension that keeps every
    delivery, with no crash, fault or glitch from there on, unless it waits on a link whose every send has arrived
    (`WaitsOnS`); and, after crashes too, every group of threads that each wait on a link from another member's program
    (as A's and B's groups; a member under a pending stop counts neither as a waiter nor as the advancing member, and a
    group of such members only is none), over links whose sessions no crash touched (`SessionWhole`), has a member that
    advances in such an extension; and, as in A and B, on every fair infinite chain of system runs (`FairSysS`,
    scheduler fairness only) no group of threads waits for ever at a point from which no member crashes, no sender of a
    message feeding a waiting member's thread and channel crashes from its sending, no such expected message is ever
    lost (of those no clean cut of their link follows) and every awaited link is `SessionWhole`, each for a linked
    message from another member's program that no longer comes (signals that end the wait again and again are no
    messages, `Receives`) or over a link whose session is not complete (`SessionDone`) and whose other end has ended for
    ever (the context the wire names in that program has a thread and every thread in it has ended, from `t₀` on, as A's
    `ended x.dst`); on S an input takes from every link feeding its channel, so a loss on any such link counts as the
    loss of an expected send. -/
def SystemKept (imgs : Nat → SImage) (oss : Nat → Os) (hws : Nat → SHw) (n : Nat) (w : List SLink) : Prop :=
  (((∀ l ∈ w, DualLink imgs l) ∧ SourceUnique w) → ∀ trs dlv, SysRun imgs oss hws n w trs dlv →
    (∀ l ∈ w, (hws l.a).authenticLink = true → (hws l.b).authenticLink = true →
      ∀ e ∈ l.ends, ∀ q side ts, (imgs e.1).decl.session e.2.1 = some (q, side, ts) →
      ∀ i j m, CleanCut imgs trs dlv e i j → Unaware imgs trs dlv e i j m →
        ∃ z, SessionWalks ts 0 (endStretch imgs trs dlv e side i m) z) ∧
    (∀ l ∈ w, ∀ e ∈ l.ends, ∀ i j v, dlv e.1 i = some j →
      SendsOn (imgs e.1) (trs e.1) i e.2.1 v →
      LFlows ((imgs e.1).decl.channelLevel e.2.1) ((imgs e.2.2.1).decl.qlabel e.2.2.2)) ∧
    ((∀ k i, crashAt (trs k) i = false) → CallersBelow imgs w → ∀ k t th s, k < n →
      SRun (imgs k) (oss k) (hws k) (SState.start (oss k)) (trs k) s → s.threads t = some th → th.done = false →
      t ∉ s.stopping.map Prod.fst →
      (∃ k', WaitsOnS imgs oss hws w trs dlv k k' t) ∨
      ∃ trs' dlv', SysExtends imgs oss hws n w trs dlv trs' dlv' ∧
        ∃ i, (trs k).length ≤ i ∧ AdvancesAt (imgs k) (oss k) (hws k) (trs' k) i t) ∧
    (CallersBelow imgs w → ∀ g : List (Nat × Nat), g ≠ [] →
      (∀ p ∈ g, p.1 < n ∧ (PendingAtEndS imgs oss hws trs p.1 p.2 ∨
        ∃ p' ∈ g, WaitsOnS imgs oss hws w trs dlv p.1 p'.1 p.2)) ∧
      (∃ p ∈ g, ¬ PendingAtEndS imgs oss hws trs p.1 p.2) →
      (∀ lk ∈ w, ∀ p ∈ g, ∀ p' ∈ g, WaitsOnS imgs oss hws [lk] trs dlv p.1 p'.1 p.2 →
        PendingAtEndS imgs oss hws trs p.1 p.2 ∨ ∀ e ∈ lk.ends, SessionWhole imgs trs dlv e) →
      ∃ trs' dlv', SysExtends imgs oss hws n w trs dlv trs' dlv' ∧
        ∃ p ∈ g, ∃ i, (trs p.1).length ≤ i ∧ AdvancesAt (imgs p.1) (oss p.1) (hws p.1) (trs' p.1) i p.2)) ∧
  (CallersBelow imgs w → ∀ trs dlvs, SysChainS imgs oss hws n w trs dlvs →
    FairSysS imgs oss hws n w trs dlvs →
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Nat)), g ≠ [] ∧
      (∀ s, t₀ ≤ s → ∀ p ∈ g, ∀ i, (trs t₀ p.1).length ≤ i → crashAt (trs s p.1) i = false) ∧
      (∀ t l e i v kt, (e.2.2.1, kt) ∈ g →
        ExpectedSendS imgs oss hws w trs t₀ t i l e v kt →
        (∀ t' i' j', CleanCut imgs (trs t') (dlvs t') e i' j' → i' ≤ i) →
        (∀ s i', t ≤ s → (trs t e.1).length ≤ i' → crashAt (trs s e.1) i' = false) ∧
        (∃ t', (dlvs t' e.1 i).isSome)) ∧ ∀ p ∈ g, p.1 < n ∧
      ((∃ p' ∈ g, (∀ t j q v, t₀ ≤ t → (trs t₀ p.1).length ≤ j → Receives (imgs p.1) (trs t p.1) j p.2 q v →
          ¬ ∃ lk ∈ w, ∃ e ∈ lk.ends, e.1 = p.1 ∧ e.2.1 = q ∧ e.2.2.1 = p'.1) ∧
        (∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnS imgs oss hws w (trs t') (dlvs t') p.1 p'.1 p.2) ∧
        ∀ lk ∈ w, ∀ t, t₀ ≤ t → WaitsOnS imgs oss hws [lk] (trs t) (dlvs t) p.1 p'.1 p.2 →
          ∀ e ∈ lk.ends, SessionWhole imgs (trs t) (dlvs t) e) ∨
      (∃ lk ∈ w, ∃ e ∈ lk.ends, e.1 = p.1 ∧ (∀ t j v, t₀ ≤ t → (trs t₀ p.1).length ≤ j →
          ¬ Receives (imgs p.1) (trs t p.1) j p.2 e.2.1 v) ∧
        (∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnS imgs oss hws [lk] (trs t') (dlvs t') p.1 e.2.2.1 p.2) ∧
        (¬ ∃ t₁, ∀ t, t₁ ≤ t → SessionDone imgs (trs t) (dlvs t) e) ∧
        ∀ t, t₀ ≤ t → SessionWhole imgs (trs t) (dlvs t) e ∧ ∀ s, SRun (imgs e.2.2.1) (oss e.2.2.1) (hws e.2.2.1)
          (SState.start (oss e.2.2.1)) (trs t e.2.2.1) s →
            (∃ th u, s.threads th = some u ∧ (imgs e.2.2.1).decl.ctxOf u.entry = some (lk.dstOf e)) ∧
            ∀ th u, s.threads th = some u → (imgs e.2.2.1).decl.ctxOf u.entry = some (lk.dstOf e) →
              u.done = true)))

end Gabbro.Core.S
