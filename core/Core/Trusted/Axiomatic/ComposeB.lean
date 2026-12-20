module

public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Runs.Compose

/-
  Programs running together over links, each as an execution of B, without machine A. The executions of the
  programs are tied by deliveries through a buffer: a send on a linked channel arrives, if at all, as an
  answer of the wire's question at the wire's context that has not ended, with the message's question and
  the label the receiver declares (its payload may be corrupted in flight), and the same send may arrive
  more than once (the delivery relation `dlv`, not a function, binds each extra arrival as a duplicate of
  the one send). Where the receiving program's
  hardware chooses the catalogue row `authenticLink` (`auth`), the wire into it is restricted instead: the
  sends of one program over one wire arrive in the order sent, each exactly as sent and at most once
  (no duplicates), and every
  answer on a question a link feeds to its very context is such an arrival, so a link is authentic there
  while every other message of the outside stays free. Each end of a link sees the link as its sends on it
  and the arrivals over it, in the order of its own events, in stretches that begin only when both ends
  have crashed since the stretch before: a send
  that has not arrived ends its stretch, steps after a crash of one end alone are no stretch's steps (the
    surviving end cannot see the crash), and the first step (send or arrival) after crashes of both ends
    begins a new one; for `k`'s own send the peer crash that counts is its last crash before the send's
    arrival, or, when the send never arrives and so has no causal peer index, its last crash anywhere in
    its execution.
  Each end's view walks the session of the link; and, when the links go up a ranking of the programs:
  first (the extension clause), for every system execution in which every member of a group of
  contexts waits for a linked message from the program of another member, the executions extend --
  every send from the execution's end on arriving in the extension, nothing crashing -- until a
  member advances; this clause has no fairness premise and produces the arrivals itself. Secondly
  (the stuck clause), on fair chains (`SystemFairB = FairSysChainB`, scheduler fairness only --
  on B a loss is the absence of every delivery of the send in the chain, so there is no delivery
  duty in fairness) no group waits for ever at a point from which no member crashes, no sender of
  a message feeding a waiting member's context and question crashes from its sending, and no such
  expected message is ever lost, each for a linked message from another member's program that no
  longer comes, or from a program whose receiving context has ended for ever (eternal waiting is
  excused only by a crash of a member from `t₀` on, a crash of the sender of an expected send
  from its sending on, or the loss (at any time) of an expected send).
-/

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

/-- A delivery relation on B: `dlv k i j = true` means the send at event `i` of program `k` arrives at
    event `j` of the program its wire leads to. As a relation it binds every arrival to the send it
    duplicates: without `authenticLink` one send may arrive at many events; with it, exactly here, a send
    arrives at most once (the uniqueness clause of `SysExecB`). -/
abbrev DlvB := Nat → Nat → Nat → Bool

/-- The executions `xs` of `n` programs run together over the links `w`, the linked send at event `i` of
    program `k` arriving at event `j` of the program its wire leads to exactly when `dlv k i j = true`:
    each is an execution of its
    program (`E k`); a send arrives as an answer of its wire's question at its wire's context, which has not
    ended nor been forced out before the arrival (it may end after it), with its payload and the label the
    receiver declares (as any answer), or, without `authenticLink` at the receiver, with a corrupted
    payload, and the same send may arrive repeatedly, each arrival bound to it by `dlv`; where the receiver
    chooses `authenticLink`, two sends of one program over one wire arrive in the order sent, no send
    arrives twice and no arrival is of two sends, and every answer on a question that a link feeds is such
    an arrival; and the
    system ran in one causal order (`rank`): each program's events in the order of their indices, and every
    send before each of its arrivals (as the global runs of A are), so no arrival answers a send its own
    program makes only later. Read only under the goal's `DualSessions` premise: this definition does not itself
    state that a program has at most one wire per channel or that linked sessions are dual (`wireOf` takes
    the first wire on a channel), nor that the receiving context started since the last crash, which comes
    from each execution being an execution of its program (`E k`). -/
def SysExecB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Execution) (dlv : DlvB) : Prop :=
  (∀ k, k < n → E k (xs k)) ∧
  (∀ k i j, dlv k i j = true → k < n ∧ ∃ c m ch r a x, (xs k).event i = some (.send c m ch r a) ∧
    wireOf w k ch = some x ∧
    (∀ i' shp, i' < j → ((xs x.prog).event i' = some (.endCtx x.dst shp) ∨
      ∃ c₀ hs shp, (xs x.prog).event i' = some (.preempt c₀ x.dst hs shp)) →
      ∃ k', i' < k' ∧ k' < j ∧ (xs x.prog).event k' = some .crash) ∧
    ∃ m'', (xs x.prog).event j = some (.recv x.dst m'') ∧ m''.qid = x.qid ∧
      m''.label = qlabel x.prog x.qid ∧ (auth x.prog = true → m''.payload = m.payload)) ∧
  (∀ k i i' j j', dlv k i j = true → dlv k i' j' = true → sendWire w xs k i = sendWire w xs k i' → i < i' →
    (sendWire w xs k i).map (fun x => auth x.prog) = some true → j < j') ∧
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

/-- The first arrival at program `peer` of the send at event `i` of program `k`, if any: with duplicates
    the send's own arrival in the end view is its first one. -/
def sentArrival (xs : Nat → Execution) (dlv : DlvB) (k peer i : Nat) : Option Nat :=
  (List.range (xs peer).size).find? fun j => dlv k i j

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

open Classical in
/-- The session steps program `k` sees on link `l`, in the order of its events, segmented at the crashes
    of both ends that restart a session: a crash of `k` alone and the first arrival of a message the peer
    sent after a crash of the peer alone drop their steps (neither end can see the other's crash) until a
    step that follows crashes of both ends since the last segment begins a new stretch: an arrival of a
    message the peer sent after its crash, following a crash of `k`, or `k`'s own first send after a crash
    of `k` when the peer has crashed since the last segment, the crash last before this send's arrival
    (for a send that never arrives: the peer's last crash anywhere in its execution, there being no
    causal peer index to bound it; the caller sends first in a normal session);
    such a step is preceded by a marker (`none`) and kept as the new stretch's first step; and `k`'s first
    send that has not arrived ends its stretch (the step is kept, the rest dropped until such a step begins
    a new one), since a loss restarts neither end. -/
noncomputable def endViewSeg (l : Link) (xs : Nat → Execution) (dlv : DlvB) (k : Nat) :
    List (Option (Bool × Nat)) :=
  let (_, mine, peer, peerCh) := linkSide l k
  ((List.range (xs k).size).foldl (fun acc i =>
    let (out, stopped, lastReset, ownCrash) := acc
    match (xs k).event i with
    | some .crash => (out, true, lastReset, true)
    | _ => match endStep l xs dlv k i with
      | none => acc
      | some step =>
        let bc := (arrivalFrom xs dlv peer peerCh i).bind fun i' =>
          ((List.range i').filter fun c => match (xs peer).event c with | some .crash => true | _ => false).getLast?
        let pc := match sentArrival xs dlv k peer i with
          | some j => ((List.range j).filter fun c =>
              match (xs peer).event c with | some .crash => true | _ => false).getLast?
          | none => ((List.range (xs peer).size).filter fun c =>
              match (xs peer).event c with | some .crash => true | _ => false).getLast?
        if bc.any (fun cMax => lastReset.all (· < cMax)) && ownCrash then
          (out ++ [none, some step], false, bc, false)
        else if bc.any (fun cMax => lastReset.all (· < cMax)) then (out, true, lastReset, ownCrash)
        else if ownCrash && pc.any (fun cMax => lastReset.all (· < cMax)) &&
            (sentQid (xs k) mine i).isSome then
          (out ++ [none, some step], (sentArrival xs dlv k peer i).isNone, pc, false)
        else if stopped then acc
        else if (sentQid (xs k) mine i).isSome && (sentArrival xs dlv k peer i).isNone then
          (out ++ [some step], true, lastReset, ownCrash)
        else (out ++ [some step], false, lastReset, ownCrash)) ([], false, none, false)).1

/-- Context `c` of program `k` waits at the end of `x` for a linked message from program `k'`: it has started in
    this start, has not ended since the last crash (as every context of `WaitingB` has not), and come to a
    take of a question that a link from `k'` feeds to `c` (`Feeds`, context-exact, as arrivals land only at
    the wire's `dst`), of which every answer since the last crash is one it has taken (as `WaitingB`), in
    any round of the session. -/
def WaitsOnB (w : Wiring) (code : Code) (hw : Hw) (k k' : Nat) (x : Execution) (c : Ctx) : Prop :=
  ∃ evs u m q, x.StartedThisStart c ∧ x.NotEnded c ∧ x.EventsOf c evs ∧ Visits x code hw c (TCtl.init code c) evs u [] ∧
    u.owed = none ∧ code.instr u.pc = some (.take m q) ∧ w.Feeds k' k c (u.reg q) ∧
    ∀ j msg, x.event j = some (.recv c msg) → msg.qid = u.reg q → (∃ i, x.event i = some .crash ∧ Hb x j i) ∨
      ∃ j' msg', u.msg m = some (j', msg') ∧ (j' = j ∨ Hb x j j')

/-- Context `c` of program `k` waits at the end of `x` at question `qid` for a linked message
    from program `k'`: `WaitsOnB` with the waiting question named (`u.reg q = qid`). -/
def WaitsOnBQ (w : Wiring) (code : Code) (hw : Hw) (k k' : Nat) (x : Execution) (c qid : Ctx) : Prop :=
  ∃ evs u m q, x.StartedThisStart c ∧ x.NotEnded c ∧ x.EventsOf c evs ∧ Visits x code hw c (TCtl.init code c) evs u [] ∧
    u.owed = none ∧ code.instr u.pc = some (.take m q) ∧ u.reg q = qid ∧ w.Feeds k' k c qid ∧
    ∀ j msg, x.event j = some (.recv c msg) → msg.qid = u.reg q → (∃ i, x.event i = some .crash ∧ Hb x j i) ∨
      ∃ j' msg', u.msg m = some (j', msg') ∧ (j' = j ∨ Hb x j j')

/-- A send at event `i` of chain step `t` by program `k` over wire `x` is *expected* by waiting
    context `(x.prog, x.dst)` from `t₀` on if at some chain step `t' ≥ t₀` that context waits
    (`WaitsOnBQ`) at question `x.qid` for a linked message from `k`. Eternal waiting is excused
    only through such an expected send (its loss, or a crash of its sender from the sending on)
    or a crash of a group member from `t₀` on -- never through a loss or crash elsewhere. -/
def ExpectedSendB (w : Wiring) (codes : Nat → Code) (hws : Nat → Hw)
    (xs : Nat → Nat → Execution) (t₀ t k i : Nat) (x : Wire) : Prop :=
  sendWire w (xs t) k i = some x ∧
  ∃ t', t₀ ≤ t' ∧ WaitsOnBQ w (codes x.prog) (hws x.prog) x.prog k (xs t' x.prog) x.dst x.qid

/-- Nothing of the system executions `xs` is broken: no program crashes and every linked send arrived. -/
def SysIntactB (w : Wiring) (n : Nat) (xs : Nat → Execution) (dlv : DlvB) : Prop :=
  ∀ k i, k < n → (xs k).event i ≠ some .crash ∧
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
    `c` in program `k` alone, keeping every delivery. -/
def EnabledSysB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Execution)
    (dlv : DlvB) (k : Nat) (c : Ctx) : Prop :=
  ∃ ys dlv' e, SysExecB E qlabel auth n w ys dlv' ∧
    (∀ k i j, dlv k i j = true → dlv' k i j = true) ∧
    (xs k).Extends (ys k) ∧ (ys k).size = (xs k).size + 1 ∧ (∀ k', k' ≠ k → ys k' = xs k') ∧
    (ys k).event (xs k).size = some e ∧ e.ctx = c ∧ e.acts = true

/-- A strongly fair chain of system executions: a context that can act again and again does act again and
    again. -/
def FairSysChainB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Nat → Execution)
    (dlvs : Nat → DlvB) : Prop :=
  ∀ k c, k < n → (∀ t, ∃ t', t ≤ t' ∧ EnabledSysB E qlabel auth n w (xs t') (dlvs t') k c) →
    ∀ t, ∃ t' e, t ≤ t' ∧ (xs (t' + 1) k).event (xs t' k).size = some e ∧ e.ctx = c ∧ e.acts = true

/-- A chain of system executions is fair (`SystemFairB`): it is a strongly fair chain
    (`FairSysChainB`). On B there is no delivery duty in fairness: a loss is the absence of every
    delivery of the send in the chain, a fair network outcome here (as the discard is on A, where
    loss is its own step and `BufferFair` does require delivery or that step). The delivery duties
    on B live in the stuck clause (expected sends arrive, unless lost or an end crashed) and in
    the extension clause. -/
def SystemFairB (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat)
    (w : Wiring) (xs : Nat → Nat → Execution) (dlvs : Nat → DlvB) : Prop :=
  FairSysChainB E qlabel auth n w xs dlvs

/-- A system of `n` programs over links whose sessions they declare, in B: in every system execution, each
    end of every link sees the link walk its session in the stretches `endViewSeg` keeps; and, when the links
    go up a ranking of the programs, for every system execution in which every member of a group of contexts
    waits for a linked message from the program of another member, the executions extend, each program's
    own, with every earlier arrival kept, nothing crashing from the execution's end on, no fault or glitch
    and every send from there on arriving (a send still outstanding may arrive in the extension), until a
    member advances; the label of every delivered message flows into the label it arrives with; and, as in
    A, on every fair infinite chain (`SystemFairB`, which on B is scheduler fairness only) no group of
    contexts waits for ever at a point from which no member crashes, no sender of a message feeding a
    waiting member's context and question crashes from its sending, and no such expected message is
    ever lost, each for a linked message
    from another member's program that no longer comes, or from a program whose receiving context has ended
    for ever (eternal waiting excused only by loss of an awaited send or a crash of one of its ends).
    Read only under `DualSessions decls n w`: the session of a link is read from its a-end's declaration
    and asserted of both ends, which is the session of the link only when the two ends declare dual
    sessions and each channel carries one wire. -/
def SystemKeptB (E : Nat → Execution → Prop) (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw)
    (n : Nat) (w : Wiring) : Prop :=
  (∀ xs dlv, SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlv →
    (∀ l ∈ w, (hws l.a).authenticLink = true → (hws l.b).authenticLink = true →
      ∀ q ts, (decls l.a).session l.ch₁ = some (q, false, ts) →
      walksSessionStarts ts 0 (endViewSeg l xs dlv l.a) = true ∧ walksSessionStarts ts 0 (endViewSeg l xs dlv l.b) =
        true) ∧
    (w.Ranked → ∀ g : List (Nat × Ctx), g ≠ [] →
      (∀ p ∈ g, p.1 < n ∧ ∃ p' ∈ g, WaitsOnB w (codes p.1) (hws p.1) p.1 p'.1 (xs p.1) p.2) →
      ∃ ys dlv', SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w ys dlv' ∧
        (∀ k i, k < n → (xs k).size ≤ i → (ys k).event i ≠ some .crash ∧
          ((sendWire w ys k i).isSome → ∃ j, dlv' k i j = true)) ∧
        (∀ k, k < n → (xs k).Extends (ys k)) ∧
        (∀ k i j, dlv k i j = true → dlv' k i j = true) ∧
        (∀ k i, k < n → (xs k).size ≤ i → (∀ l v, (ys k).event i ≠ some (.fault l v)) ∧
          ∀ c pc r v h, (ys k).event i ≠ some (.glitch c pc r v h)) ∧
        ∃ p ∈ g, ∃ i, (xs p.1).size ≤ i ∧ (ys p.1).AdvancesIn (decls p.1).outside p.2 i)) ∧
  (∀ xs dlv, SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlv →
    ∀ k i j c m ch r a x, dlv k i j = true →
    (xs k).event i = some (.send c m ch r a) → wireOf w k ch = some x → Flows m.label ((decls x.prog).qlabel x.qid)) ∧
  (w.Ranked → ∀ xs dlvs, SysChainB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlvs →
    SystemFairB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlvs →
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
      (∀ t, t₀ ≤ t → ∀ p ∈ g, ∀ i, (xs t₀ p.1).size ≤ i → (xs t p.1).event i ≠ some .crash) ∧
      (∀ t k i x, (∃ p ∈ g, p.1 = x.prog ∧ p.2 = x.dst) →
        ExpectedSendB w codes hws xs t₀ t k i x →
        (∀ s i', t ≤ s → (xs t k).size ≤ i' → (xs s k).event i' ≠ some .crash) ∧
        (∃ t' j, dlvs t' k i j = true)) ∧ ∀ p ∈ g, p.1 < n ∧
      ((∃ p' ∈ g, (∀ t i msg, t₀ ≤ t → (xs t₀ p.1).size ≤ i → (xs t p.1).event i = some (.recv p.2 msg) →
          ¬ w.Feeds p'.1 p.1 p.2 msg.qid) ∧
        ∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnB w (codes p.1) (hws p.1) p.1 p'.1 (xs t' p.1) p.2) ∨
      (∃ p', (∀ t i msg, t₀ ≤ t → (xs t₀ p.1).size ≤ i → (xs t p.1).event i = some (.recv p.2 msg) →
          ¬ w.Feeds p' p.1 p.2 msg.qid) ∧
        (∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOnB w (codes p.1) (hws p.1) p.1 p' (xs t' p.1) p.2) ∧
        ∃ x ∈ w.out p.1, x.prog = p' ∧ ∀ t, t₀ ≤ t → ¬ (xs t p').NotEnded x.dst)))

end Gabbro.Core.Axiomatic
