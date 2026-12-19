module

public import Core.Trusted.Runs.Fair

/-
  Programs together, each on its own machine A. A link between `a` and `b` carries what `a` sends on a channel to a
  context of `b` as messages of a fixed question, and back, through a buffer of in-flight messages the environment
  may delay, reorder, duplicate, discard and corrupt (payload only, label fixed), a sender's crash retracting
  nothing already sent. Where the receiving program's hardware chooses the catalogue row `authenticLink`, the wire
  into it is restricted instead: no one else sends on its fed questions to the context the wire names, linked
  messages arrive in the order sent, exactly once and uncorrupted, while all else (every other message and write,
  every crash) stays free. Each link carries one session that both ends declare, `a` as side `false` and `b` as
  side `true`, from state `0`. Over every stretch that begins when both ends have crashed since the stretch before,
  no message was delivered between the later crash and the stretch and no message for the link is in flight at the
  stretch's start (a lost message ends a stretch), the messages over every authentic link walk its session from the
  start state; a stretch after a crash of one end alone is no session stretch, since the surviving end cannot see
  the crash. And, when the links go up a ranking (`Wiring.Ranked`), on fair system runs (`SystemFair`:
  fair per program and every buffered message delivered unless loss of that message or a crash of
  its sender or receiver ends the duty) no group of contexts waits for ever at a point from which
  no member crashes, no sender of an expected message crashes from its sending, and no expected
  message (feeding a waiting context and question) is ever lost, each for a linked message from
  another member or a program whose receiver has ended for ever (no cycle of waits; eternal
  waiting is excused only where an awaited message was lost or one of its ends crashed).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A link between program `a` and program `b` that speak one session: `a` sends on `ch₁` and its
    context `c₁` receives the answers as question `q₁`; `b` sends on `ch₂` and its context `c₂` receives
    as `q₂`. -/
structure Link where
  a : Nat
  b : Nat
  ch₁ : Nat
  c₁ : Ctx
  q₁ : Nat
  ch₂ : Nat
  c₂ : Ctx
  q₂ : Nat

/-- The links of a system of programs. -/
abbrev Wiring := List Link

/-- A wire out of a program: messages sent on `channel` arrive at context `to` of program `prog` as
    messages of `qid`. -/
structure Wire where
  channel : Nat
  prog : Nat
  dst : Ctx
  qid : Nat

/-- The wires out of program `k`. -/
def Wiring.out (w : Wiring) (k : Nat) : List Wire :=
  w.filterMap (fun l => if l.a = k then some ⟨l.ch₁, l.b, l.c₂, l.q₂⟩ else none) ++
    w.filterMap fun l => if l.b = k then some ⟨l.ch₂, l.a, l.c₁, l.q₁⟩ else none

/-- The question `q` of program `k` is fed by a link from `k'` to context `c`: `deliver` addresses only
    the wire's `dst`, so a wire to another context feeds no question of `c`. -/
def Wiring.Feeds (w : Wiring) (k' k : Nat) (c : Ctx) (q : Nat) : Prop :=
  ∃ x ∈ w.out k', x.prog = k ∧ x.dst = c ∧ x.qid = q

/-- The message a step of a program delivers over its wires `ws`: a send on a linked channel, readdressed. -/
def deliver (ws : List Wire) : Option CEv → Option (Nat × Ctx × Msg)
  | some (.act _ (some (.send _ m ch _ _)) _ _ _ _ _) =>
    (ws.find? fun x => x.channel == ch).map fun x => (x.prog, x.dst, { m with qid := x.qid })
  | _ => none

/-- The step of program `k` is no outside message on any question a link feeds to the very context it
    receives at: a forged answer to a fed question at another context of `k` stays an outside step. -/
def NotLinkedRecv (w : Wiring) (k : Nat) (e : Option CEv) : Prop :=
  ∀ c m, e = some (.env (.recv c m)) → ∀ k' x, x ∈ w.out k' → x.prog = k → x.dst = c → x.qid ≠ m.qid

/-- Only program `k` steps, with label `e`. -/
def only (k : Nat) (e : Option CEv) : Nat → Option CEv := fun k' => if k' = k then e else none

/-- The messages in flight between the programs: each entry is a delivered-to-be message
    `(sender, program, context, message)` a send on a linked channel put on the wire and no step has
    delivered, discarded or corrupted yet, in the order the sends inserted them. The sender index
    is part of the entry: a message's delivery duty (and its loss or an end's crash ending that
    duty) is about this sending, as `dlv` binds an arrival to its send on B and S. -/
abbrev Buffer := List (Nat × Nat × Ctx × Msg)

/-- One step of the system of `n` programs over a buffer of in-flight linked messages: one program
    steps (its own steps, including a send on a linked channel, which puts its message into the buffer
    instead of arriving at once), or the environment acts on the buffer alone.

The environment may delay a buffered message (by stepping other programs, or not at all), deliver the
buffered messages out of order, duplicate one, discard one and corrupt one's payload (its `qid` and
`label` stay), and a sender's crash does not retract what it already sent. Where the receiving
program's hardware chooses the catalogue row `authenticLink`, none of that is allowed on messages to
it: no forged answer on a fed question (`NotLinkedRecv`), deliveries in the order sent for each fed
`(program, context, question)`, exactly once and uncorrupted; a message to a context that never
receives stays in the buffer. -/
inductive SysStep (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw) (n : Nat) (w : Wiring) :
    (Nat → CSys) × Buffer → (Nat → Option CEv) → (Nat → CSys) × Buffer → Prop where
  | solo {u : Nat → CSys} {buf : Buffer} {k : Nat} {e : Option CEv} {v : CSys} :
      k < n → CStep (codes k) (decls k) (hws k) (u k) e v → deliver (w.out k) e = none →
      ((hws k).authenticLink = true → NotLinkedRecv w k e) →
      SysStep codes decls hws n w (u, buf) (only k e) (upd u k v, buf)
  | sendIns {u : Nat → CSys} {buf : Buffer} {k j : Nat} {e : Option CEv} {v : CSys} {c : Ctx} {m : Msg} :
      k < n → j < n → CStep (codes k) (decls k) (hws k) (u k) e v → deliver (w.out k) e = some (j, c, m) →
      SysStep codes decls hws n w (u, buf) (only k e) (upd u k v, buf ++ [(k, j, c, m)])
  | deliverBuf {u : Nat → CSys} {buf buf' : Buffer} {k j : Nat} {c : Ctx} {m : Msg} {v : CSys} :
      j < n → (k, j, c, m) ∈ buf → buf' = buf.erase (k, j, c, m) →
      ((hws j).authenticLink = true →
        buf.findIdx (fun z => z.2.1 = j ∧ z.2.2.1 = c ∧ z.2.2.2.qid = m.qid) =
          buf.findIdx (· = (k, j, c, m))) →
      (u j).ref.ended c = false →
      CStep (codes j) (decls j) (hws j) (u j)
        (some (.env (.recv c { m with label := (decls j).qlabel m.qid }))) v →
      SysStep codes decls hws n w (u, buf)
        (only j (some (.env (.recv c { m with label := (decls j).qlabel m.qid }))))
        (upd u j v, buf')
  | dup {u : Nat → CSys} {buf : Buffer} {x : Nat × Nat × Ctx × Msg} :
      x ∈ buf → (hws x.2.1).authenticLink = false →
      SysStep codes decls hws n w (u, buf) (fun _ => none) (u, buf ++ [x])
  | dropBuf {u : Nat → CSys} {buf buf' : Buffer} {x : Nat × Nat × Ctx × Msg} :
      x ∈ buf → buf' = buf.erase x → (hws x.2.1).authenticLink = false →
      SysStep codes decls hws n w (u, buf) (fun _ => none) (u, buf')
  | corrupt {u : Nat → CSys} {buf buf' : Buffer} {k j : Nat} {c : Ctx} {m m' : Msg} {idx : Nat} :
      buf[idx]? = some (k, j, c, m) → m'.qid = m.qid → m'.label = m.label →
      (hws j).authenticLink = false → buf' = buf.set idx (k, j, c, m') →
      SysStep codes decls hws n w (u, buf) (fun _ => none) (u, buf')
  | wait {u : Nat → CSys} {buf : Buffer} :
      SysStep codes decls hws n w (u, buf) (fun _ => none) (u, buf)

/-- Context `c` of program `k` waits for a linked message from program `k'`: it has started, has not ended
    (as every context of A's `Waiting` has not), and its next instruction takes a
    question a link from `k'` feeds to `c` (`Feeds`, context-exact, as `deliver` addresses only `dst`) with no
    message it has not taken yet (none at all, or only the one it took last, as A's `Waiting`), in any round of the
    session. -/
def WaitsOn (w : Wiring) (code : Code) (k k' : Nat) (u : CSys) (c : Ctx) : Prop :=
  ∃ m q, u.ref.started c = true ∧ u.ref.ended c = false ∧ code.instr (u.ctl c).pc = some (.take m q) ∧ (newestReceived
    u.ref c ((u.ctl c).reg q) = none ∨
    (u.ctl c).msg m = newestReceived u.ref c ((u.ctl c).reg q)) ∧ w.Feeds k' k c ((u.ctl c).reg q)

/-- From step `t₀` on, context `c` of program `k` waits for ever for a linked message from program `k'`: no
    message from `k'` reaches it any more, and, since a take never blocks and a waiting context polls, it comes
    again and again to a take of a question fed by a link from `k'` with nothing new to take. -/
def StuckOn (w : Wiring) (code : Code) (k k' : Nat) (state : Nat → Nat → CSys) (label : Nat → Nat → Option CEv)
    (t₀ : Nat) (c : Ctx) : Prop :=
  (∀ t m, t₀ ≤ t → label t k = some (.env (.recv c m)) → ¬ w.Feeds k' k c m.qid) ∧
  ∀ t, t₀ ≤ t → ∃ t', t ≤ t' ∧ WaitsOn w code k k' (state t' k) c

/-- Context `c` of program `k` waits at question `qid` for a linked message from program `k'`
    in state `u`: `WaitsOn` with the waiting question named (the register of its `take`
    instruction holds `qid`, and a link from `k'` feeds `qid` to `c`). -/
def WaitsOnQ (w : Wiring) (code : Code) (k k' : Nat) (u : CSys) (c qid : Nat) : Prop :=
  ∃ m q, u.ref.started c = true ∧ u.ref.ended c = false ∧
    code.instr (u.ctl c).pc = some (.take m q) ∧ (u.ctl c).reg q = qid ∧
    (newestReceived u.ref c ((u.ctl c).reg q) = none ∨
      (u.ctl c).msg m = newestReceived u.ref c ((u.ctl c).reg q)) ∧ w.Feeds k' k c qid

/-- A send at step `t` by program `k` delivering `(j, c, m)` is *expected* by waiting context
    `(j, c)` from `t₀` on if at some step `t' ≥ t₀` that context waits (`WaitsOnQ`) at question
    `m.qid` for a linked message from `k`. Eternal waiting is excused only through such an
    expected send (its loss, or a crash of its sender from the sending on) or a crash of a
    group member from `t₀` on -- never through a loss or crash elsewhere. -/
def ExpectedSend (w : Wiring) (codes : Nat → Code) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) (t₀ t k j c : Nat) (m : Msg) : Prop :=
  deliver (w.out k) (label t k) = some (j, c, m) ∧
  ∃ t', t₀ ≤ t' ∧ WaitsOnQ w (codes j) j k ((state t').1 j) c m.qid

/-- Step `t` of a system run loses a linked message (the environment discards a buffered one) or
    crashes a program. -/
def Broken (w : Wiring) (n : Nat) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) (t : Nat) : Prop :=
  ∃ k, k < n ∧ (label t k = some (.env .crash) ∨
    ∃ kk j c m, (kk, j, c, m) ∈ (state t).2 ∧ (state (t + 1)).2 = (state t).2.erase (kk, j, c, m) ∧
      (state (t + 1)).1 = (state t).1)

/-- The buffer is fair, per message in flight and per occurrence: for the `i`-th occurrence
    (`i < count`) of an entry `(k, j, c, m)` (sender `k`, receiving program `j`, context `c`) in
    flight at `t`, one of the following holds: an end of this message crashes at or after `t`
    (its sender `k` or its receiver `j`); this occurrence is lost at or after `t` (its count in
    the buffer drops at a step with no delivery of it -- the environment discards it with
    `dropBuf`, or corrupts its payload with `corrupt`, which loses this sending and makes the
    corrupted entry a new message in flight from then on); or this occurrence is delivered at
    or after `t` (a `recv` of its payload at `c` of `j` that erases exactly this entry; the
    delivery rewrites only its label, to the receiver's declared label of its question).
    Occurrences are discharged in order by net count: occurrence `i` is discharged once the
    count of this entry has dropped, net of any insertions in between, to `count_t - 1 - i`
    (two identical sendings are two duties). A crash or
    loss of another program or message discharges nothing. -/
def BufferFair (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) : Prop :=
  ∀ t k j c m i, i < (state t).2.count (k, j, c, m) →
    (∃ s, t ≤ s ∧ (label s k = some (.env .crash) ∨ label s j = some (.env .crash))) ∨
    (∃ s, t ≤ s ∧ (state (s + 1)).2.count (k, j, c, m) < (state s).2.count (k, j, c, m) ∧
      (¬ ∃ m', label s j = some (.env (.recv c m')) ∧ m'.qid = m.qid ∧
        m'.payload = m.payload ∧ (state (s + 1)).2 = (state s).2.erase (k, j, c, m)) ∧
      (state (s + 1)).2.count (k, j, c, m) ≤ (state t).2.count (k, j, c, m) - 1 - i) ∨
    (∃ t', t ≤ t' ∧ (∃ m', label t' j = some (.env (.recv c m')) ∧ m'.qid = m.qid ∧
      m'.payload = m.payload) ∧ (state (t' + 1)).2 = (state t').2.erase (k, j, c, m) ∧
      (state (t' + 1)).2.count (k, j, c, m) ≤ (state t).2.count (k, j, c, m) - 1 - i)

/-- A system run is fair (`SystemFair`): every program's run is fair (`FairRun` per program) and the
    buffer is fair (`BufferFair`: every message in flight is delivered, unless its own loss or a
    crash of its sender or receiver from its sending on ends the duty -- per message, never a
    break elsewhere). Buffer delivery belongs to fairness: it is part
    of what row 19 (`fair` with its bound) names as the platform's duty on real runs, not a free
    premise beside it. -/
def SystemFair (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw) (n : Nat) (w : Wiring)
    (state : Nat → (Nat → CSys) × Buffer) (label : Nat → Nat → Option CEv) : Prop :=
  (∀ k, k < n → FairRun (codes k) (decls k) (hws k) (fun t => (state t).1 k)
    (fun t => label t k)) ∧ BufferFair state label

/-- The session steps a system label makes on link `l`: a send of `a` on `ch₁` (direction `false`) or
    of `b` on `ch₂` (direction `true`), with the question its sender gave. Under an authentic buffer
    the deliveries walk the same steps in the same order. -/
def linkStep (l : Link) (e : Nat → Option CEv) : List (Bool × Nat) :=
  (match e l.a with
   | some (.act _ (some (.send _ m ch _ _)) ..) => if ch = l.ch₁ then [(false, m.qid)] else []
   | _ => [])
  ++ (match e l.b with
   | some (.act _ (some (.send _ m ch _ _)) ..) => if ch = l.ch₂ then [(true, m.qid)] else []
   | _ => [])

/-- The session steps of the first `t` labels of a system run on link `l`. -/
def linkTrace (l : Link) (label : Nat → Nat → Option CEv) : Nat → List (Bool × Nat)
  | 0 => []
  | t + 1 => linkTrace l label t ++ linkStep l (label t)

/-- The session steps `ss` walk the session `ts` from state `s`. -/
def walksSession (ts : List (Nat × Bool × Nat × Nat)) : Nat → List (Bool × Nat) → Bool
  | _, [] => true
  | s, (d, q) :: rest =>
    match ts.find? fun t => t.1 == s && t.2.1 == d && t.2.2.1 == q with
    | some t => walksSession ts t.2.2.2 rest
    | none => false

/-- The session steps `ss` walk the session `ts` from state `s`, starting again from state `0` at every
    crash marker (`none`): every stretch between crashes walks the session from its start. -/
def walksSessionStarts (ts : List (Nat × Bool × Nat × Nat)) : Nat → List (Option (Bool × Nat)) → Bool
  | _, [] => true
  | _, none :: rest => walksSessionStarts ts 0 rest
  | s, some (d, q) :: rest =>
    match ts.find? fun t => t.1 == s && t.2.1 == d && t.2.2.1 == q with
    | some t => walksSessionStarts ts t.2.2.2 rest
    | none => false

/-- The links respect labels: the label of each sending channel flows into the label the receiving program
    declares for the question its messages arrive as, so a link never makes a message less secret. -/
def LinksFlow (decls : Nat → Decl) (w : Wiring) : Prop :=
  ∀ l ∈ w, Flows l.ch₁ ((decls l.b).qlabel l.q₂) ∧ Flows l.ch₂ ((decls l.a).qlabel l.q₁)

/-- The links go up a ranking of the programs: side `false` of every link (the caller) ranks below side
    `true` (the callee), so no chain of calls across programs comes back to where it started. Each program
    is checked alone, so a cycle of callers (`a` calls `b` calls `c` calls `a`, each waiting on its callee
    while owing a reply) is excluded by the wiring, not by a program. -/
def Wiring.Ranked (w : Wiring) : Prop :=
  ∃ rank : Nat → Nat, ∀ l ∈ w, rank l.a < rank l.b

/-- A system of `n` programs running together over links whose sessions they declare dually: on every
buffer run from `u₀` (initially no message in flight), every message a link delivers has a label that
flows into the label it arrives with (a link launders no secret, corruption by the environment not
withstanding, since it may not touch the label); over every stretch that begins when both ends of an
authentic link have crashed since the stretch before, no message was delivered between the later crash
and the stretch, no message for the link is in flight at the stretch's start and neither end crashes
inside it (a lost message ends a stretch, and a stretch after a crash of one end alone is none, since
the surviving end cannot see it), the messages over the link walk its session from the start state;
and, when the links go up a ranking, on every fair run (`SystemFair`) no group of contexts waits
for ever (`StuckOn`) at a point from which no member crashes, no sender of a message feeding a
waiting member's context and question crashes from its sending, and no such expected message is
ever lost, each for a linked message from another member's program that no longer comes or whose
receiving context has ended for ever (eternal waiting is excused only where an awaited message
was lost or one of its ends crashed -- the stuck existence below says so per expected send,
never by a break elsewhere; on A the buffer holds values, not send identities: the occurrence
of an expected send is attributed by net count as in `BufferFair` (the first step at which the
count of its entry falls to its threshold); copies (`dup`, `dropBuf`, `corrupt`) exist only
where the receiver lacks `authenticLink`, so under the selected rows the attribution is exact);
and, as in B and S,
wherever such a group waits after the last loss or crash before a step, the run extends without a loss,
a crash, a fault or a glitch to a synchronising step of a member. A single loss or crash ends only its
own stretch. -/
def SystemKept (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw) (n : Nat) (w : Wiring)
    (u₀ : Nat → CSys) : Prop :=
  ∀ (state : Nat → (Nat → CSys) × Buffer) (label : Nat → Nat → Option CEv),
    state 0 = (u₀, []) → (∀ t, SysStep codes decls hws n w (state t) (label t) (state (t + 1))) →
    (∀ t k j c m, k < n → deliver (w.out k) (label t k) = some (j, c, m) →
      Flows m.label ((decls j).qlabel m.qid)) ∧
    (∀ l ∈ w, (hws l.a).authenticLink = true → (hws l.b).authenticLink = true →
      ∀ q ts t0 t, (decls l.a).session l.ch₁ = some (q, false, ts) → t0 ≤ t →
      (t0 = 0 ∨ ∃ sa sb, sa < t0 ∧ sb < t0 ∧ label sa l.a = some (.env .crash) ∧
        label sb l.b = some (.env .crash) ∧ ∀ s, Nat.max sa sb ≤ s → s < t0 → linkStep l (label s) = []) →
      (∀ x ∈ (state t0).2, ¬ (x.2.1 = l.b ∧ x.2.2.1 = l.c₂ ∧ x.2.2.2.qid = l.q₂) ∧
        ¬ (x.2.1 = l.a ∧ x.2.2.1 = l.c₁ ∧ x.2.2.2.qid = l.q₁)) →
      (∀ s, t0 ≤ s → s < t → label s l.a ≠ some (.env .crash) ∧ label s l.b ≠ some (.env .crash)) →
      walksSession ts 0 ((linkTrace l label t).drop (linkTrace l label t0).length) = true) ∧
    (w.Ranked → SystemFair codes decls hws n w state label →
      ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
        (∀ s, t₀ ≤ s → ∀ p ∈ g, label s p.1 ≠ some (.env .crash)) ∧
        (∀ t k j c m, (∃ p ∈ g, p.1 = j ∧ p.2 = c) →
          ExpectedSend w codes state label t₀ t k j c m →
          (∀ s, t ≤ s → label s k ≠ some (.env .crash)) ∧
          (∀ s, t + 1 ≤ s →
            (state (s + 1)).2.count (k, j, c, m) ≤
              (state (t + 1)).2.count (k, j, c, m) - 1 - (state t).2.count (k, j, c, m) →
            (∀ s', t + 1 ≤ s' → s' < s →
              (state (t + 1)).2.count (k, j, c, m) - 1 - (state t).2.count (k, j, c, m) <
                (state (s' + 1)).2.count (k, j, c, m)) →
            ∃ m', label s j = some (.env (.recv c m')) ∧ m'.qid = m.qid ∧
              m'.payload = m.payload ∧ (state (s + 1)).2 = (state s).2.erase (k, j, c, m))) ∧
        ∀ p ∈ g,
        (∃ p' ∈ g, StuckOn w (codes p.1) p.1 p'.1 (fun t => (state t).1) label t₀ p.2) ∨
        (∃ p', StuckOn w (codes p.1) p.1 p' (fun t => (state t).1) label t₀ p.2 ∧
          ∃ x ∈ w.out p.1, x.prog = p' ∧ ∀ t, t₀ ≤ t → ((state t).1 p').ref.ended x.dst = true)) ∧
    (w.Ranked → ∀ m t0, t0 ≤ m → (∀ s, t0 ≤ s → s < m → ¬ Broken w n state label s) →
      (∀ s, s < m → Broken w n state label s → s < t0) → (t0 = 0 ∨ Broken w n state label (t0 - 1)) →
        ∀ g : List (Nat × Ctx), g ≠ [] →
      (∀ p ∈ g, p.1 < n ∧ ∃ p' ∈ g, WaitsOn w (codes p.1) p.1 p'.1 ((state m).1 p.1) p.2) →
      ∃ (state' : Nat → (Nat → CSys) × Buffer) (label' : Nat → Nat → Option CEv) (m' : Nat), m ≤ m' ∧
        (∀ t, t ≤ m → state' t = state t) ∧ (∀ t, t < m → label' t = label t) ∧
        (∀ t, t < m' → SysStep codes decls hws n w (state' t) (label' t) (state' (t + 1))) ∧
        (∀ s, m ≤ s → s < m' → ¬ Broken w n state' label' s) ∧
        (∀ t k, m ≤ t → t < m' → (∀ l v, label' t k ≠ some (.env (.fault l v))) ∧
          ∀ c pc r v cap, label' t k ≠ some (.glitch c pc r v cap)) ∧
        ∃ p ∈ g, ∃ t st v d cell w' rd, m ≤ t ∧ t < m' ∧ label' t p.1 = some (.act p.2 (some st) v d cell w' rd) ∧
          st.synchronizes (fun d => (decls p.1).outside d && !(decls p.1).device d) = true ∧
            st.givesFresh ((state' t).1 p.1).ref)

/-- The links connect dual session declarations of distinct programs among the `n` whose receiving contexts are no
outside parties, with at most one wire out of each program on each channel, a deterministic session (one next state per
state, direction and question), and at most one wire into each fed question `(program, context, question)` over all
programs: a message arriving as an answer on a fed question is a message of the one link that feeds it, never of another
peer's link to the same question; and the links respect labels (`LinksFlow`), so no link launders a secret into the
label its receiver declares. -/
def DualSessions (decls : Nat → Decl) (n : Nat) (w : Wiring) : Prop :=
  (∀ l ∈ w, l.a < n ∧ l.b < n ∧ l.a ≠ l.b ∧ (decls l.a).outside l.c₁ = false ∧ (decls l.b).outside l.c₂ = false ∧
    ∃ ts, (decls l.a).session l.ch₁ = some (l.q₁, false, ts) ∧ (decls l.b).session l.ch₂ = some (l.q₂, true, ts)) ∧
  (∀ k x y, x ∈ w.out k → y ∈ w.out k → x.channel = y.channel → x = y) ∧
  (∀ l ∈ w, ∀ ts, (decls l.a).session l.ch₁ = some (l.q₁, false, ts) → ∀ t ∈ ts, ∀ t' ∈ ts, t.1 = t'.1 → t.2.1 = t'.2.1
    → t.2.2.1 = t'.2.2.1 → t.2.2.2 = t'.2.2.2) ∧
  (∀ k₁ k₂ x y, x ∈ w.out k₁ → y ∈ w.out k₂ → x.prog = y.prog → x.dst = y.dst → x.qid = y.qid → k₁ = k₂ ∧ x = y) ∧
  LinksFlow decls w

end Gabbro.Core.Ref
