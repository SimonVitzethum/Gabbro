module

public import Core.Trusted.Runs.Fair

/-
  Programs together, each on its own machine A. A link between `a` and `b` carries what `a` sends on a channel to a
  context of `b` as messages of a fixed question, and back, through a buffer of in-flight messages the environment may
  delay, reorder, duplicate, discard and corrupt (payload only, label fixed), a sender's crash retracting nothing
  already sent. Where the receiving program's hardware chooses the catalogue row `authenticLink`, the wire into it is
  restricted instead: no one else sends on its fed questions to the context the wire names, linked messages arrive in
  the order sent, exactly once and uncorrupted, while all else (every other message and write, every crash) stays free.
  Each link carries one session that both ends declare, `a` as side `false` and `b` as side `true`, from state `0`. From
  every clean cut of the link (`CleanCut`: since its last crash, or since the start, each end has neither sent on the
  link nor received a message of it, and none is in flight) up to the next crash of an end the messages over every
  authentic link walk its session from the start state; a crash of one end the other has spoken with opens no stretch,
  since the surviving end cannot see the crash. And, when the links go up a ranking
  (`Wiring.Ranked`), on fair system runs (`SystemFair`) no group of contexts waits for ever at a point from which no
  member crashes, no sender of an expected message crashes from its sending, and no expected message (feeding a waiting
  context and question) is ever lost, each for a linked message from another member, or over a link whose other end has
  ended for ever in the middle of the session (`SessionDone`; eternal waiting is excused only where an awaited message
  was lost, one of its ends crashed or the session of the ended peer is complete).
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
    steps (its send on a linked channel puts its message into the buffer instead of arriving at once), or
    the environment acts on the buffer alone: delay (passage of other steps or none), out-of-order
    delivery, duplication, discard, payload corruption (`qid`/`label` stay); a sender's crash retracts
    nothing sent. Under the receiver's `authenticLink` row none of that on messages to it: no forged
    answer on a fed question (`NotLinkedRecv`), deliveries in sent order per fed `(program, context,
    question)`, exactly once, uncorrupted; a message to a context that never receives stays buffered. -/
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
  ∃ k, k < n ∧ (label t k = some (.env .crash) ∨ label t k = some (.env .crashWarm) ∨
    ∃ kk j c m, (kk, j, c, m) ∈ (state t).2 ∧ (state (t + 1)).2 = (state t).2.erase (kk, j, c, m) ∧
      (state (t + 1)).1 = (state t).1)
/-- The buffer is fair, per message in flight and per occurrence: for the `i`-th occurrence (`i < count`)
    of entry `(k, j, c, m)` in flight at `t`, one holds: an end (sender `k` or receiver `j`) crashes at or
    after `t`; this occurrence is lost at/after `t` (count drops with no delivery: `dropBuf`, or `corrupt`
    losing this sending and making the corrupted entry new); or it is delivered at/after `t` (a `recv` of
    its payload at `c` of `j` erasing exactly this entry; delivery rewrites only its label). Occurrences
    discharge in order by net count (occurrence `i` once the count has dropped, net of insertions, to
    `count_t - 1 - i`). A crash/loss of another program or message discharges nothing. -/
def BufferFair (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) : Prop :=
  ∀ t k j c m i, i < (state t).2.count (k, j, c, m) →
    (∃ s, t ≤ s ∧ (label s k = some (.env .crash) ∨ label s k = some (.env .crashWarm) ∨
      label s j = some (.env .crash) ∨ label s j = some (.env .crashWarm))) ∨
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
/-- The state the session `ts` stands in after the session steps `ss` from state `s`, if they walk it. -/
def walksSession (ts : List (Nat × Bool × Nat × Nat)) (s : Nat) (ss : List (Bool × Nat)) : Option Nat :=
  ss.foldlM (fun s x => (ts.find? fun t => t.1 == s && t.2.1 == x.1 && t.2.2.1 == x.2).map (·.2.2.2)) s
/-- The label is a crash of its program, cold or warm. -/
def CrashLabel (e : Option CEv) : Prop := e = some (.env .crash) ∨ e = some (.env .crashWarm)
/-- Time `t0` is a clean cut of link `l`: since its last crash (or since the start, for an end that has not been
    spoken with) each end has neither sent on the link nor received a message of it, and no message of the link is in
    flight. So both ends stand at the start of a session. -/
def CleanCut (l : Link) (state : Nat → (Nat → CSys) × Buffer) (label : Nat → Nat → Option CEv) (t0 : Nat) : Prop :=
  ∀ e ∈ [(l.a, l.c₁, l.q₁), (l.b, l.c₂, l.q₂)], (∀ x ∈ (state t0).2, (x.2.1, x.2.2.1, x.2.2.2.qid) ≠ e) ∧
    ∃ s, s ≤ t0 ∧ (s = 0 ∨ CrashLabel (label s e.1)) ∧ ∀ s', s ≤ s' → s' < t0 →
      linkStep l (only e.1 (label s' e.1)) = [] ∧ ∀ m, label s' e.1 = some (.env (.recv e.2.1 m)) → m.qid ≠ e.2.2
/-- The session steps on link `l` from time `t0` up to time `t`. -/
def linkStretch (l : Link) (label : Nat → Nat → Option CEv) (t0 t : Nat) : List (Bool × Nat) :=
  (linkTrace l label t).drop (linkTrace l label t0).length
/-- From some time on the session of link `l` is complete: the walk from the last clean cut stands in state `0`. -/
def SessionDone (decls : Nat → Decl) (l : Link) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) : Prop :=
  ∃ q ts t₁, (decls l.a).session l.ch₁ = some (q, false, ts) ∧ ∀ t, t₁ ≤ t → ∃ t0, t0 ≤ t ∧ CleanCut l state label t0 ∧
    (∀ t', t0 < t' → t' ≤ t → ¬ CleanCut l state label t') ∧ walksSession ts 0 (linkStretch l label t0 t) = some 0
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
/-- `n` programs over dually-declared links (as in the module head): on every buffer run from `u₀`,
    delivered labels flow into arrival labels (corruption may not touch labels); over authentic links the messages
    from a clean cut (`CleanCut`) up to the next crash of an end walk the session from its start.
    Fair (`SystemFair`): no group waits forever (`StuckOn`) with no member crash from that point,
    no feeding sender crashes from sending, no expected message lost (eternal waiting excused only by
    awaited-message loss, an end's crash or, on an ended peer, a complete session; expected-send occurrence
    attributed by net count, `BufferFair`; copies only where receiver lacks `authenticLink`). As in B/S, a group
    waiting after the last loss/crash extends loss/crash/fault/glitch-free to a member's synchronising step. -/
def SystemKept (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw) (n : Nat) (w : Wiring)
    (u₀ : Nat → CSys) : Prop :=
  ∀ (state : Nat → (Nat → CSys) × Buffer) (label : Nat → Nat → Option CEv),
    state 0 = (u₀, []) → (∀ t, SysStep codes decls hws n w (state t) (label t) (state (t + 1))) →
    (∀ t k j c m, k < n → deliver (w.out k) (label t k) = some (j, c, m) →
      Flows m.label ((decls j).qlabel m.qid)) ∧
    (∀ l ∈ w, (hws l.a).authenticLink = true → (hws l.b).authenticLink = true →
      ∀ q ts t0 t, (decls l.a).session l.ch₁ = some (q, false, ts) → t0 ≤ t → CleanCut l state label t0 →
      (∀ s, t0 ≤ s → s < t → ¬ CrashLabel (label s l.a) ∧ ¬ CrashLabel (label s l.b)) →
      (walksSession ts 0 (linkStretch l label t0 t)).isSome) ∧
    (SystemFair codes decls hws n w state label →
      ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
        (∀ s, t₀ ≤ s → ∀ p ∈ g, ¬ CrashLabel (label s p.1)) ∧
        (∀ t k j c m, (∃ p ∈ g, p.1 = j ∧ p.2 = c) →
          ExpectedSend w codes state label t₀ t k j c m →
          (∀ s, t ≤ s → ¬ CrashLabel (label s k)) ∧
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
        (∃ l ∈ w, ∃ x ∈ Wiring.out [l] p.1, StuckOn [l] (codes p.1) p.1 x.prog (fun t => (state t).1) label t₀ p.2 ∧
          (∀ t, t₀ ≤ t → ((state t).1 x.prog).ref.ended x.dst = true) ∧ ¬ SessionDone decls l state label)) ∧
    (∀ m t0, t0 ≤ m → (∀ s, t0 ≤ s → s < m → ¬ Broken w n state label s) →
      (∀ s, s < m → Broken w n state label s → s < t0) → (t0 = 0 ∨ Broken w n state label (t0 - 1)) →
        ∀ g : List (Nat × Ctx), g ≠ [] →
      (∀ p ∈ g, p.1 < n ∧ ∃ p' ∈ g, WaitsOn w (codes p.1) p.1 p'.1 ((state m).1 p.1) p.2) →
      ∃ (state' : Nat → (Nat → CSys) × Buffer) (label' : Nat → Nat → Option CEv) (m' : Nat), m ≤ m' ∧
        (∀ t, t ≤ m → state' t = state t) ∧ (∀ t, t < m → label' t = label t) ∧
        (∀ t, t < m' → SysStep codes decls hws n w (state' t) (label' t) (state' (t + 1))) ∧
        (∀ s, m ≤ s → s < m' → ¬ Broken w n state' label' s) ∧
        (∀ t k, m ≤ t → t < m' → (∀ l v, label' t k ≠ some (.env (.fault l v))) ∧
          (∀ c pc r v cap, label' t k ≠ some (.glitch c pc r v cap)) ∧
          (∀ c pc r v cap npc, label' t k ≠ some (.glitchPc c pc r v cap npc))) ∧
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
