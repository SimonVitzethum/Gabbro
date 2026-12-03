module

public import Core.Trusted.Runs.Fair

/-
  Two programs running together, each on its own machine A, connected by wires. A wire from one program to
  the other carries the messages the first sends on a channel to a context of the second, as messages of a
  fixed question; a wire is authentic (a named property of the link): no one else sends on it, while every
  other message, write and crash of the outside stays free. A send on a wired channel is delivered at once,
  or lost when the receiver cannot receive (it has not started or has ended). Each link carries one session
  that both programs declare, the first as side `false` and the second as side `true`: transitions
  `(state, direction, question, next state)` from state `0`. Until a message is lost or a program crashes,
  the messages over a link walk its session, and two programs never wait for each other for ever.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A wire: messages sent on `channel` arrive at context `to` of the other program as messages of `qid`. -/
structure Wire where
  channel : Nat
  to : Ctx
  qid : Nat

/-- A link between two programs that speak one session: the first sends on `ch₁` and its context `c₁`
    receives the answers as question `q₁`; the second sends on `ch₂` and its context `c₂` receives as `q₂`. -/
structure Link where
  ch₁ : Nat
  c₁ : Ctx
  q₁ : Nat
  ch₂ : Nat
  c₂ : Ctx
  q₂ : Nat

/-- The links between two programs. -/
abbrev Wiring := List Link

/-- The wires from the first program to the second. -/
def Wiring.forth (w : Wiring) : List Wire := w.map fun l => ⟨l.ch₁, l.c₂, l.q₂⟩

/-- The wires from the second program to the first. -/
def Wiring.back (w : Wiring) : List Wire := w.map fun l => ⟨l.ch₂, l.c₁, l.q₁⟩

/-- The question `q` of context `c` is fed by a wire. -/
def Wired (ws : List Wire) (c : Ctx) (q : Nat) : Prop := ∃ w ∈ ws, w.to = c ∧ w.qid = q

/-- The message a step delivers over the wires `ws`: a send on a wired channel, readdressed. -/
def deliver (ws : List Wire) : Option CEv → Option (Ctx × Msg)
  | some (.act _ (some (.send _ m ch _ _)) _) =>
    (ws.find? fun w => w.channel == ch).map fun w => (w.to, { m with qid := w.qid })
  | _ => none

/-- The step is no outside message on a wired question. -/
def NotWiredRecv (ws : List Wire) (e : Option CEv) : Prop :=
  ∀ c m, e = some (.env (.recv c m)) → ¬ Wired ws c m.qid

/-- A step of the pair `(u₁, u₂)` of program states: one program steps, and a send on a wired channel
    arrives at the other program at once, or is dropped when it cannot arrive. -/
inductive PairStep (code₁ code₂ : Code) (decl₁ decl₂ : Decl) (hw₁ hw₂ : Hw) (w : Wiring) :
    CSys × CSys → Option CEv × Option CEv → CSys × CSys → Prop where
  | left {u₁ u₂ v₁ : CSys} {e : Option CEv} :
      CStep code₁ decl₁ hw₁ u₁ e v₁ → NotWiredRecv w.back e → deliver w.forth e = none →
      PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w (u₁, u₂) (e, none) (v₁, u₂)
  | leftSend {u₁ u₂ v₁ v₂ : CSys} {e : Option CEv} {c : Ctx} {m : Msg} :
      CStep code₁ decl₁ hw₁ u₁ e v₁ → deliver w.forth e = some (c, m) →
      CStep code₂ decl₂ hw₂ u₂ (some (.env (.recv c m))) v₂ →
      PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w (u₁, u₂) (e, some (.env (.recv c m))) (v₁, v₂)
  | leftDrop {u₁ u₂ v₁ : CSys} {e : Option CEv} {c : Ctx} {m : Msg} :
      CStep code₁ decl₁ hw₁ u₁ e v₁ → deliver w.forth e = some (c, m) →
      (∀ v₂, ¬ CStep code₂ decl₂ hw₂ u₂ (some (.env (.recv c m))) v₂) →
      PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w (u₁, u₂) (e, none) (v₁, u₂)
  | right {u₁ u₂ v₂ : CSys} {e : Option CEv} :
      CStep code₂ decl₂ hw₂ u₂ e v₂ → NotWiredRecv w.forth e → deliver w.back e = none →
      PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w (u₁, u₂) (none, e) (u₁, v₂)
  | rightSend {u₁ u₂ v₁ v₂ : CSys} {e : Option CEv} {c : Ctx} {m : Msg} :
      CStep code₂ decl₂ hw₂ u₂ e v₂ → deliver w.back e = some (c, m) →
      CStep code₁ decl₁ hw₁ u₁ (some (.env (.recv c m))) v₁ →
      PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w (u₁, u₂) (some (.env (.recv c m)), e) (v₁, v₂)
  | rightDrop {u₁ u₂ v₂ : CSys} {e : Option CEv} {c : Ctx} {m : Msg} :
      CStep code₂ decl₂ hw₂ u₂ e v₂ → deliver w.back e = some (c, m) →
      (∀ v₁, ¬ CStep code₁ decl₁ hw₁ u₁ (some (.env (.recv c m))) v₁) →
      PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w (u₁, u₂) (none, e) (u₁, v₂)
  | wait {u : CSys × CSys} : PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w u (none, none) u

/-- Context `c` waits for a message over a wire: its next instruction takes a wired question that has no
    message. -/
def WaitsWired (ws : List Wire) (code : Code) (u : CSys) (c : Ctx) : Prop :=
  ∃ m q, code.instr (u.ctl c).pc = some (.take m q) ∧ newestReceived u.ref c ((u.ctl c).reg q) = none ∧
    Wired ws c ((u.ctl c).reg q)

/-- Step `n` of a pair run loses a wired message (its receiver could not receive it) or crashes a program. -/
def Broken (w : Wiring) (label : Nat → Option CEv × Option CEv) (n : Nat) : Prop :=
  (deliver w.forth (label n).1 ≠ none ∧ (label n).2 = none) ∨
  (deliver w.back (label n).2 ≠ none ∧ (label n).1 = none) ∨
  (label n).1 = some (.env .crash) ∨ (label n).2 = some (.env .crash)

/-- The session steps a pair label makes on link `l`: a delivered message of the first program on `ch₁`
    (direction `false`) or of the second on `ch₂` (direction `true`), with the question its sender gave. -/
def linkStep (l : Link) : Option CEv × Option CEv → List (Bool × Nat)
  | (some (.act _ (some (.send _ m ch _ _)) _), some (.env (.recv ..))) => if ch = l.ch₁ then [(false, m.qid)] else []
  | (some (.env (.recv ..)), some (.act _ (some (.send _ m ch _ _)) _)) => if ch = l.ch₂ then [(true, m.qid)] else []
  | _ => []

/-- The session steps of the first `n` labels of a pair run on link `l`. -/
def linkTrace (l : Link) (label : Nat → Option CEv × Option CEv) : Nat → List (Bool × Nat)
  | 0 => []
  | n + 1 => linkTrace l label n ++ linkStep l (label n)

/-- The session steps `ss` walk the session `ts` from state `s`: every one has a transition with its
    direction and question. -/
def walksSession (ts : List (Nat × Bool × Nat × Nat)) : Nat → List (Bool × Nat) → Bool
  | _, [] => true
  | s, (d, q) :: rest =>
    match ts.find? fun t => t.1 == s && t.2.1 == d && t.2.2.1 == q with
    | some t => walksSession ts t.2.2.2 rest
    | none => false

/-- Two programs running together over links whose sessions they declare dually: on every run of the pair
    from `(u₁, u₂)`, until a wired message is lost or a program crashes, the messages over every link walk its
    session; and on every such run on which hardware and host are fair to both programs and nothing is lost
    or crashes, no context of the first and no context of the second wait for wired messages for ever
    together (the two programs never wait for each other for ever). -/
def PairKept (code₁ code₂ : Code) (decl₁ decl₂ : Decl) (hw₁ hw₂ : Hw) (w : Wiring) (u₁ u₂ : CSys) : Prop :=
  ∀ (state : Nat → CSys × CSys) (label : Nat → Option CEv × Option CEv),
    state 0 = (u₁, u₂) → (∀ n, PairStep code₁ code₂ decl₁ decl₂ hw₁ hw₂ w (state n) (label n) (state (n + 1))) →
    (∀ l ∈ w, ∀ q ts n, decl₁.session l.ch₁ = some (q, false, ts) → (∀ m, m < n → ¬ Broken w label m) →
      walksSession ts 0 (linkTrace l label n) = true) ∧
    (FairRun code₁ decl₁ hw₁ (fun n => (state n).1) (fun n => (label n).1) →
      FairRun code₂ decl₂ hw₂ (fun n => (state n).2) (fun n => (label n).2) → (∀ m, ¬ Broken w label m) →
      ¬ ∃ n c₁ c₂, ∀ m, n ≤ m →
        WaitsWired w.back code₁ (state m).1 c₁ ∧ WaitsWired w.forth code₂ (state m).2 c₂)

/-- The links connect dual session declarations: on every link, the first program declares the session on
    `ch₁` with answers on `q₁` as side `false`, and the second declares the same transitions on `ch₂` with
    answers on `q₂` as side `true`. -/
def DualSessions (decl₁ decl₂ : Decl) (w : Wiring) : Prop :=
  ∀ l ∈ w, ∃ ts, decl₁.session l.ch₁ = some (l.q₁, false, ts) ∧ decl₂.session l.ch₂ = some (l.q₂, true, ts)

end Gabbro.Core.Ref
