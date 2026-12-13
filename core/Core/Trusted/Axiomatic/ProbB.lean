module

public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Runs.Draws
public import Core.Trusted.Decl
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Timing
public import Core.Trusted.Axiomatic.IdealB

/-
  Probabilities over machine B. A run of B is a chain of executions, each one event longer than the one
  before and extending it; an adversary picks the next execution, resolving scheduling, weak reads and
  outside answers, and only an answer to a declared random question is drawn. The legs are those of
  machine A, read on events, the last two against adversaries that decide from their view only.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The execution a chain has reached; the empty execution before the first event. -/
def lastExec (dom0 : Ctx → Nat) (h : List Execution) : Execution :=
  h.getLast?.getD (Execution.ofList [] dom0)

/-- The event the execution `x` adds after the chain `h`. -/
def newEvent (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) : Option Ev :=
  if (lastExec dom0 h).size < x.size then x.event (x.size - 1) else none

/-- The weights of the draw the new event makes: an answer to a random question. -/
def rndB (decl : Decl) (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) : Option (List Nat) :=
  match newEvent dom0 h x with
  | some (.recv _ m) => if decl.random m.qid = [] then none else some (decl.random m.qid)
  | _ => none

/-- The execution `x` with the payload of its new answer set to the draw `d`. -/
def fillB (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) (d : Nat) : Execution :=
  match newEvent dom0 h x with
  | some (.recv c m) =>
    { x with event := fun i => if i = x.size - 1 then some (.recv c { m with payload := d }) else x.event i }
  | _ => x

/-- An adversary of B: from the chain it picks the next execution. -/
abbrev AdversaryB := List Execution → Execution

/-- The chains the adversary `A` reaches. -/
def ReachedB (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) : List Execution → Prop :=
  ReachedG (rndB decl dom0) (fillB dom0) A

/-- The adversary only extends executions of `E` by one event, on every chain it reaches, whatever draw the weights can give;
    it also plays the hardware and the host, so the event may be a crash or a fault when `E` has them. -/
def AdversaryB.Valid (E : Execution → Prop) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) : Prop :=
  ∀ h d, ReachedB decl dom0 A h → Drawable (rndB decl dom0 h (A h)) d → let x := fillB dom0 h (A h) d
    (lastExec dom0 h).Extends x ∧ x.size = (lastExec dom0 h).size + 1 ∧ E x

open Classical in
/-- The chain up to the first execution with a crash or a fault of memory, which no program logic controls (a
    fault of a register is not cut, as over A). -/
noncomputable def beforeHwB (h : List Execution) : List Execution :=
  h.takeWhile fun x => decide (∀ i, x.event i ≠ some .crash ∧ ∀ l v, x.event i ≠ some (.fault l v))

/-- The expectation of `f` over the chain after `n` steps from the start. -/
def expB (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (f : List Execution → ℚ) (n : Nat) : ℚ :=
  expOfG (rndB decl dom0) (fillB dom0) A f n []

open Classical in
/-- The probability that the chain after `n` steps satisfies `P`. -/
noncomputable def probB (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (P : List Execution → Prop) (n : Nat) : ℚ :=
  expB decl dom0 A (fun h => if P h then 1 else 0) n

open Classical in
/-- The instructions context `c` executed in `x`: its ticks, one for each, as A counts its acts. -/
noncomputable def Execution.actsOf (x : Execution) (c : Ctx) : Nat :=
  ((List.range x.size).filter fun i => decide (∃ d, x.event i = some (.tick c d))).length

/-- Context `c` can progress after `x` in `E`: some execution of `E` extends `x` by one progressing act of
    `c`, not a lock wait or an owed touch, so a join, a lock ticket that is not served and a forced exit
    whose victim holds a lock or a ticket block it. -/
def ProgressEnabledB (E : Execution → Prop) (x : Execution) (c : Ctx) : Prop :=
  ∃ y e, E y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some e ∧ e.ctx = c ∧
    e.acts = true ∧ ∀ lk, e ≠ .lockWait c lk

/-- Context `c` has not ended in the reached execution and is counted as not ended: it has `n` acts, was
    forced out, or is blocked with no progressing step, and has not stopped by itself. -/
def StepsWithoutEndB (E : Execution → Prop) (dom0 : Ctx → Nat) (c : Ctx) (n : Nat) (h : List Execution) : Prop :=
  (n ≤ (lastExec dom0 h).actsOf c ∨ (∃ i c₀ hs, (lastExec dom0 h).event i = some (.preempt c₀ c hs)) ∨
    ¬ ProgressEnabledB E (lastExec dom0 h) c) ∧
    ∀ i, (lastExec dom0 h).event i ≠ some (.endCtx c)

/-- The messages sent in an execution, in the order of its events. -/
def Execution.sends (x : Execution) : List (Ctx × Nat × Nat × Nat) :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.send c m ch _ _) => some (c, ch, m.qid, m.payload)
    | _ => none

/-- The answers to question `q` in an execution. -/
def Execution.answersTo (x : Execution) (q : Nat) : Nat :=
  ((List.range x.size).filter fun i => match x.event i with
    | some (.recv _ m) => decide (m.qid = q)
    | _ => false).length

/-- The answers to questions other than `q` that arrived in the execution, in order. -/
def Execution.answersBut (x : Execution) (q : Nat) : List (Ctx × Message) :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.recv c m) => if m.qid = q then none else some (c, m)
    | _ => none

/-- The answers that arrived in an execution. -/
def Execution.answersAll (x : Execution) : Nat :=
  ((List.range x.size).filter fun i => match x.event i with
    | some (.recv _ _) => true
    | _ => false).length

/-- The payload of the first answer to question `q` in an execution. -/
def Execution.firstAnswer (x : Execution) (q : Nat) : Option Nat :=
  (List.range x.size).findSome? fun i => match x.event i with
    | some (.recv _ m) => if m.qid = q then some m.payload else none
    | _ => none

/-- What the adversary sees of an event: an event of the outside or the hardware as it is (as over A); an event
    of the program only as the context and the kind of event (an access with its access kind, a question
    with its identifier; of a transient run its script, never its start or length, as over A);
    an answer to a random or private question without its payload; every other event of the outside as it is. -/
def shapeOf (decl : Decl) : Ev → Ev
  | .recv c m =>
    if decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome then .recv c { m with payload := 0 } else .recv c m
  | .access h e a d => if decl.outside e.ctx = true then .access h e a d else .mark e.ctx (1000 + (match e.kind with | .read => 1 | .write => 2 | .rmw => 3))
  | .crash => .crash
  | .fault l v => .fault l v
  | .noise cell w => .noise cell w
  | .writeBack l => .writeBack l
  | .glitch c _ r v h => .glitch c 0 r v h
  | .spec c _ _ _ _ sc => .spec c 0 0 0 0 sc
  | .ask c q => if decl.outside c = true then .ask c q else .mark c (2000 + q)
  | e => if decl.outside e.ctx = true then e else .mark e.ctx (e.ctorIdx + 1)

/-- The time each message was sent at, in order, as `timeAt` times it: in the sender domain's elapsed time when partitioned, else the wall time. -/
noncomputable def Execution.sendTimes (x : Execution) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) : List Nat :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.send c ..) =>
      let m := (((List.range x.size).filter fun j => i ≤ j ∧ ((x.event j).bind Ev.tickOf).any fun p => p.1 = c).head?.map (· + 1)).getD i
      some (if isolated (x.domainAtDet c i) = false then wall (x.timelineBefore m)
        else (((List.range m).filter fun j => decide (∃ f, x.event j = some f ∧ x.domainAtDet f.ctx j = x.domainAtDet c i)).map x.durAt).sum)
    | _ => none

/-- The adversary's view of an execution: each event's shape with its visibility, the messages sent, the
    shared timing cells with their change times, and each send time: it may decide on timing too. -/
noncomputable def viewB (decl : Decl) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (x : Execution) :
    List (Option (Ev × Bool)) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) × List Nat :=
  ((List.range x.size).map fun i => (x.event i).map fun e =>
      (shapeOf decl e, visibleAfter x.durRegion ((List.range i).filterMap x.event) e),
    x.sends, x.sharedSeen shared wall, x.sendTimes wall isolated)

open Classical in
/-- What an adversary of B may decide from at level `ℓ` of the event it adds to `x`, as A's `pickOf`: of an
    event of the program its context and its kind, of a fresh allocation its address and kind, of a transient
    run its script, of a read the write it reads from (the scheduler's choice under weak memory),
    and of a lock event the lock; every event of the outside, with the payload of an answer and the value an
    outside party writes hidden unless its label (for a write, the label of its cell) flows to `ℓ`; never the
    program's data, a duration or what an event left in the timing cells. -/
noncomputable def pickB (decl : Decl) (ℓ : Nat) (x : Execution) : Ev → Ev
  | .recv c m => if Flows m.label ℓ then .recv c m else .recv c { m with payload := 0 }
  | .crash => .crash
  | .fault l v => .fault l v
  | .access h e a d =>
    if decl.outside e.ctx = true then
      (if ∃ lb, x.CellLabel h lb ∧ Flows lb ℓ then .access h e a d else .access h { e with value := 0 } a d)
    else .access ⟨0, 0, false⟩ ⟨e.ctx, e.kind, 0, e.order, 0, e.rf, 0, 0, 0⟩ none 0
  | .alloc c base size gen owner label kind purpose dur ly =>
    if decl.outside c = true then .alloc c base size gen owner label kind purpose dur ly
    else .alloc c base 0 0 0 0 kind 0 0 (fun _ => none)
  | .spec c _ _ _ _ sc => .spec c 0 0 0 0 sc
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockWait c l => .lockWait c l
  | .lockRelease c l => .lockRelease c l
  | .glitch c _ r v h => .glitch c 0 r v h
  | e => if decl.outside e.ctx = true then e else .mark e.ctx (e.ctorIdx + 1)

/-- An event of the program: a context of the program acts (not the outside, the hardware or an answer). -/
def programEv (decl : Decl) (e : Ev) : Bool := !decl.outside e.ctx && e.acts

/-- The base of the allocation an event makes, and the write a read reads from. -/
def allocBaseB : Ev → Option Nat
  | .alloc _ base .. => some base
  | _ => none

/-- The generation of the allocation an event makes. -/
def allocGenB : Ev → Option Nat
  | .alloc _ _ _ gen .. => some gen
  | _ => none

/-- The write a read event reads from, if it is a read. -/
def readFromB : Ev → Option (Option Nat)
  | .access _ e _ _ => if e.kind = .write then none else some e.rf
  | _ => none

/-- The writes a comparison reads its two words from. -/
def ctEqFromB : Ev → Option (Option Nat × Option Nat)
  | .ctEq _ _ _ _ fa fb => some (fa, fb)
  | _ => none

/-- The write a cryptographic operation reads its nonce from, if it has one. -/
def nonceFromB : Ev → Option (Option Nat)
  | .crypto _ _ (some _) _ _ _ nf => some nf
  | _ => none

/-- The context an event of the program is of, if it is one. -/
def progCtx (decl : Decl) (e : Ev) : Option Ctx := if programEv decl e then some e.ctx else none

/-- A fault of a register without its address: context, register, contents and handle. -/
def glitchOfB : Ev → Option (Ctx × Nat × Nat × Handle)
  | .glitch c _ r v h => some (c, r, v, h)
  | _ => none

/-- Two events an adversary adds are the same at level `ℓ`, as A's `PickMatch`: an event of the program is the
    choice of its context (of the base and generation when both allocate, of the write read when both read),
    never of what
    the program does there; a fault of a register the choice of the register and its contents, not of the
    address it strikes at; every other event as `pickB` shows it. -/
def PickMatchB (decl : Decl) (ℓ : Nat) (x x' : Execution) (a b : Option Ev) : Prop :=
  a.bind (progCtx decl) = b.bind (progCtx decl) ∧
    (∀ p q, a.bind allocBaseB = some p → b.bind allocBaseB = some q → p = q) ∧
    (∀ p q, a.bind allocGenB = some p → b.bind allocGenB = some q → p = q) ∧
    (∀ p q, a.bind readFromB = some p → b.bind readFromB = some q → p = q) ∧
    (∀ p q, a.bind ctEqFromB = some p → b.bind ctEqFromB = some q → p = q) ∧
    (∀ p q, a.bind nonceFromB = some p → b.bind nonceFromB = some q → p = q) ∧
    a.bind glitchOfB = b.bind glitchOfB ∧
    (a.bind (progCtx decl) = none → a.bind glitchOfB = none → a.map (pickB decl ℓ x) = b.map (pickB decl ℓ x'))

/-- The adversary decides at level `ℓ` from what the observer sees (`obs`): on chains it reaches with the
    same observation, the events it adds look the same at `ℓ`. -/
def AdversaryB.BlindAt {Obs : Type} (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat) (obs : List Execution → Obs)
    (A : AdversaryB) : Prop :=
  ∀ h h', ReachedB decl dom0 A h → ReachedB decl dom0 A h' → obs h = obs h' →
    PickMatchB decl ℓ (A h) (A h') (newEvent dom0 h (A h)) (newEvent dom0 h' (A h'))

/-- Two adversaries add events that look the same at `ℓ` on chains they reach with the same observation:
    they differ only in secret payloads. -/
def AdversaryB.SameLow {Obs : Type} (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat) (obs : List Execution → Obs)
    (A A' : AdversaryB) : Prop :=
  ∀ h h', ReachedB decl dom0 A h → ReachedB decl dom0 A' h' → obs h = obs h' →
    PickMatchB decl ℓ (A h) (A' h') (newEvent dom0 h (A h)) (newEvent dom0 h' (A' h'))

/-- Noninterference in probability over the executions `E` of B at level `ℓ` for the observation `obs` of a
    chain, as over machine A: any two valid adversaries that decide from what the observer sees and add the
    same events at `ℓ` on what it sees give every set of observations the same probability after every
    number of steps. -/
def ProbNoninterferentB {Obs : Type} (E : Execution → Prop) (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat)
    (obs : List Execution → Obs) : Prop :=
  ∀ A A' : AdversaryB, A.Valid E decl dom0 → A'.Valid E decl dom0 → A.BlindAt decl dom0 ℓ obs →
    A'.BlindAt decl dom0 ℓ obs → A.SameLow decl dom0 ℓ obs A' →
    ∀ k (T : Obs → Prop), probB decl dom0 A (fun h => T (obs h)) k = probB decl dom0 A' (fun h => T (obs h)) k

/-- The payload of an answer to a private question the event lets arrive, which the adversary chooses. -/
def privPayloadB (decl : Decl) : Ev → Option Nat
  | .recv _ m => if decl.random m.qid = [] ∧ (decl.privacy m.qid).isSome then some m.payload else none
  | _ => none

/-- The contexts that can act after each prefix of the chain (`EnabledB`), with the time the observer at
    `ℓ` sees there, as A's `enabledSeen`. -/
noncomputable def enabledSeenB (E : Execution → Prop) (decl : Decl) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat) (dom0 : Ctx → Nat) (h : List Execution) : List ((Ctx → Prop) × Nat) :=
  (List.range (h.length + 1)).map fun j => ((fun c => EnabledB E (lastExec dom0 (h.take j)) c), (lastExec dom0 (h.take j)).obsTime wall isolated decl.level ℓ (lastExec dom0 (h.take j)).size)

open Classical in
/-- The changes of the contexts that can act along the chain, with observer times, as A's `enabledChanges`. -/
noncomputable def enabledChangesB (E : Execution → Prop) (decl : Decl) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat) (dom0 : Ctx → Nat) (h : List Execution) : List ((Ctx → Prop) × Nat) :=
  changesB (enabledSeenB E decl wall isolated ℓ dom0 h)

/-- The adversary decides from its view only, as over A: on chains it reaches and cannot tell apart it makes
    the same decisions, as `PickMatchB` reads them (the context of an event of the program, never what the
    program does there; the base and generation of an allocation, the write a read reads, the operands a
    comparison and a nonce read from; the register a fault strikes with what; every other event as its shape
    shows it), and lets the same private answer arrive (it never sees a random draw nor the program's data). -/
def AdversaryB.Blind (E : Execution → Prop) (decl : Decl) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat)
    (dom0 : Ctx → Nat) (A : AdversaryB) : Prop :=
  ∀ h h', ReachedB decl dom0 A h → ReachedB decl dom0 A h' →
    h.map (viewB decl shared wall isolated) = h'.map (viewB decl shared wall isolated) →
    enabledChangesB E decl wall isolated ℓ dom0 h = enabledChangesB E decl wall isolated ℓ dom0 h' →
    (newEvent dom0 h (A h)).bind (progCtx decl) = (newEvent dom0 h' (A h')).bind (progCtx decl) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind allocBaseB = some p → (newEvent dom0 h' (A h')).bind allocBaseB = some q →
      p = q) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind allocGenB = some p → (newEvent dom0 h' (A h')).bind allocGenB = some q →
      p = q) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind readFromB = some p → (newEvent dom0 h' (A h')).bind readFromB = some q →
      p = q) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind ctEqFromB = some p → (newEvent dom0 h' (A h')).bind ctEqFromB = some q →
      p = q) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind nonceFromB = some p → (newEvent dom0 h' (A h')).bind nonceFromB = some q →
      p = q) ∧
    (newEvent dom0 h (A h)).bind glitchOfB = (newEvent dom0 h' (A h')).bind glitchOfB ∧
    ((newEvent dom0 h (A h)).bind (progCtx decl) = none → (newEvent dom0 h (A h)).bind glitchOfB = none →
      (newEvent dom0 h (A h)).map (shapeOf decl) = (newEvent dom0 h' (A h')).map (shapeOf decl)) ∧
    (newEvent dom0 h (A h)).bind (privPayloadB decl) = (newEvent dom0 h' (A h')).bind (privPayloadB decl)

/-- The events of the execution that satisfy `p`. -/
def Execution.countEv (x : Execution) (p : Ev → Bool) : Nat :=
  ((List.range x.size).filter fun i => (x.event i).any p).length

/-- The adversary lets an answer to a random question reach a context only for a question the context asked
    and not yet had answered, as over A (`Adversary.OncePerAsk`). -/
def AdversaryB.OncePerAsk (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) : Prop :=
  ∀ h c m, ReachedB decl dom0 A h → newEvent dom0 h (A h) = some (.recv c m) → decl.random m.qid ≠ [] →
    (lastExec dom0 h).countEv (fun e => match e with | .recv c' m' => c' == c && m'.qid == m.qid | _ => false) <
      (lastExec dom0 h).countEv (fun e => match e with | .ask c' q => c' == c && q == m.qid | _ => false)

/-- `A` and `A'` differ in at most one answer to the private question `q`. -/
def NeighbourB (dom0 : Ctx → Nat) (q : Nat) (A A' : AdversaryB) : Prop :=
  ∃ k, ∀ h, A' h = A h ∨
    ((lastExec dom0 h).answersTo q = k ∧ ∃ c m m', newEvent dom0 h (A h) = some (.recv c m) ∧ m.qid = q ∧
      m'.qid = q ∧ m'.label = m.label ∧
      A' h = { A h with event := fun i => if i = (A h).size - 1 then some (.recv c m') else (A h).event i })

/-- The probabilistic guarantees over the executions `E` of B, as over machine A: each up to the first crash
    or fault. -/
def ProbGuaranteesB (E : Execution → Prop) (decl : Decl) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat)
    (dom0 : Ctx → Nat) : Prop :=
  (∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) → ∀ A : AdversaryB, A.Valid E decl dom0 → A.OncePerAsk decl dom0 →
    (∀ c n p r, (c, n, p, r) ∈ decl.ends → ∀ k,
      probB decl dom0 A (fun h => StepsWithoutEndB E dom0 c n (beforeHwB h)) k ≤ 1 - (p : ℚ) / r) ∧
    (∀ c, decl.terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ k,
      probB decl dom0 A (fun h => StepsWithoutEndB E dom0 c n (beforeHwB h)) k ≤ ε) ∧
    (∀ c b, decl.expected c = some b → ∀ k,
      expB decl dom0 A (fun h => ((lastExec dom0 (beforeHwB h)).actsOf c : ℚ)) k ≤ b) ∧
    (∀ q p r A', decl.privacy q = some (p, r) → A.Blind E decl shared wall isolated ℓ dom0 → A'.Valid E decl dom0 → A'.OncePerAsk decl dom0 →
      A'.Blind E decl shared wall isolated ℓ dom0 →
      NeighbourB dom0 q A A' → ∀ k (T : List (Ctx × Nat × Nat × Nat) × List Nat → Prop),
        probB decl dom0 A (fun h => T ((lastExec dom0 (beforeHwB h)).sends, (lastExec dom0 (beforeHwB h)).sendTimes wall isolated)) k ≤
          (p : ℚ) / r * probB decl dom0 A' (fun h => T ((lastExec dom0 (beforeHwB h)).sends, (lastExec dom0 (beforeHwB h)).sendTimes wall isolated)) k) ∧
    (∀ q p r b, decl.guess q = some (p, r, b) → decl.random q ≠ [] → A.Blind E decl shared wall isolated ℓ dom0 →
      ∀ (G : List (List (Option (Ev × Bool)) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) ×
          List Nat) × List ((Ctx → Prop) × Nat) → Nat) k,
        probB decl dom0 A (fun h => (lastExec dom0 (beforeHwB h)).answersAll ≤ b ∧
          (lastExec dom0 (beforeHwB h)).firstAnswer q =
            some (G ((beforeHwB h).map (viewB decl shared wall isolated), enabledChangesB E decl wall isolated ℓ dom0 (beforeHwB h)))) k ≤ (p : ℚ) / r)

end Gabbro.Core.Axiomatic
