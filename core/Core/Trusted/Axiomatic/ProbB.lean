module

public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Runs.Draws
public import Core.Trusted.Decl
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Timing
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.Secrecy

/- Probabilities over machine B: a run is a chain of executions, each extending the last by one event; an
  adversary picks the next, resolving scheduling, weak reads and outside answers, and only under row 17
  (`freshRandom`) is a declared random answer drawn afresh; without it its payload is the adversary's.
  The legs are those of A, read on events. -/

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

/-- The weights of the draw the new event makes, under the source policy `fresh`: the declared weights
    of a random answer where row 17 is set, no draw where it is not (the payload is then the
    adversary's, replaying ones included). -/
def rndBF (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) :
    Option (List Nat) :=
  match freshRandom with
  | true => rndB decl dom0 h x
  | false => none

/-- The execution `x` under the source policy `fresh`: the fresh draw of `fillB` where row 17 is set,
    `x` itself where it is not. -/
def fillBF (freshRandom : Bool) (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) (d : Nat) :
    Execution :=
  match freshRandom with
  | true => fillB dom0 h x d
  | false => x

/-- An adversary of B: from the chain it picks the next execution. -/
abbrev AdversaryB := List Execution → Execution

/-- The chains the adversary `A` reaches. -/
def ReachedBF (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) : List Execution → Prop :=
  ReachedG (rndBF freshRandom decl dom0) (fillBF freshRandom dom0) A

/-- The adversary only extends executions of `E` by one event, on every chain it reaches, whatever draw the weights can
give;
    it also plays the hardware and the host, so the event may be a crash or a fault when `E` has them. -/
def AdversaryB.ValidF (freshRandom : Bool) (E : Execution → Prop) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB)
  : Prop :=
  ∀ h d, ReachedBF freshRandom decl dom0 A h → Drawable (rndBF freshRandom decl dom0 h (A h)) d →
    let x := fillBF freshRandom dom0 h (A h) d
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

/-- The expectation of `f` over the chain after `n` steps from the start, under the source policy
    `freshRandom`: a random answer is drawn afresh at its declared weights only where row 17 is set;
    without it every step is the adversary's pick, payload included. -/
def expBF (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (f : List Execution → ℚ)
    (n : Nat) : ℚ :=
  expOfG (rndBF freshRandom decl dom0) (fillBF freshRandom dom0) A f n []

open Classical in
/-- The probability under the source policy `freshRandom` (`expBF`). -/
noncomputable def probBF (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB)
    (P : List Execution → Prop) (n : Nat) : ℚ :=
  expBF freshRandom decl dom0 A (fun h => if P h then 1 else 0) n

open Classical in
/-- The instructions context `c` executed in `x`: its ticks, one for each, as A counts its acts. -/
noncomputable def Execution.actsOf (x : Execution) (c : Ctx) : Nat :=
  ((List.range x.size).filter fun i => decide (∃ d _rd, x.event i = some (.tick c d _rd))).length

/-- Context `c` can progress after `x` in `E`: some execution of `E` extending `x` without a crash, fault
    or glitch reaches a synchronising event of `c`, or the touch of its last instruction whose synchronising
    effect already lies in `x` (that touch alone completes the synchronising step, as A's `ProgressEnabled`
    counts the step; the touch of a merely pending non-synchronising instruction does not). A context
    merely stalled behind another that can run on to unblock it is not blocked; only a context in a
    deadlock cycle, from which no such extension exists, is. -/
def ProgressEnabledB (E : Execution → Prop) (outside : Ctx → Bool) (x : Execution) (c : Ctx) : Prop :=
  ∃ y, E y ∧ x.Extends y ∧
    (∀ i, x.size ≤ i → y.event i ≠ some .crash ∧ (∀ l v, y.event i ≠ some (.fault l v)) ∧
      ∀ c' pc r v h, y.event i ≠ some (.glitch c' pc r v h)) ∧
    ((∃ i, x.size ≤ i ∧ y.AdvancesIn outside c i) ∨
      ∃ i cell w j, x.size ≤ i ∧ y.event i = some (.touch c cell w) ∧
        j < x.size ∧ x.AdvancesIn outside c j)

/-- Context `c` has not ended in the reached execution and is counted as not ended: it has `n` acts, was
    forced out, or is deadlocked in it, and has not stopped by itself. -/
def StepsWithoutEndB (E : Execution → Prop) (outside : Ctx → Bool) (dom0 : Ctx → Nat) (c : Ctx) (n : Nat)
    (h : List Execution) : Prop :=
  (n ≤ (lastExec dom0 h).actsOf c ∨ (∃ i c₀ hs, (lastExec dom0 h).event i = some (.preempt c₀ c hs)) ∨
    ¬ ProgressEnabledB E outside (lastExec dom0 h) c) ∧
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

/-- What the adversary sees of an event: an outside or hardware event as it is; a program event only as its
    context and kind (an access kind, a question identifier, the base of an allocation it makes, whose
    generation it does not see as A's `viewOf`, a transient run's script, never its start or length); an
    answer to a random or private question without its payload. -/
def shapeOf (decl : Decl) : Ev → Ev
  | .recv c m =>
    if decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome then .recv c { m with payload := 0 } else .recv c m
  | .access h e a d => if decl.outside e.ctx = true then .access h e a d else .mark e.ctx (1000 +
    (match e.kind with
      | .read => 1 | .write => 2 | .rmw => 3))
  | .alloc c base size _ _ _ kind _ _ _ _ => .alloc c base size 0 0 0 kind 0 0 (fun _ => none) 0
  | .crash => .crash
  | .fault l v => .fault l v
  | .noise cell w => .noise cell w
  | .writeBack l => .writeBack l
  | .glitch c _ r v h => .glitch c 0 r v h
  | .spec c _ _ _ _ sc _ => .spec c 0 0 0 0 sc 0
  | .ask c q => if decl.outside c = true then .ask c q else .mark c (2000 + q)
  | e => if decl.outside e.ctx = true then e else .mark e.ctx (e.ctorIdx + 1)

/-- The time each message was sent at, in order, as `wallAt` times it: the wall time after the send's tick,
    as the receiving party times an arrival with its own clock. -/
noncomputable def Execution.sendTimes (x : Execution) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) : List Nat
  :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.send c ..) => some (x.wallAt wall i)
    | _ => none

/-- The adversary's view of an execution: each event's shape with its visibility, the messages sent, the
    shared timing cells with their change times, and each send time: it may decide on timing too. -/
noncomputable def viewB (decl : Decl) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (x :
  Execution) :
    List (Option (Ev × Bool)) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) × List Nat :=
  ((List.range x.size).map fun i => (x.event i).map fun e =>
      (shapeOf decl e, visibleAfter x.durRegion ((List.range i).filterMap x.event) e),
    x.sends, x.sharedSeen shared wall, x.sendTimes wall isolated)

open Classical in
/-- What an adversary of B may decide from at level `ℓ` of the event it adds to `x`, as A's `pickOf`: of a
    program event its context and kind, of a fresh allocation its address and kind, of a transient run its
    script, of a read the write it reads from, and of a lock event the lock; every outside event and every
    hardware event (a noise with its cell and value, a write-back with its line), with an answer payload and
    an outside write's value hidden unless the label of the cell holding its location flows to `ℓ`; never
    program data. -/
noncomputable def pickB (decl : Decl) (ℓ : Nat) (x : Execution) : Ev → Ev
  | .recv c m => if Flows m.label ℓ then .recv c m else .recv c { m with payload := 0 }
  | .crash => .crash
  | .fault l v => .fault l v
  | .noise cell w => .noise cell w
  | .writeBack l => .writeBack l
  | .access h e a d =>
    if decl.outside e.ctx = true then
      (if ¬ x.LocAbove x.size e.loc ℓ then .access h e a d else .access h { e with value := 0 } a d)
    else .access ⟨0, 0, false⟩ ⟨e.ctx, e.kind, 0, e.order, 0, e.rf, 0, 0, 0⟩ none 0
  | .alloc c base size gen owner label kind purpose dur ly shp =>
    if decl.outside c = true then .alloc c base size gen owner label kind purpose dur ly shp
    else .alloc c base 0 0 0 0 kind 0 0 (fun _ => none) 0
  | .spec c _ _ _ _ sc _ => .spec c 0 0 0 0 sc 0
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockWait c l => .lockWait c l
  | .lockRelease c l => .lockRelease c l
  | .glitch c _ r v h => .glitch c 0 r v h
  | .drainDev l => .drainDev l
  | e => if decl.outside e.ctx = true then e else .mark e.ctx (e.ctorIdx + 1)

/-- An event of the program: a context of the program acts (not the outside, the hardware or an answer). -/
def programEv (decl : Decl) (e : Ev) : Bool := !decl.outside e.ctx && e.acts

/-- The base of the allocation an event makes. -/
def allocBaseB : Ev → Option Nat
  | .alloc _ base .. => some base
  | _ => none

/-- Whether an allocation event succeeds (`true`) or is refused (`false`), if it is one: the provider decides it,
    so it is the adversary's choice. -/
def allocOutcomeB : Ev → Option Bool
  | .alloc .. => some true
  | .allocFail .. => some false
  | _ => none

/-- The generation of the allocation an event makes. -/
def allocGenB : Ev → Option Nat
  | .alloc _ _ _ gen .. => some gen
  | _ => none

/-- The context an event of the program is of, if it is one. -/
def progCtx (decl : Decl) (e : Ev) : Option Ctx := if programEv decl e then some e.ctx else none

/-- A fault of a register without its address: context, register, contents and handle. -/
def glitchOfB : Ev → Option (Ctx × Nat × Nat × Handle)
  | .glitch c _ r v h => some (c, r, v, h)
  | _ => none

/-- Two events an adversary adds are the same at level `ℓ`, as A's `PickMatch`: an event of the program is the
    choice of its context (of the outcome when both try to allocate: the provider grants or refuses; of the
    base and generation when both allocate: in B the generation is the
    adversary's to choose and a key's identity rests on it), never of what the program does there or of a
    value it reads, compares or takes as a nonce there (a blind adversary cannot choose those, so asking them
    equal would leave no blind adversary for a program that reads a secret), and never of an event index;
    a fault of a register
    the choice of the register and its contents, not of the address it strikes at; every other event as
    `pickB` shows it. -/
def PickMatchB (decl : Decl) (ℓ : Nat) (x x' : Execution) (a b : Option Ev) : Prop :=
  a.bind (progCtx decl) = b.bind (progCtx decl) ∧
    (∀ p q, a.bind allocBaseB = some p → b.bind allocBaseB = some q → p = q) ∧
    (∀ p q, a.bind allocGenB = some p → b.bind allocGenB = some q → p = q) ∧
    a.bind glitchOfB = b.bind glitchOfB ∧
    (a.bind (progCtx decl) = none → a.bind glitchOfB = none → a.map (pickB decl ℓ x) = b.map (pickB decl ℓ x')) ∧
    (∀ p q, a.bind allocOutcomeB = some p → b.bind allocOutcomeB = some q → p = q)

/-- The events of the execution that satisfy `p`. -/
def Execution.countEv (x : Execution) (p : Ev → Bool) : Nat :=
  ((List.range x.size).filter fun i => (x.event i).any p).length

/-- The adversary lets an answer to a random question reach a context only for a question the context asked
    and not yet had answered, as over A (`Adversary.OncePerAskF`): the source policy of row 17, assumed by
    `ProbGuaranteesB` only where its `freshRandom` argument is set. -/
def AdversaryB.OncePerAskF (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) : Prop :=
  ∀ h c m, ReachedBF freshRandom decl dom0 A h → newEvent dom0 h (A h) = some (.recv c m) → decl.random m.qid ≠ [] →
    (lastExec dom0 h).countEv (fun e => match e with | .recv c' m' => c' == c && m'.qid == m.qid | _ => false) <
      (lastExec dom0 h).countEv (fun e => match e with | .ask c' q => c' == c && q == m.qid | _ => false)

/-- The adversary decides at level `ℓ` from what the observer sees (`obs`): on chains it reaches with the
    same observation, the events it adds look the same at `ℓ`. -/
def AdversaryB.BlindAtF {Obs : Type} (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat)
  (obs : List Execution → Obs)
    (A : AdversaryB) : Prop :=
  ∀ h h', ReachedBF freshRandom decl dom0 A h → ReachedBF freshRandom decl dom0 A h' → obs h = obs h' →
    PickMatchB decl ℓ (A h) (A h') (newEvent dom0 h (A h)) (newEvent dom0 h' (A h'))

/-- Two adversaries add events that look the same at `ℓ` on chains they reach with the same observation:
    they differ only in secret payloads. -/
def AdversaryB.SameLowF {Obs : Type} (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat)
  (obs : List Execution → Obs)
    (A A' : AdversaryB) : Prop :=
  ∀ h h', ReachedBF freshRandom decl dom0 A h → ReachedBF freshRandom decl dom0 A' h' → obs h = obs h' →
    PickMatchB decl ℓ (A h) (A' h') (newEvent dom0 h (A h)) (newEvent dom0 h' (A' h'))

/-- Noninterference in probability over `E` at `ℓ` for `obs`, as over A: two valid adversaries deciding
    from the observation and adding the same events there give every set of observations the same
    probability. The declared weights are positive (a zero-sum weight collapses every probability
    past a draw to `0`), each adversary lets a random answer arrive at most once per ask only under
    row 17, and the probabilities are those of the field-dependent draw (`probBF freshRandom`; the
    argument is caller-supplied, at the goal `h.freshRandom`): a random answer's payload is drawn
    afresh only under row 17, and is
    the adversary's choice without it, as in `ProbGuaranteesB`. -/
def ProbNoninterferentB {Obs : Type} (E : Execution → Prop) (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat)
    (obs : List Execution → Obs) (freshRandom : Bool) : Prop :=
  (∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧
  ∀ A A' : AdversaryB, A.ValidF freshRandom E decl dom0 → A'.ValidF freshRandom E decl dom0 →
    (freshRandom = true → A.OncePerAskF freshRandom decl dom0) →
    (freshRandom = true → A'.OncePerAskF freshRandom decl dom0) →
    A.BlindAtF freshRandom decl dom0 ℓ obs →
    A'.BlindAtF freshRandom decl dom0 ℓ obs → A.SameLowF freshRandom decl dom0 ℓ obs A' →
    ∀ k (T : Obs → Prop), probBF freshRandom decl dom0 A (fun h => T (obs h)) k =
      probBF freshRandom decl dom0 A' (fun h => T (obs h)) k

/-- The payload of an answer to a private question the event lets arrive, which the adversary chooses. -/
def privPayloadB (decl : Decl) : Ev → Option Nat
  | .recv _ m => if decl.random m.qid = [] ∧ (decl.privacy m.qid).isSome then some m.payload else none
  | _ => none

/-- The contexts that can act after each prefix of the chain (`EnabledB`), with the time the observer at
    `ℓ` sees there, as A's `enabledSeen`. -/
noncomputable def enabledSeenB (E : Execution → Prop) (decl : Decl) (wall : List (Ctx × Nat) → Nat) (isolated : Nat →
  Bool) (ℓ : Nat) (dom0 : Ctx → Nat) (h : List Execution) : List ((Ctx → Prop) × Nat) :=
  (List.range (h.length + 1)).map fun j => ((fun c => EnabledB E (lastExec dom0 (h.take j)) c), (lastExec dom0 (h.take
    j)).obsTime wall isolated decl.level ℓ (lastExec dom0 (h.take j)).size)

open Classical in
/-- The changes of the contexts that can act along the chain, with observer times, as A's `enabledChanges`. -/
noncomputable def enabledChangesB (E : Execution → Prop) (decl : Decl) (wall : List (Ctx × Nat) → Nat) (isolated : Nat →
  Bool) (ℓ : Nat) (dom0 : Ctx → Nat) (h : List Execution) : List ((Ctx → Prop) × Nat) :=
  changesB (enabledSeenB E decl wall isolated ℓ dom0 h)

/-- The adversary decides from its view only, as over A: on chains it cannot tell apart it makes the same
    decisions, as `PickMatchB` reads them (including whether an allocation is granted), and lets the same private
    answer arrive. -/
def AdversaryB.BlindF (freshRandom : Bool) (E : Execution → Prop) (decl : Decl) (shared : Nat → Bool)
  (wall : List (Ctx × Nat) → Nat)
  (isolated : Nat → Bool) (ℓ : Nat)
    (dom0 : Ctx → Nat) (A : AdversaryB) : Prop :=
  ∀ h h', ReachedBF freshRandom decl dom0 A h → ReachedBF freshRandom decl dom0 A h' →
    h.map (viewB decl shared wall isolated) = h'.map (viewB decl shared wall isolated) →
    enabledChangesB E decl wall isolated ℓ dom0 h = enabledChangesB E decl wall isolated ℓ dom0 h' →
    (newEvent dom0 h (A h)).bind (progCtx decl) = (newEvent dom0 h' (A h')).bind (progCtx decl) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind allocBaseB = some p → (newEvent dom0 h' (A h')).bind allocBaseB = some q →
      p = q) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind allocGenB = some p → (newEvent dom0 h' (A h')).bind allocGenB = some q →
      p = q) ∧
    (newEvent dom0 h (A h)).bind glitchOfB = (newEvent dom0 h' (A h')).bind glitchOfB ∧
    ((newEvent dom0 h (A h)).bind (progCtx decl) = none → (newEvent dom0 h (A h)).bind glitchOfB = none →
      (newEvent dom0 h (A h)).map (shapeOf decl) = (newEvent dom0 h' (A h')).map (shapeOf decl)) ∧
    (newEvent dom0 h (A h)).bind (privPayloadB decl) = (newEvent dom0 h' (A h')).bind (privPayloadB decl) ∧
    (∀ p q, (newEvent dom0 h (A h)).bind allocOutcomeB = some p →
      (newEvent dom0 h' (A h')).bind allocOutcomeB = some q → p = q)

/-- `A` and `A'` differ in at most one answer to the private question `q`. -/
def NeighbourBF (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (q : Nat) (A A' : AdversaryB) : Prop :=
  ∃ k, ∀ h, ReachedBF freshRandom decl dom0 A' h → A' h = A h ∨
    ((lastExec dom0 h).answersTo q = k ∧ ∃ c m m', newEvent dom0 h (A h) = some (.recv c m) ∧ m.qid = q ∧
      m'.qid = q ∧ m'.label = m.label ∧
      A' h = { A h with event := fun i => if i = (A h).size - 1 then some (.recv c m') else (A h).event i })

/-- The probabilistic guarantees over the executions `E` of B, as over machine A: the declared random
    weights are positive; ending and expected-steps bounds hold up to the first crash or fault, and privacy
    and guessing hold over the whole chain. The `freshRandom` argument is `Hw.freshRandom` of the hardware
    choice (row 17; the argument is caller-supplied, at the goal `h.freshRandom`): only where it is
    set must an adversary let each random answer arrive once per ask, and
    only there is a random answer's payload drawn afresh at the declared weights (`probBF`); without it
    the payload is the adversary's, so the leg quantifies over every valid adversary, replaying and
    correlated sources included. -/
def ProbGuaranteesB (E : Execution → Prop) (decl : Decl) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) (isolated
  : Nat → Bool) (freshRandom : Bool) (ℓ : Nat)
    (dom0 : Ctx → Nat) : Prop :=
  (∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧ ∀ A : AdversaryB, A.ValidF freshRandom E decl dom0 →
    (freshRandom = true → A.OncePerAskF freshRandom decl dom0) →
    (∀ c n p r, (c, n, p, r) ∈ decl.ends → ∀ k,
      probBF freshRandom decl dom0 A (fun h => StepsWithoutEndB E decl.outside dom0 c n (beforeHwB h)) k ≤ 1 - (p : ℚ)
        / r) ∧
    (∀ c, decl.terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ k,
      probBF freshRandom decl dom0 A (fun h => StepsWithoutEndB E decl.outside dom0 c n (beforeHwB h)) k ≤ ε) ∧
    (∀ c b, decl.expected c = some b → ∀ k,
      expBF freshRandom decl dom0 A (fun h => ((lastExec dom0 (beforeHwB h)).actsOf c : ℚ)) k ≤ b) ∧
    (∀ q p r A', decl.privacy q = some (p, r) → A.BlindF freshRandom E decl shared wall isolated ℓ dom0 →
      A'.ValidF freshRandom E decl dom0 →
      (freshRandom = true → A'.OncePerAskF freshRandom decl dom0) →
      A'.BlindF freshRandom E decl shared wall isolated ℓ dom0 → NeighbourBF freshRandom decl dom0 q A A' →
      ∀ k (T : List (Ctx × Nat × Nat × Nat) × List Nat × List ((Nat → Option Nat) × Nat) ×
        List ((Ctx → Prop) × Nat) → Prop),
        probBF freshRandom decl dom0 A (fun h => T ((lastExec dom0 h).sends, (lastExec dom0 h).sendTimes wall isolated,
          (lastExec dom0 h).sharedSeen shared wall, enabledChangesB E decl wall isolated ℓ dom0 h)) k ≤
          (p : ℚ) / r * probBF freshRandom decl dom0 A' (fun h => T ((lastExec dom0 h).sends,
            (lastExec dom0 h).sendTimes wall isolated, (lastExec dom0 h).sharedSeen shared wall,
            enabledChangesB E decl wall isolated ℓ dom0 h)) k) ∧
    (∀ q p r b, decl.guess q = some (p, r, b) → decl.random q ≠ [] →
      A.BlindF freshRandom E decl shared wall isolated ℓ dom0 →
      ∀ (G : List (List (Option (Ev × Bool)) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) ×
          List Nat) × List ((Ctx → Prop) × Nat) → Nat) k,
        probBF freshRandom decl dom0 A (fun h => (lastExec dom0 h).answersAll ≤ b ∧
          (lastExec dom0 h).firstAnswer q =
            some (G ((h.map (viewB decl shared wall isolated)), enabledChangesB E decl wall isolated ℓ dom0 h))) k ≤ (p
              : ℚ) / r)

end Gabbro.Core.Axiomatic
