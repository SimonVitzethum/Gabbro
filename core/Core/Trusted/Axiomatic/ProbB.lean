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

/-- The execution the adversary's pick leads to with the draw `d`: filled where it is drawn, itself where it is not. -/
def pickBF (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (h : List Execution) (d : Nat) :
    Execution :=
  match rndBF freshRandom decl dom0 h (A h) with
  | some _ => fillBF freshRandom dom0 h (A h) d
  | none => A h

/-- The adversary only extends executions of `E` by one event, on every chain it reaches, whatever draw the weights can
    give; it also plays the hardware and the host, so the event may be a crash or a fault when `E` has them. It records
    what it decides at the event without the event showing it (`Execution.free`), keeps the earlier records and
    records nothing where no event is. -/
def AdversaryB.ValidF (freshRandom : Bool) (E : Execution → Prop) (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB)
  : Prop :=
  ∀ h d, ReachedBF freshRandom decl dom0 A h → Drawable (rndBF freshRandom decl dom0 h (A h)) d →
    let x := pickBF freshRandom decl dom0 A h d
    (lastExec dom0 h).Extends x ∧ x.size = (lastExec dom0 h).size + 1 ∧ E x ∧ (x.free (x.size - 1)).isSome = true ∧
      (∀ i, i < (lastExec dom0 h).size → x.free i = (lastExec dom0 h).free i) ∧ ∀ i, x.size ≤ i → x.free i = none

open Classical in
/-- The chain up to the first execution with a crash or a fault of memory, which no program logic controls (a
    fault of a register is not cut, as over A). -/
noncomputable def beforeHwB (h : List Execution) : List Execution :=
  h.takeWhile fun x => decide (∀ i, x.event i ≠ some .crash ∧
    x.event i ≠ some .crashWarm ∧ ∀ l v, x.event i ≠ some (.fault l v))

/-- The expectation of `f` over the chain after `n` steps from the start. -/
def expB (decl : Decl) (dom0 : Ctx → Nat) (A : AdversaryB) (f : List Execution → ℚ) (n : Nat) : ℚ :=
  expOfG (rndB decl dom0) (fillB dom0) A f n []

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
    (∀ i, x.size ≤ i → y.event i ≠ some .crash ∧ y.event i ≠ some .crashWarm ∧ (∀ l v, y.event i ≠ some (.fault l v)) ∧
      (∀ c' pc r v h, y.event i ≠ some (.glitch c' pc r v h)) ∧
      (∀ c' pc r v h npc, y.event i ≠ some (.glitchPc c' pc r v h npc))) ∧
    ((∃ i, x.size ≤ i ∧ y.AdvancesIn outside c i) ∨
      ∃ i cell w j, x.size ≤ i ∧ y.event i = some (.touch c cell w) ∧
        j < x.size ∧ x.AdvancesIn outside c j)

/-- Context `c` (one never started owes no end once a start was refused, as on A) has not ended in the reached
    execution and is counted so: it has `n` acts, was forced out, or is deadlocked in it, and has not stopped
    by itself. -/
def StepsWithoutEndB (E : Execution → Prop) (outside : Ctx → Bool) (dom0 : Ctx → Nat) (c : Ctx) (n : Nat)
    (h : List Execution) : Prop :=
  ((lastExec dom0 h).StartedThisStart c ∨ ∀ i c₀ c' d, (lastExec dom0 h).event i ≠ some (.spawnFail c₀ c' d)) ∧
  (n ≤ (lastExec dom0 h).actsOf c ∨ (∃ i c₀ hs shp, (lastExec dom0 h).event i = some (.preempt c₀ c hs shp)) ∨
    ¬ ProgressEnabledB E outside (lastExec dom0 h) c) ∧
    ∀ i shp, (lastExec dom0 h).event i ≠ some (.endCtx c shp)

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

/-- The event happens to the program: the hardware or an undeclared party decides it, all of it. -/
def Ev.imposed (e : Ev) : Bool := e.ofHw || (!e.acts && !e.timing)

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
  | .allocFresh c b size _ _ _ kind _ _ _ _ _ => .allocFresh c b size 0 0 0 kind 0 0 (fun _ => none) 0 fun _ => 0
  | .crash => .crash
  | .crashWarm => .crashWarm
  | .fault l v => .fault l v
  | .noise cell w => .noise cell w
  | .writeBack l => .writeBack l
  | .glitch c _ r v h => .glitch c 0 r v h
  | .glitchPc c _ r v h npc => .glitchPc c 0 r v h npc
  | .spec c _ _ _ _ sc _ => .spec c 0 0 0 0 sc 0
  | .ask c q => if decl.outside c = true then .ask c q else .mark c (2000 + q)
  | e => if decl.outside e.ctx = true ∨ e.imposed = true then e else .mark e.ctx (e.ctorIdx + 1)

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
    script, and of a lock event the lock (how stale a program read is, `staleB` tells); every outside event and every
    hardware event (a noise with its cell and value, a write-back with its line), with an answer payload and
    an outside write's value hidden unless the label of the cell holding its location flows to `ℓ`; never
    program data. -/
noncomputable def pickB (decl : Decl) (ℓ : Nat) (x : Execution) : Ev → Ev
  | .recv c m => if Flows m.label ℓ then .recv c m else .recv c { m with payload := 0 }
  | .crash => .crash
  | .crashWarm => .crashWarm
  | .fault l v => .fault l v
  | .noise cell w => .noise cell w
  | .writeBack l => .writeBack l
  | .access h e a d =>
    if decl.outside e.ctx = true then
      (if ¬ x.LocAbove x.size e.loc ℓ then .access h e a d else .access h { e with value := 0 } a d)
    else .access ⟨0, 0, false⟩
          { ctx := e.ctx, kind := e.kind, loc := 0, order := e.order, value := 0,
            rf := e.rf, width := 0, ty := 0 } none 0
  | .alloc c base size gen owner label kind purpose dur ly shp =>
    if decl.outside c = true then .alloc c base size gen owner label kind purpose dur ly shp
    else .alloc c base 0 0 0 0 kind 0 0 (fun _ => none) 0
  | .spec c _ _ _ _ sc _ => .spec c 0 0 0 0 sc 0
  | .lockAcquire c l rank => .lockAcquire c l rank
  | .lockWait c l => .lockWait c l
  | .lockRelease c l => .lockRelease c l
  | .glitch c _ r v h => .glitch c 0 r v h
  | .glitchPc c _ r v h npc => .glitchPc c 0 r v h npc
  | .drainDev l => .drainDev l
  | .drainDevTo h e v => .drainDevTo h e v
  | e => if decl.outside e.ctx = true ∨ e.imposed = true then e else .mark e.ctx (e.ctorIdx + 1)

/-- An event of the program: a context of the program acts (not the outside, the hardware or an answer). -/
def programEv (decl : Decl) (e : Ev) : Bool := !decl.outside e.ctx && e.acts

/-- The base of the allocation an event makes. -/
def allocBaseB : Ev → Option Nat
  | .alloc _ base .. | .allocFresh _ base .. => some base
  | _ => none

/-- Whether an allocation or a start of a context is made (`true`) or refused (`false`), if the event is one: the
    environment decides it, so it is the adversary's choice. -/
def allocOutcomeB : Ev → Option Bool
  | .alloc .. | .allocFresh .. => some true
  | .allocFail .. => some false
  | .spawn .. => some true
  | .spawnFail .. => some false
  | .access _ e _ _ => e.exch.join.map (!·)
  | _ => none

/-- The comparison result an event reveals. -/
def Ev.told : Ev → Option Nat
  | .ctEq _ _ _ _ _ _ t => t
  | _ => none

/-- The generation of the allocation an event makes. -/
def allocGenB : Ev → Option Nat
  | .alloc _ _ _ gen .. | .allocFresh _ _ _ gen .. => some gen
  | _ => none

/-- The context an event of the program is of, if it is one. -/
def progCtx (decl : Decl) (e : Ev) : Option Ctx := if programEv decl e then some e.ctx else none

/-- A fault of a register without the address it strikes at: context, register, contents, handle and the address it goes
    to, if it sets one. -/
def glitchOfB : Ev → Option (Ctx × Nat × Nat × Handle × Option Nat)
  | .glitch c _ r v h => some (c, r, v, h, none)
  | .glitchPc c _ r v h npc => some (c, r, v, h, some npc)
  | _ => none

/-- The contents of the cell an allocation makes, if the event is one: zero (`none`) or what was left there. -/
def allocContentB : Ev → Option (Option (Nat → Nat))
  | .alloc .. => some none
  | .allocFresh _ _ _ _ _ _ _ _ _ _ _ content => some (some content)
  | _ => none

/-- The last events `a` of `x` and `b` of `x'` leave the same behind where the environment is free and the events do not
    tell, as A's `SameLeft`: what they record (the registers after a crash, those a transient sample finds, the answers
    between an instruction and its tick) and what a fresh cell holds. -/
def SameLeftB (x x' : Execution) (a b : Option Ev) : Prop :=
  x.free (x.size - 1) = x'.free (x'.size - 1) ∧
    ∀ p q, a.bind allocContentB = some p → b.bind allocContentB = some q → p = q

open Classical in
/-- How stale the reads the last event of `x` makes for the program are: each word and its bytes (an access, the word a
    write of a part goes into, both words of a comparison, a nonce) with the number of its updates that may still hold
    there and lie after the one it reads
    from (a write lost at a crash counts no more; an outside read shows its source in `pickB`). -/
noncomputable def staleB (decl : Decl) (x : Execution) (ev : Ev) : List ((Nat × Bytes) × Nat) :=
  let n := fun (l : Nat) (rf : Option Nat) (p : Bytes) => ((l, p), ((List.range (x.size - 1)).filter fun u =>
    decide ((x.Updates u l ∧ (p = {} ∨ x.Meets u p) ∧ x.Survives u l (x.size - 1)) ∧ ∀ w, rf = some w → w < u)).length)
  match ev with
  | .access _ e _ _ => if decl.outside e.ctx = true then [] else
      (if e.kind = .write then [] else [n e.loc e.rf e.part]) ++
        if e.kind = .read ∨ e.part = {} then [] else [n e.loc e.base {}]
  | .ctEq _ a b _ fa fb _ => [n a.base fa {}, n b.base fb {}]
  | .crypto _ _ (some (l, _)) _ _ _ nf => [n l nf {}]
  | _ => []

/-- Two adversary-added events are the same at level `ℓ`, as A's `PickMatch`: a program event is its
    context's choice (of the allocation outcome when both try: provider grants/refuses; of base/generation
    when both allocate — B generation is the adversary's and a key's identity rests on it; of how stale a read
    is when both read the same word, `staleB`: which write it reads from is the hardware's choice; of what the
    environment leaves behind, `SameLeftB`), never of what the program does there or the data it
    reads/compares/takes as nonce there, and never of an event index; a register fault is the choice of
    register/contents/target, not of struck address; every other event as `pickB` shows. -/
def PickMatchB (decl : Decl) (ℓ : Nat) (x x' : Execution) (a b : Option Ev) : Prop :=
  a.bind (progCtx decl) = b.bind (progCtx decl) ∧
    (∀ p q, a.bind allocBaseB = some p → b.bind allocBaseB = some q → p = q) ∧
    (∀ p q, a.bind allocGenB = some p → b.bind allocGenB = some q → p = q) ∧
    a.bind glitchOfB = b.bind glitchOfB ∧
    (a.bind (progCtx decl) = none → a.bind glitchOfB = none → a.map (pickB decl ℓ x) = b.map (pickB decl ℓ x')) ∧
    (∀ p q, a.bind allocOutcomeB = some p → b.bind allocOutcomeB = some q → p = q) ∧
    (∀ (i : Nat) (p q : (Nat × Bytes) × Nat), (a.elim [] (staleB decl x))[i]? = some p →
      (b.elim [] (staleB decl x'))[i]? = some q → p.1 = q.1 → p.2 = q.2) ∧ SameLeftB x x' a b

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

/-- The events two chains added so far look the same at `ℓ`, one by one, as over A. -/
def SamePicksB (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat) (h h' : List Execution) : Prop :=
  h.length = h'.length ∧ ∀ (k : Nat) (x x' : Execution), h[k]? = some x → h'[k]? = some x' →
    PickMatchB decl ℓ x x' (newEvent dom0 (h.take k) x) (newEvent dom0 (h'.take k) x')

/-- The adversary decides at level `ℓ` from what the observer sees (`obs`) and from the events it added so far
    (`SamePicksB`): on chains the same in both, the events it adds look the same at `ℓ`. -/
def AdversaryB.BlindAtF {Obs : Type} (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat)
  (obs : List Execution → Obs) (A : AdversaryB) : Prop :=
  ∀ h h', ReachedBF freshRandom decl dom0 A h → ReachedBF freshRandom decl dom0 A h' → obs h = obs h' →
    SamePicksB decl dom0 ℓ h h' → PickMatchB decl ℓ (A h) (A h') (newEvent dom0 h (A h)) (newEvent dom0 h' (A h'))

/-- Two adversaries add events that look the same at `ℓ` on chains with the same observation and events
    (`SamePicksB`): they differ only in secret payloads; the result of a revealed comparison is a choice too where both
    make one, as over A (`Hw.simulated`). -/
def AdversaryB.SameLowF {Obs : Type} (freshRandom : Bool) (decl : Decl) (dom0 : Ctx → Nat) (ℓ : Nat)
  (obs : List Execution → Obs) (A A' : AdversaryB) : Prop :=
  ∀ h h', ReachedBF freshRandom decl dom0 A h → ReachedBF freshRandom decl dom0 A' h' → obs h = obs h' →
    SamePicksB decl dom0 ℓ h h' → PickMatchB decl ℓ (A h) (A' h') (newEvent dom0 h (A h)) (newEvent dom0 h' (A' h')) ∧
      ∀ p q, (newEvent dom0 h (A h)).bind Ev.told = some p → (newEvent dom0 h' (A' h')).bind Ev.told = some q → p = q

/-- Noninterference in probability over `E` at `ℓ` for `obs`, as over A: two valid adversaries deciding
    from the observation and adding the same events there give every observation set the same probability.
    Declared weights positive (zero-sum collapses probabilities to `0` past a draw); each adversary lets a
    random answer arrive at most once per ask only under row 17; probabilities are `probBF freshRandom`'s
    (argument caller-supplied, at the goal `h.freshRandom`; payload drawn afresh only under row 17, else
    the adversary's, as in `ProbGuaranteesB`). -/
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

/-- `A` and `A'` decide alike from their views only, as over A: on chains they cannot tell apart they make the
    same decisions, as `PickMatchB` reads them (including whether an allocation is granted, how stale a read
    is and what is left behind), and let the same private answer arrive; `free = some (q, k)` excepts the
    payload of the answer to `q` that comes after `k` earlier ones. -/
def AdversaryB.AlikeF (freshRandom : Bool) (E : Execution → Prop) (decl : Decl) (shared : Nat → Bool)
    (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat) (dom0 : Ctx → Nat) (free : Option (Nat × Nat))
    (A A' : AdversaryB) : Prop :=
  ∀ h h', ReachedBF freshRandom decl dom0 A h → ReachedBF freshRandom decl dom0 A' h' →
    h.map (viewB decl shared wall isolated) = h'.map (viewB decl shared wall isolated) →
    enabledChangesB E decl wall isolated ℓ dom0 h = enabledChangesB E decl wall isolated ℓ dom0 h' →
    let a := newEvent dom0 h (A h); let b := newEvent dom0 h' (A' h')
    a.bind (progCtx decl) = b.bind (progCtx decl) ∧
    (∀ p q, a.bind allocBaseB = some p → b.bind allocBaseB = some q → p = q) ∧
    (∀ p q, a.bind allocGenB = some p → b.bind allocGenB = some q → p = q) ∧
    a.bind glitchOfB = b.bind glitchOfB ∧
    (a.bind (progCtx decl) = none → a.bind glitchOfB = none → a.map (shapeOf decl) = b.map (shapeOf decl)) ∧
    (a.bind (privPayloadB decl) = b.bind (privPayloadB decl) ∨ ∃ q k c m, free = some (q, k) ∧
      (lastExec dom0 h).answersTo q = k ∧ a = some (.recv c m) ∧ m.qid = q) ∧
    (∀ p q, a.bind allocOutcomeB = some p → b.bind allocOutcomeB = some q → p = q) ∧
    (∀ (i : Nat) (p q : (Nat × Bytes) × Nat), (a.elim [] (staleB decl (A h)))[i]? = some p →
      (b.elim [] (staleB decl (A' h')))[i]? = some q → p.1 = q.1 → p.2 = q.2) ∧ SameLeftB (A h) (A' h') a b

/-- The adversary decides from its view only, as over A. -/
abbrev AdversaryB.BlindF (freshRandom : Bool) (E : Execution → Prop) (decl : Decl) (shared : Nat → Bool)
    (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat) (dom0 : Ctx → Nat) (A : AdversaryB) : Prop :=
  A.AlikeF freshRandom E decl shared wall isolated ℓ dom0 none A

/-- The probabilistic guarantees over executions `E` of B, as over A: declared random weights positive;
    ending/expected-steps bounds to the first crash/fault, privacy/guessing over the whole chain. The
    `freshRandom` argument is `Hw.freshRandom` (row 17; at the goal `h.freshRandom`): only where set must
    an adversary let each random answer arrive once per ask, and only there is its payload drawn afresh at
    the declared weights (`probBF`); without it the payload is the adversary's (every valid adversary,
    replaying/correlated included). -/
def ProbGuaranteesB (E : Execution → Prop) (decl : Decl) (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) (isolated
  : Nat → Bool) (freshRandom : Bool) (ℓ : Nat)
    (dom0 : Ctx → Nat) (kept : Prop) : Prop :=
  (∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧ ∀ A : AdversaryB, A.ValidF freshRandom E decl dom0 →
    (freshRandom = true → A.OncePerAskF freshRandom decl dom0) →
    (∀ c n p r, (c, n, p, r) ∈ decl.ends → ∀ k,
      probBF freshRandom decl dom0 A (fun h => StepsWithoutEndB E decl.outside dom0 c n (beforeHwB h)) k ≤ 1 - (p : ℚ)
        / r) ∧
    (∀ c, decl.terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ k,
      probBF freshRandom decl dom0 A (fun h => StepsWithoutEndB E decl.outside dom0 c n (beforeHwB h)) k ≤ ε) ∧
    (∀ c b, decl.expected c = some b → ∀ k,
      expBF freshRandom decl dom0 A (fun h => ((lastExec dom0 (beforeHwB h)).actsOf c : ℚ)) k ≤ b) ∧
    (∀ q p r A', decl.privacy q = some (p, r) → kept → A.BlindF freshRandom E decl shared wall isolated ℓ dom0 →
      A'.ValidF freshRandom E decl dom0 →
      (freshRandom = true → A'.OncePerAskF freshRandom decl dom0) →
      A'.BlindF freshRandom E decl shared wall isolated ℓ dom0 →
      (∃ k, A.AlikeF freshRandom E decl shared wall isolated ℓ dom0 (some (q, k)) A') →
      ∀ k (T : List (Ctx × Nat × Nat × Nat) × List Nat × List ((Nat → Option Nat) × Nat) ×
        List ((Ctx → Prop) × Nat) → Prop),
        probBF freshRandom decl dom0 A (fun h => T ((lastExec dom0 h).sends, (lastExec dom0 h).sendTimes wall isolated,
          (lastExec dom0 h).sharedSeen shared wall, enabledChangesB E decl wall isolated ℓ dom0 h)) k ≤
          (p : ℚ) / r * probBF freshRandom decl dom0 A' (fun h => T ((lastExec dom0 h).sends,
            (lastExec dom0 h).sendTimes wall isolated, (lastExec dom0 h).sharedSeen shared wall,
            enabledChangesB E decl wall isolated ℓ dom0 h)) k) ∧
    (∀ q p r b, decl.guess q = some (p, r, b) → kept → decl.random q ≠ [] →
      A.BlindF freshRandom E decl shared wall isolated ℓ dom0 →
      ∀ (G : List (List (Option (Ev × Bool)) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) ×
          List Nat) × List ((Ctx → Prop) × Nat) → Nat) k,
        probBF freshRandom decl dom0 A (fun h => (lastExec dom0 h).answersAll ≤ b ∧
          (lastExec dom0 h).firstAnswer q =
            some (G ((h.map (viewB decl shared wall isolated)), enabledChangesB E decl wall isolated ℓ dom0 h))) k ≤ (p
              : ℚ) / r)

end Gabbro.Core.Axiomatic
