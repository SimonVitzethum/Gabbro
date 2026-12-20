module

public import Core.Trusted.Runs.Fair
public import Core.Trusted.Runs.Draws
public import Core.Trusted.Runs.Shared

/-
  Probabilities over machine A. A probabilistic bound is a property of the program itself, decided by the
  checker ahead of time: it holds whatever the scheduler and the outside do. A run is driven by an
  adversary, an arbitrary function of the history so far, that picks the next step (a context step, an
  outside step, a crash or fault when the hardware has them, or waiting); ending and expected bounds are
  claimed up to the first crash or fault of memory. Only where the hardware carries row 17 (`Hw.freshRandom`)
  are answers to declared random questions drawn afresh, with the declared weights, independently of
  everything before; without the row the payload of every answer is the adversary's choice, as for every
  other answer (replaying and correlated payloads are then runs). Probabilities are finite sums over the
  rationals. The
  legs: every declared bound on ending, almost-sure ending and expected steps (for every adversary), and, for
  adversaries that decide from their view only, differential privacy of the declared private sources and bounds on
  guessing a random secret.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- One step of a run as the adversary picks it: its label and the state after it. -/
abbrev Choice := Option CEv × CSys

/-- An adversary: from the history of the run it picks the next step. -/
abbrev Adversary := List Choice → Choice

/-- The state after the history `h` from `u₀`. -/
def lastState (u₀ : CSys) (h : List Choice) : CSys := (h.getLast?.map Prod.snd).getD u₀

/-- The draw a step makes: an answer to a random question, with the context, the message and the weights. -/
def randomDraw (decl : Decl) : Option CEv → Option (Ctx × Msg × List Nat)
  | some (.env (.recv c m)) => if decl.random m.qid = [] then none else some (c, m, decl.random m.qid)
  | _ => none

/-- The step taken when the adversary picks `ch` in the state `u` and the draw is `d`: a random answer
    carries the draw as its payload; every other step is the adversary's. This is the fresh-draw
    replacement, the semantics of the source only under row 17 (`Hw.freshRandom`); without the row the
    payload stands as the adversary chose it (`withDrawF`, `rndF`). -/
def withDraw (decl : Decl) (u : CSys) (ch : Choice) (d : Nat) : Choice :=
  match randomDraw decl ch.1 with
  | some (c, m, _) =>
    (some (.env (.recv c { m with payload := d })), ⟨(Step.recv c { m with payload := d }).apply u.ref, u.ctl, u.uarch,
      u.timeline⟩)
  | none => ch

/-- The weights of the draw a step makes, under the source policy `fresh`: the declared weights of a
    random answer where the row is set, no draw where it is not (the payload is then the adversary's). -/
def rndF (fresh : Bool) (decl : Decl) (ev : Option CEv) : Option (List Nat) :=
  match fresh with
  | true => (randomDraw decl ev).map fun r => r.2.2
  | false => none

/-- The step a pick becomes under the source policy `fresh`: the fresh draw of `withDraw` where the row
    is set, the pick itself where it is not. -/
def withDrawF (fresh : Bool) (decl : Decl) (u : CSys) (ch : Choice) (d : Nat) : Choice :=
  match fresh with
  | true => withDraw decl u ch d
  | false => ch

/-- The histories the adversary `A` reaches from `u₀` under the source policy `fresh`: a random
    answer's payload is the fresh draw where row 17 is set, the adversary's own payload where it is
    not (`rndF`/`withDrawF`). -/
def ReachedF (fresh : Bool) (decl : Decl) (u₀ : CSys) (A : Adversary) : List Choice → Prop :=
  ReachedG (fun _ ch => rndF fresh decl ch.1) (fun h ch d => withDrawF fresh decl (lastState u₀ h) ch d) A

/-- The adversary makes only steps of A from `code`: on every history it reaches under the source
    policy `fresh`, whatever the draw, the step (the raw pick, payload and successor state included,
    where no draw replaces it) is a step of A or waiting; without row 17 the payloads are arbitrary
    words a source can deliver, but the steps remain steps of the machine. It also plays hardware and
    host, crashing or faulting exactly when allowed. -/
def Adversary.ValidF (fresh : Bool) (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (A : Adversary) : Prop :=
  ∀ h d, ReachedF fresh decl u₀ A h → Drawable (rndF fresh decl (A h).1) d → CStepOrWait code decl hw
    (lastState u₀ h) (withDrawF fresh decl (lastState u₀ h) (A h) d).1
    (withDrawF fresh decl (lastState u₀ h) (A h) d).2

/-- The questions `q` context `c` asked in the history. -/
def asksBy (c : Ctx) (q : Nat) (h : List Choice) : Nat :=
  (h.flatMap fun ch => CEv.emit ch.1).countP fun st => match st with
    | .ask c' q' => c' == c && q' == q
    | _ => false

/-- The answers to question `q` that reached context `c` in the history. -/
def recvsBy (c : Ctx) (q : Nat) (h : List Choice) : Nat :=
  (h.flatMap fun ch => CEv.emit ch.1).countP fun st => match st with
    | .recv c' m => c' == c && m.qid == q
    | _ => false

/-- The adversary lets an answer to a random question reach a context only for a question the context asked
    and not yet had answered: the source answers each ask once. This is the source policy of row 17
    (`Hw.freshRandom`): `ProbGuarantees` assumes it only where the field is set, and without the field
    quantifies over every adversary, ones that let a second answer to one ask arrive included; the
    payloads of those answers are then the adversary's own (`probOfF`), replaying ones included. -/
def Adversary.OncePerAskF (fresh : Bool) (decl : Decl) (u₀ : CSys) (A : Adversary) : Prop :=
  ∀ h c m ws, ReachedF fresh decl u₀ A h → randomDraw decl (A h).1 = some (c, m, ws) →
    recvsBy c m.qid h < asksBy c m.qid h

/-- A step after which no program logic controls the run, as in B (`beforeHwB`): a crash or a fault of memory.
    A fault of a register is not among them: the probabilistic legs hold past it, so a program that declares
    bounds and runs on hardware whose processor faults masks the fault or selects `reliableCompute`. -/
def Choice.byHardware (ch : Choice) : Bool :=
  match ch.1 with
  | some (.env .crash) => true
  | some (.env (.fault ..)) => true
  | _ => false

/-- The history up to the first step the hardware or the host takes by itself. -/
def beforeHw (h : List Choice) : List Choice := h.takeWhile fun ch => !ch.byHardware

/-- The expectation of `f` over the history after `n` more steps from the history `h`, under the adversary
    `A`: a random answer is drawn with its weights, every other step is the adversary's. This fresh-draw
    replacement is the semantics of the source only under row 17 (`Hw.freshRandom`); `ProbGuarantees`
    gates the once-per-ask premise on that field, and a text that declares random weights or a guessing
    bound must select the row for the goal to promise the bounds (`Goal.GabbroGoal`). -/
def expOf (decl : Decl) (u₀ : CSys) (A : Adversary) (f : List Choice → ℚ) (n : Nat) (h : List Choice) : ℚ :=
  expOfG (fun _ ch => (randomDraw decl ch.1).map fun r => r.2.2) (fun h ch d => withDraw decl (lastState u₀ h) ch d)
    A f n h

/-- The expectation under the source policy `fresh`: the fresh draw replaces a random answer's payload
    only where row 17 is set (`fresh = true`); without it every step is the adversary's pick, payload
    included, exactly as for an answer to any other question. -/
def expOfF (fresh : Bool) (decl : Decl) (u₀ : CSys) (A : Adversary) (f : List Choice → ℚ) (n : Nat)
    (h : List Choice) : ℚ :=
  expOfG (fun _ ch => rndF fresh decl ch.1) (fun h ch d => withDrawF fresh decl (lastState u₀ h) ch d)
    A f n h

open Classical in
/-- The probability that the history after `n` steps from the start satisfies `P`. -/
noncomputable def probOf (decl : Decl) (u₀ : CSys) (A : Adversary) (P : List Choice → Prop) (n : Nat) : ℚ :=
  expOf decl u₀ A (fun h => if P h then 1 else 0) n []

open Classical in
/-- The probability under the source policy `fresh` (`expOfF`). -/
noncomputable def probOfF (fresh : Bool) (decl : Decl) (u₀ : CSys) (A : Adversary) (P : List Choice → Prop)
    (n : Nat) : ℚ :=
  expOfF fresh decl u₀ A (fun h => if P h then 1 else 0) n []

/-- The steps context `c` takes in the history. -/
def actsCount (c : Ctx) (h : List Choice) : Nat :=
  (h.filter fun ch => match ch.1 with
    | some (.act c' ..) => decide (c' = c)
    | _ => false).length

/-- The answers to question `q` that arrived in the history. -/
def answersTo (q : Nat) (h : List Choice) : Nat :=
  (h.filter fun ch => match ch.1 with
    | some (.env (.recv _ m)) => decide (m.qid = q)
    | _ => false).length

/-- The messages sent in the history: context, channel, question and payload. -/
def sendsOf (h : List Choice) : List (Ctx × Nat × Nat × Nat) :=
  h.flatMap fun ch => (CEv.emit ch.1).filterMap fun r => match r with
    | .send c m channel _ _ => some (c, channel, m.qid, m.payload)
    | _ => none

/-- The adversaries `A` and `A'` differ in at most one answer to the private question `q`: at the histories
    with `k` earlier answers to `q`, `A'` may let the same answer arrive with another payload. The
    coupling quantifies over the histories `A'` reaches under the field's policy: the privacy leg
    compares the probability of `A'` (its right-hand side), so the coupling is needed exactly along
    `A'` trajectories; on histories only `A` reaches, `probOfF A'` never samples `A'`, so no coupling
    constraint there is needed. -/
def NeighbourF (fresh : Bool) (decl : Decl) (u₀ : CSys) (q : Nat) (A A' : Adversary) : Prop :=
  ∃ k, ∀ h, ReachedF fresh decl u₀ A' h → A' h = A h ∨
    (answersTo q h = k ∧ ∃ c m m', (A h).1 = some (.env (.recv c m)) ∧ m.qid = q ∧ m'.qid = q ∧ m'.label = m.label ∧
      A' h = (some (.env (.recv c m')),
        ⟨(Step.recv c m').apply (lastState u₀ h).ref, (lastState u₀ h).ctl, (lastState u₀ h).uarch,
          (lastState u₀ h).timeline⟩))

/-- What the adversary sees of a step: which context acts, the kind of its step and whether others can see
    it, the base of an allocation it makes (the allocator's own past choices, which it made itself), the
    script of a transient run (never its start or length), and every outside step, with random or private
    answer payloads hidden; never the data of the program. Its durations it sees through send times. -/
def viewOf (decl : Decl) (ch : Choice) : Option CEv :=
  match ch.1 with
  | some (.act c (some (.alloc _ base size _ k _ _ _ _ _)) v _ _ _ rd) =>
    some (.act c (some (.alloc c base size 0 k 0 0 (fun _ => none) false 0)) v 0 0 0 rd)
  | some (.act c r v _ _ _ rd) => some (.act c (r.map fun st => match st with
      | .access _ _ ev _ _ => .mark c (1000 + (match ev.kind with | .read => 1 | .write => 2 | .rmw => 3))
      | .ask _ q => .mark c (2000 + q)
      | _ => .mark c (st.ctorIdx + 1)) v 0 0 0 rd)
  | some (.spec c _ _ _ _ sc _) => some (.spec c 0 0 0 0 sc 0)
  | some (.glitch c _ r v cap) => some (.glitch c 0 r v cap)
  | some (.env (.recv c m)) =>
    if decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome then some (.env (.recv c { m with payload := 0 }))
    else ch.1
  | e => e

/-- The time each message of a history was sent at, in order: the wall time after the send's tick, as the
    receiving party times an arrival with its own clock, so a wait on another domain shows in it. -/
def sendTimes (hw : Hw) (h : List Choice) : List Nat :=
  h.flatMap fun ch => (CEv.emit ch.1).filterMap fun r => match r with
    | .send c .. => some (hw.wall ch.2.wallTimeline)
    | _ => none

/-- The adversary's view of a history: its steps as `viewOf` shows them, every message sent, the states of
    the timing cells it shares with the wall-clock time at each change (`sharedSeen`), as a co-resident party
    with a clock probes them, and the time each message was sent at, as a peer times a reply: it may decide on
    timing too. -/
noncomputable def advView (decl : Decl) (hw : Hw) (h : List Choice) :
    List (Option CEv) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) × List Nat :=
  (h.map (viewOf decl), sendsOf h, sharedSeen hw h, sendTimes hw h)

/-- The base of the allocation a step makes, if it makes one. -/
def allocBase : Option CEv → Option Nat
  | some (.act _ (some (.alloc _ base ..)) ..) => some base
  | _ => none

/-- Whether the allocation a step makes succeeds (`true`) or is refused (`false`), if the step allocates: the
    provider decides it, so it is the adversary's choice. -/
def allocOutcome : Option CEv → Option Bool
  | some (.act _ (some (.alloc ..)) ..) => some true
  | some (.act _ (some (.allocFail ..)) ..) => some false
  | _ => none

/-- The context an act of the program is of, if the choice is one. -/
def actOf : Option CEv → Option Ctx
  | some (.act c ..) => some c
  | _ => none

/-- A fault of a register without its address: context, register and contents. -/
def glitchOf : Option CEv → Option (Ctx × Nat × Nat × Cap)
  | some (.glitch c _ r v cap) => some (c, r, v, cap)
  | _ => none

/-- The payload of an answer to a private question the step lets arrive, which the adversary chooses. -/
def privPayload (decl : Decl) : Option CEv → Option Nat
  | some (.env (.recv _ m)) => if decl.random m.qid = [] ∧ (decl.privacy m.qid).isSome then some m.payload else none
  | _ => none

/-- The time a state shows an outside observer: the wall time of its timeline, since outside
    observations are timed by the wall clock, at every level. -/
noncomputable def obsTimeA (decl : Decl) (hw : Hw) (ℓ : Nat) (u : CSys) : Nat :=
  hw.wall u.wallTimeline

/-- The contexts that can act after each prefix of the history, with the time the observer at `ℓ` sees
    there: what every scheduler sees, since it never runs a context that cannot act. -/
noncomputable def enabledSeen (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat) (h : List Choice) : List ((Ctx
  → Prop) × Nat) :=
  (List.range (h.length + 1)).map fun j => ((fun c => Enabled code decl hw (lastState u₀ (h.take j)) c), obsTimeA decl
    hw ℓ (lastState u₀ (h.take j)))

open Classical in
/-- The changes of the contexts that can act along the history, with observer times, as `sharedSeen` counts
    timing-cell changes; stretches with no change are single entries and steps are not counted. -/
noncomputable def enabledChanges (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat) (h : List Choice) : List
  ((Ctx → Prop) × Nat) :=
  changesOf (enabledSeen code decl hw u₀ ℓ h)

/-- The adversary decides from its view only: on histories it cannot tell apart it makes the same decisions,
    as `PickMatch` reads them (which context acts, never what the program does there; the base of an
    allocation and whether it is granted; which register a fault
    strikes; every other step as the view shows it; which private answer
    arrives, never a random draw's value). Its view includes enabled changes. -/
def Adversary.BlindF (fresh : Bool) (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat) (A : Adversary) : Prop :=
  ∀ h h', ReachedF fresh decl u₀ A h → ReachedF fresh decl u₀ A h' → advView decl hw h = advView decl hw h' →
    enabledChanges code decl hw u₀ ℓ h = enabledChanges code decl hw u₀ ℓ h' →
    actOf (A h).1 = actOf (A h').1 ∧
    (∀ x y, allocBase (A h).1 = some x → allocBase (A h').1 = some y → x = y) ∧
    glitchOf (A h).1 = glitchOf (A h').1 ∧
    (actOf (A h).1 = none → glitchOf (A h).1 = none → viewOf decl (A h) = viewOf decl (A h')) ∧
    privPayload decl (A h).1 = privPayload decl (A h').1 ∧
    (∀ x y, allocOutcome (A h).1 = some x → allocOutcome (A h').1 = some y → x = y)

/-- The answers to questions other than `q` that arrived in the history, in order. -/
def answersBut (q : Nat) (h : List Choice) : List (Ctx × Msg) :=
  h.filterMap fun ch => match ch.1 with
    | some (.env (.recv c m)) => if m.qid = q then none else some (c, m)
    | _ => none

/-- The answers that arrived in the history. -/
def answersAll (h : List Choice) : Nat :=
  (h.filter fun ch => match ch.1 with
    | some (.env (.recv _ _)) => true
    | _ => false).length

/-- The payload of the first answer to question `q` in the history. -/
def firstAnswer (q : Nat) (h : List Choice) : Option Nat :=
  h.findSome? fun ch => match ch.1 with
    | some (.env (.recv _ m)) => if m.qid = q then some m.payload else none
    | _ => none

/-- Context `c` can progress in `u`: some continuation of `u` by steps of A, taking no crash, fault or
    glitch, reaches a synchronising step of `c` (a handle passed on only if the receiver does not hold it
    yet), as B's `ProgressEnabledB`. A context merely stalled behind another that can run on to unblock it
    (a join whose worker can end, a lock whose holder can release, an answer the outside can give) is not
    blocked; only a context in a deadlock cycle, from which no such continuation exists, is. -/
def ProgressEnabled (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (c : Ctx) : Prop :=
  ∃ es u' st v d cell w rd t, ReachesBy (CStep code decl hw) u es u' ∧
    (∀ e ∈ es, e ≠ some (.env .crash) ∧ (∀ l v, e ≠ some (.env (.fault l v))) ∧
      ∀ c' pc r v' cap, e ≠ some (.glitch c' pc r v' cap)) ∧
    CStep code decl hw u' (some (.act c (some st) v d cell w rd)) t ∧
      st.synchronizes (fun d => decl.outside d && !decl.device d) = true ∧ st.givesFresh u'.ref

/-- Context `c` has not ended in `h` and is counted as not ended: it has taken `n` steps, was forced out
    (a context forced out before its own stop counts as not ended in time), or is deadlocked in the last
    state, as B's `StepsWithoutEndB` counts; starving a context that could progress, and stalling the
    context it waits for, are the fairness premise's affair, not this event's. -/
def StepsWithoutEnd (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (c : Ctx) (n : Nat) (h : List Choice) : Prop :=
  (n ≤ actsCount c h ∨ (∃ ch ∈ h, ∃ c₀ v d cell w rd shp, ch.1 = some (.act c₀ (some (.preempt c₀ c shp)) v d cell w rd)) ∨
    ¬ ProgressEnabled code decl hw (lastState u₀ h) c) ∧
    ∀ ch ∈ h, ∀ v d cell w rd shp, ch.1 ≠ some (.act c (some (.endCtx c shp)) v d cell w rd)

/-- The probabilistic guarantees of `code` from `u₀` at level `ℓ`: the declared random weights are positive;
    and for every valid adversary (letting each random answer arrive once per ask only where `hw` carries
    row 17, `freshRandom`, and drawing a random answer's payload afresh at the declared weights only
    there; without the field the payload is the adversary's, so every valid adversary counts, replaying
    and correlated sources included), ending
    and expected-step bounds hold up to the first crash or fault of memory (taken exactly when the hardware
    has them), every private source is differentially private over the whole run (its sent messages with
    their times, the shared timing cells and the enabled changes) against adversaries deciding from their
    view, and no such adversary guesses a declared random secret above its declared probability over the
    whole run. -/
def ProbGuarantees (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat) : Prop :=
  (∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧ ∀ A, A.ValidF hw.freshRandom code decl hw u₀ →
    (hw.freshRandom = true → A.OncePerAskF hw.freshRandom decl u₀) →
    (∀ c n p r, (c, n, p, r) ∈ decl.ends → ∀ k,
      probOfF hw.freshRandom decl u₀ A (fun h => StepsWithoutEnd code decl hw u₀ c n (beforeHw h)) k ≤ 1 - (p : ℚ) / r) ∧
    (∀ c, decl.terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ k,
      probOfF hw.freshRandom decl u₀ A (fun h => StepsWithoutEnd code decl hw u₀ c n (beforeHw h)) k ≤ ε) ∧
    (∀ c b, decl.expected c = some b → ∀ k, expOfF hw.freshRandom decl u₀ A (fun h => (actsCount c (beforeHw h) : ℚ)) k [] ≤ b) ∧
    (∀ q p r A', decl.privacy q = some (p, r) → A.BlindF hw.freshRandom code decl hw u₀ ℓ → A'.ValidF hw.freshRandom code decl hw u₀ →
      (hw.freshRandom = true → A'.OncePerAskF hw.freshRandom decl u₀) →
      A'.BlindF hw.freshRandom code decl hw u₀ ℓ → NeighbourF hw.freshRandom decl u₀ q A A' →
      ∀ k (T : List (Ctx × Nat × Nat × Nat) × List Nat × List ((Nat → Option Nat) × Nat) ×
        List ((Ctx → Prop) × Nat) → Prop),
        probOfF hw.freshRandom decl u₀ A (fun h => T (sendsOf h, sendTimes hw h, sharedSeen hw h,
          enabledChanges code decl hw u₀ ℓ h)) k ≤
          (p : ℚ) / r * probOfF hw.freshRandom decl u₀ A' (fun h => T (sendsOf h, sendTimes hw h, sharedSeen hw h,
            enabledChanges code decl hw u₀ ℓ h)) k) ∧
    (∀ q p r b, decl.guess q = some (p, r, b) → decl.random q ≠ [] → A.BlindF hw.freshRandom code decl hw u₀ ℓ →
      ∀ (G : (List (Option CEv) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) × List Nat) ×
          List ((Ctx → Prop) × Nat) → Nat) k,
        probOfF hw.freshRandom decl u₀ A (fun h => answersAll h ≤ b ∧
          firstAnswer q h =
            some (G (advView decl hw h, enabledChanges code decl hw u₀ ℓ h))) k ≤ (p : ℚ) / r)

end Gabbro.Core.Ref
