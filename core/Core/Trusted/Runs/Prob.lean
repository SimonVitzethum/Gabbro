module

public import Core.Trusted.Runs.Fair
public import Core.Trusted.Runs.Draws
public import Core.Trusted.Runs.Shared

/-
  Probabilities over machine A. A probabilistic bound is a property of the program itself, decided by the
  checker ahead of time: it holds whatever the scheduler and the outside do. A run is driven by an
  adversary: an arbitrary function of the history of the run so far that picks the next step (a step of a
  context, a step of the outside, a crash or a fault when the hardware has them, or waiting), so the
  scheduler, every answer of the outside and the hardware stay adversarial; the bounds are claimed up to the
  first crash or fault of memory, which no program logic controls. Only the answers to the declared random
  questions are drawn: when the adversary lets such an answer arrive, its payload is drawn with the declared
  weights, independently of everything before. Probabilities and expectations are taken over these draws, for
  the first `n` steps, as finite sums over the rationals. The legs over them: every declared bound on ending, almost-sure ending, every declared bound on the expected number of steps (for every adversary), and, for
  every adversary that decides from its view only (which context acts and the outside's own steps, never
  the program's data or a private or random answer; every message sent with its time, the shared timing
  cells, and the changes of which contexts can act): differential privacy of the declared private sources
  (changing one private answer changes any sent-message set's probability by at most the declared factor)
  and bounds on guessing a random secret (the information-theoretic security form of cryptography).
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
    carries the draw as its payload; every other step is the adversary's. -/
def withDraw (decl : Decl) (u : CSys) (ch : Choice) (d : Nat) : Choice :=
  match randomDraw decl ch.1 with
  | some (c, m, _) =>
    (some (.env (.recv c { m with payload := d })), ⟨(Step.recv c { m with payload := d }).apply u.ref, u.ctl, u.uarch, u.timeline⟩)
  | none => ch

/-- The histories the adversary `A` reaches from `u₀`. -/
def Reached (decl : Decl) (u₀ : CSys) (A : Adversary) : List Choice → Prop :=
  ReachedG (fun _ ch => (randomDraw decl ch.1).map fun r => r.2.2) (fun h ch d => withDraw decl (lastState u₀ h) ch d) A

/-- The adversary makes only steps of A from the code `code`: on every history it reaches, whatever the
    draw the weights can give, the step it leads to is a step of A, or waiting. It also plays the hardware and the host, so it may
    crash the machine or fault memory or a register exactly when the hardware choice has them. -/
def Adversary.Valid (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (A : Adversary) : Prop :=
  ∀ h d, Reached decl u₀ A h → Drawable ((randomDraw decl (A h).1).map fun r => r.2.2) d → CStepOrWait code decl hw (lastState u₀ h) (withDraw decl (lastState u₀ h) (A h) d).1
    (withDraw decl (lastState u₀ h) (A h) d).2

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
    and not yet had answered: the source answers each ask once (the named assumption of the random source),
    so no one draws again until a draw pleases. -/
def Adversary.OncePerAsk (decl : Decl) (u₀ : CSys) (A : Adversary) : Prop :=
  ∀ h c m ws, Reached decl u₀ A h → randomDraw decl (A h).1 = some (c, m, ws) →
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
    `A`: a random answer is drawn with its weights, every other step is the adversary's. -/
def expOf (decl : Decl) (u₀ : CSys) (A : Adversary) (f : List Choice → ℚ) (n : Nat) (h : List Choice) : ℚ :=
  expOfG (fun _ ch => (randomDraw decl ch.1).map fun r => r.2.2) (fun h ch d => withDraw decl (lastState u₀ h) ch d)
    A f n h

open Classical in
/-- The probability that the history after `n` steps from the start satisfies `P`. -/
noncomputable def probOf (decl : Decl) (u₀ : CSys) (A : Adversary) (P : List Choice → Prop) (n : Nat) : ℚ :=
  expOf decl u₀ A (fun h => if P h then 1 else 0) n []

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
    with `k` earlier answers to `q`, `A'` may let the same answer arrive with another payload. -/
def Neighbour (u₀ : CSys) (q : Nat) (A A' : Adversary) : Prop :=
  ∃ k, ∀ h, A' h = A h ∨
    (answersTo q h = k ∧ ∃ c m m', (A h).1 = some (.env (.recv c m)) ∧ m.qid = q ∧ m'.qid = q ∧ m'.label = m.label ∧
      A' h = (some (.env (.recv c m')),
        ⟨(Step.recv c m').apply (lastState u₀ h).ref, (lastState u₀ h).ctl, (lastState u₀ h).uarch,
          (lastState u₀ h).timeline⟩))

/-- What the adversary sees of a step: which context acts, the kind of its step (an access with its access
    kind, a question with its identifier, as B shows it) and whether others can see it, the script of a transient run (never its start or length), and every outside step,
    with the payload of an answer to a random or private question hidden; never the data of the program. Its
    durations it sees through the times of the sends and the shared timing cells (`advView`). -/
def viewOf (decl : Decl) (ch : Choice) : Option CEv :=
  match ch.1 with
  | some (.act c r v _ _ _) => some (.act c (r.map fun st => match st with
      | .access _ _ ev _ _ => .mark c (1000 + (match ev.kind with | .read => 1 | .write => 2 | .rmw => 3))
      | .ask _ q => .mark c (2000 + q)
      | _ => .mark c (st.ctorIdx + 1)) v 0 0 0)
  | some (.spec c _ _ _ _ sc) => some (.spec c 0 0 0 0 sc)
  | some (.glitch c _ r v cap) => some (.glitch c 0 r v cap)
  | some (.env (.recv c m)) =>
    if decl.random m.qid ≠ [] ∨ (decl.privacy m.qid).isSome then some (.env (.recv c { m with payload := 0 }))
    else ch.1
  | e => e

/-- The wall-clock time each message of a history was sent at, in order. -/
def sendTimes (hw : Hw) (h : List Choice) : List Nat :=
  h.flatMap fun ch => (CEv.emit ch.1).filterMap fun r => match r with
    | .send .. => some (hw.wall ch.2.timeline)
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

/-- The contexts that can act after each prefix of the history, with the wall-clock time of that prefix:
    what every scheduler sees, since it never runs a context that cannot act. -/
def enabledSeen (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (h : List Choice) : List ((Ctx → Prop) × Nat) :=
  (List.range (h.length + 1)).map fun j => ((fun c => Enabled code decl hw (lastState u₀ (h.take j)) c), hw.wall (lastState u₀ (h.take j)).timeline)

open Classical in
/-- The changes of the contexts that can act along the history, with wall times, as `sharedSeen` counts
    timing-cell changes; stretches with no change are single entries and steps are not counted. -/
noncomputable def enabledChanges (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (h : List Choice) : List ((Ctx → Prop) × Nat) :=
  changesOf (enabledSeen code decl hw u₀ h)

/-- The adversary decides from its view only: on histories it reaches and cannot tell apart it makes the same
    decisions, as `PickMatch` reads them: which context acts (never what the program does there: which step
    it is, whether others see it), the base of an allocation, which register a fault strikes with what, every
    other step as the view shows it, and which private answer arrives (it never sees a random draw nor the
    program's data, so it cannot choose a private answer from them). Its view includes enabled changes. -/
def Adversary.Blind (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (A : Adversary) : Prop :=
  ∀ h h', Reached decl u₀ A h → Reached decl u₀ A h' → advView decl hw h = advView decl hw h' →
    enabledChanges code decl hw u₀ h = enabledChanges code decl hw u₀ h' →
    actOf (A h).1 = actOf (A h').1 ∧
    (∀ x y, allocBase (A h).1 = some x → allocBase (A h').1 = some y → x = y) ∧
    glitchOf (A h).1 = glitchOf (A h').1 ∧
    (actOf (A h).1 = none → glitchOf (A h).1 = none → viewOf decl (A h) = viewOf decl (A h')) ∧
    privPayload decl (A h).1 = privPayload decl (A h').1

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

/-- Context `c` has taken `n` steps and not stopped by itself. The bounds on ending count the context's own
    steps and its own stop, as B's `StepsWithoutEndB`: a context forced out by another before its own stop counts
    as one that did not end in time (forcing it out never meets a bound it declares); a context that stops taking steps without ending
    (a deadlock) breaks the progress legs instead. -/
def StepsWithoutEnd (_ : CSys) (c : Ctx) (n : Nat) (h : List Choice) : Prop :=
  (n ≤ actsCount c h ∨ ∃ ch ∈ h, ∃ c₀ v d cell w, ch.1 = some (.act c₀ (some (.preempt c₀ c)) v d cell w)) ∧
    ∀ ch ∈ h, ∀ v d cell w, ch.1 ≠ some (.act c (some (.endCtx c)) v d cell w)

/-- The probabilistic guarantees of the code `code` from `u₀`, each over the run up to the first crash or fault of memory
    the hardware or the host takes by itself (a valid adversary takes them exactly when the hardware has
    them): for every valid adversary that lets each random answer arrive once per ask, every declared bound on ending holds, every context declared to end ends almost surely, every declared bound on the expected
    number of steps holds, every private source is differentially private with its declared factor (over the
    sent messages with their times) against every adversary that decides from its view, and no such adversary guesses a declared random secret with
    more than its declared probability. -/
def ProbGuarantees (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) : Prop :=
  (∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum) → ∀ A, A.Valid code decl hw u₀ → A.OncePerAsk decl u₀ →
    (∀ c n p r, (c, n, p, r) ∈ decl.ends → ∀ k,
      probOf decl u₀ A (fun h => StepsWithoutEnd u₀ c n (beforeHw h)) k ≤ 1 - (p : ℚ) / r) ∧
    (∀ c, decl.terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ k,
      probOf decl u₀ A (fun h => StepsWithoutEnd u₀ c n (beforeHw h)) k ≤ ε) ∧
    (∀ c b, decl.expected c = some b → ∀ k, expOf decl u₀ A (fun h => (actsCount c (beforeHw h) : ℚ)) k [] ≤ b) ∧
    (∀ q p r A', decl.privacy q = some (p, r) → A.Blind code decl hw u₀ → A'.Valid code decl hw u₀ → A'.OncePerAsk decl u₀ →
      A'.Blind code decl hw u₀ →
      Neighbour u₀ q A A' → ∀ k (T : List (Ctx × Nat × Nat × Nat) × List Nat → Prop),
        probOf decl u₀ A (fun h => T (sendsOf (beforeHw h), sendTimes hw (beforeHw h))) k ≤
          (p : ℚ) / r * probOf decl u₀ A' (fun h => T (sendsOf (beforeHw h), sendTimes hw (beforeHw h))) k) ∧
    (∀ q p r b, decl.guess q = some (p, r, b) → decl.random q ≠ [] → A.Blind code decl hw u₀ →
      ∀ (G : (List (Option CEv) × List (Ctx × Nat × Nat × Nat) × List ((Nat → Option Nat) × Nat) × List Nat) ×
          List ((Ctx → Prop) × Nat) → Nat) k,
        probOf decl u₀ A (fun h => answersAll (beforeHw h) ≤ b ∧
          firstAnswer q (beforeHw h) =
            some (G (advView decl hw (beforeHw h), enabledChanges code decl hw u₀ (beforeHw h)))) k ≤ (p : ℚ) / r)

end Gabbro.Core.Ref
