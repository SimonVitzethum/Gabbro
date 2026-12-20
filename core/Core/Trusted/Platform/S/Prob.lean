module
public import Core.Trusted.Platform.S.IdealS
public import Core.Trusted.Runs.Draws
/-
  Probabilities on S. A run is driven by an adversary, a function of the history so far that picks the next
  step of S (a thread's instruction, a drain, a system call with the operating system's answer, a write-back,
  a crash or fault when the hardware has them) or waits; only under row 17 (`os.freshRandom`) are the
  answers to the questions declared random drawn afresh, with their declared weights; without it the
  payload is the host's answer. Probabilities and expectations are taken over these draws for the
  first `n` steps, up to the first crash or fault of memory. The statements: noninterference in probability for
  adversaries that see only which thread acts, the steps of the hardware, the observations at `ℓ` and which
  threads can step after each step (`enabledSeenS`);
  the declared bounds on ending, almost-sure ending and expected steps of contexts; differential privacy of
  the declared private questions; and the declared bounds on guessing a random answer.
-/
@[expose] public section
namespace Gabbro.Core.S
open Gabbro.Core.Ref (expOfG ReachedG)
/-- One step as the adversary picks it: an event of S, or waiting, and the state after it. -/
abbrev SChoice := Option SEv × SState
/-- An adversary: from the history it picks the next step. -/
abbrev SAdversary := List SChoice → SChoice
/-- The state after the history from the start. -/
def lastS (os : Os) (h : List SChoice) : SState := (h.getLast?.map Prod.snd).getD (SState.start os)
/-- The history as a trace: each step with the state before it. -/
def traceOf (os : Os) (h : List SChoice) : STrace :=
  (List.range h.length).filterMap fun j => (h[j]?).bind fun ch => ch.1.map fun e => (lastS os (h.take j), e)
section
variable (img : SImage) (os : Os) (hw : SHw)
/-- An answer to a random question is drawn with the question's declared weights. The draw replacement
    (`drawS`/`fillS`) is the source's semantics only under row 17 (`os.freshRandom`, tied by
    `OsOk.freshRandom` to the selected contract); without the field the payload stands as the host
    answered it (`drawSF`/`fillSF`, as over A and B). -/
def drawS (ch : SChoice) : Option (List Nat) :=
  match ch.1 with
  | some (.call _ n args _ _) => match img.io.input n args with
    | some q => if img.decl.random q = [] then none else some (img.decl.random q)
    | none => none
  | _ => none
/-- The step a pick becomes with the draw `d`: a random question answered with `d`. Where the thread
    the call names does not exist there is no call step to answer: the payload is still the draw `d`
    (never the adversary's unchanged payload) and the state stands, so weights hold even off the
    support of a valid adversary, which never makes such a pick. -/
def fillS (h : List SChoice) (ch : SChoice) (d : Nat) : SChoice :=
  match ch.1 with
  | some (.call k n args _ ps) =>
    match (lastS os h).threads k with
    | some t => (some (.call k n args d ps), callState os hw (lastS os h) k t d ps)
    | none => (some (.call k n args d ps), lastS os h)
  | _ => ch
/-- The draw a pick makes under the host's source policy: the declared weights of a random question
    where row 17 is set (`os.freshRandom`), no draw where it is not (the answer is then the host's,
    replaying ones included). -/
def drawSF (ch : SChoice) : Option (List Nat) :=
  match os.freshRandom with
  | true => drawS img ch
  | false => none
/-- The step a pick becomes under the host's source policy: the fresh draw of `fillS` where row 17 is
    set, the pick itself where it is not. -/
def fillSF (h : List SChoice) (ch : SChoice) (d : Nat) : SChoice :=
  match os.freshRandom with
  | true => fillS os hw h ch d
  | false => ch
/-- The histories the adversary reaches under the host's source policy (`drawSF`/`fillSF`). -/
def ReachedSF (A : SAdversary) : List SChoice → Prop :=
  ReachedG (fun _ ch => drawSF img os ch) (fillSF os hw) A
/-- The step the adversary's pick leads to with the draw `d`, under the host's source policy. -/
def pickSF (A : SAdversary) (h : List SChoice) (d : Nat) : SChoice :=
  match drawSF img os (A h) with
  | some _ => fillSF os hw h (A h) d
  | none => A h
/-- The adversary makes only steps of S, or waits, and keeps the host contract: outside writes only through
    open windows (fresh mappings are the machine's). The step is the raw pick where no draw replaces
    it: payload and successor state are the machine's, on every reached history. -/
def ValidSF (A : SAdversary) : Prop :=
  (∀ h, ReachedSF img os hw A h → OutsideKeeps (traceOf os h) img hw hw.confined) ∧
  ∀ h d, ReachedSF img os hw A h → Ref.Drawable (drawSF img os (A h)) d →
    ((pickSF img os hw A h d).1 = none ∧ (pickSF img os hw A h d).2 = lastS os h) ∨
    ∃ e, (pickSF img os hw A h d).1 = some e ∧ SStep img.code os hw (lastS os h) e (pickSF img os hw A h d).2
/-- On S the ask is the call itself: a call step is issued only by a thread standing at its syscall
    instruction, with the call number and arguments of that thread, and the step consumes the call
    (`callState` advances the thread past it), so no second answer to one ask is issued. This is the
    structural once-per-ask clause of S, in place of an `OncePerAskF` premise. -/
def OnceS (A : SAdversary) : Prop :=
  ∀ h d, ReachedSF img os hw A h → Ref.Drawable (drawSF img os (A h)) d →
    ∀ k n args r ps, (pickSF img os hw A h d).1 = some (.call k n args r ps) →
      ∃ t, (lastS os h).threads k = some t ∧ img.code t.rip = some .syscall ∧
        t.reg .rax = n ∧ t.args = args
open Classical in
/-- The probability that the history after `n` steps from the start satisfies `P`. -/
noncomputable def probS (A : SAdversary) (P : List SChoice → Prop) (n : Nat) : ℚ :=
  expOfG (fun _ ch => drawS img ch) (fillS os hw) A (fun h => if P h then 1 else 0) n []
/-- The expectation of `f` over the history after `n` steps from the start. -/
def expS (A : SAdversary) (f : List SChoice → ℚ) (n : Nat) : ℚ :=
  expOfG (fun _ ch => drawS img ch) (fillS os hw) A f n []
/-- The expectation of `f` over the history after `n` steps from the start, under the host's source
    policy: a random answer is drawn afresh at its declared weights only where row 17 is set
    (`os.freshRandom`); without it every step is the adversary's pick, payload included. -/
def expSF (A : SAdversary) (f : List SChoice → ℚ) (n : Nat) : ℚ :=
  expOfG (fun _ ch => drawSF img os ch) (fillSF os hw) A f n []
open Classical in
/-- The probability under the host's source policy (`expSF`). -/
noncomputable def probSF (A : SAdversary) (P : List SChoice → Prop) (n : Nat) : ℚ :=
  expOfG (fun _ ch => drawSF img os ch) (fillSF os hw) A (fun h => if P h then 1 else 0) n []
end
/-- The history up to the first crash or fault of memory, as in A and B: the legs hold past a fault of a
    register. -/
def beforeHwS (h : List SChoice) : List SChoice :=
  h.takeWhile fun ch => match ch.1 with
    | some .crash => false
    | some .crashWarm => false
    | some (.fault ..) => false
    | _ => true
/-- What the adversary at `ℓ` sees of a step: every choice it makes and no secret. Which thread acts; of a
    system call that is no input, the host's answer and stores (the host's choice); which question an input
    asks, and the answers to questions whose declared label is within `ℓ` (as A's `pickOf` shows them; a
    random or private question has a label above the lowest and above every outside party's clearance); every step of
    the hardware; and of a transient run its whole script (where
    it goes, how far, which source each sampled word comes from) and the source of every sample of a party
    sharing the core, never the values they show; the writes of the
    parties outside the program, with the value only where the party's label is within `ℓ`. Never an address
    of code, the arguments of a call, any other answer, or the bytes of a store or of the memory (an input's host
    stores show with its answer, where its label is within `ℓ`, else only where they go: the host's time follows the
    addresses it stores to, and the whole range it fills is touched whatever it stores). A trap
    shows as a step of its thread: the scheduler picks the thread, the hardware decides whether it traps. -/
def viewS (img : SImage) (ℓ : Nat) : Option SEv → Option SEv
  | some (.exec k _) => some (.exec k 0)
  | some (.call k n args r ps) =>
    if (img.io.input n args).isNone then some (.call k 0 [] r ps) else
    if (match img.io.input n args with
      | some q => decide (img.decl.qlabel q &&& ℓ = img.decl.qlabel q)
      | none => true) then some (.call k 0 ((img.io.input n args).toList) r ps)
    else some (.call k 0 ((img.io.input n args).toList) 0 (ps.map fun p => ⟨p.addr, []⟩))
  | some (.trap k) => some (.exec k 0)
  | some (.drain k _) => some (.drain k ⟨0, []⟩)
  | some (.flush k _) => some (.flush k 0)
  | some (.flushDone k _) => some (.flushDone k 0)
  | some (.spec k sc _) => some (.spec k sc [])
  | some (.sampled src _) => some (.sampled src 0)
  | some (.outside party a v) =>
    if img.decl.partyLabel party &&& ℓ = img.decl.partyLabel party then some (.outside party a v)
    else some (.outside party a 0)
  | e => e

section
variable (img : SImage) (os : Os) (hw : SHw)
/-- The threads that can step after each prefix of the history: what every scheduler sees. -/
def enabledSeenS (h : List SChoice) : List (Nat → Prop) :=
  (List.range (h.length + 1)).map fun j k => Enabled img os hw (lastS os (h.take j)) k
/-- The adversaries pick alike where the observer at `ℓ` sees alike, and which threads can step after each
    step (as over A and B). -/
def BlindSF (ℓ : Nat) (A A' : SAdversary) : Prop :=
  ∀ h h', ReachedSF img os hw A h → ReachedSF img os hw A' h' →
    (h.map fun ch => viewS img ℓ ch.1) = (h'.map fun ch => viewS img ℓ ch.1) →
    enabledSeenS img os hw h = enabledSeenS img os hw h' →
    observe img hw ℓ (traceOf os h) = observe img hw ℓ (traceOf os h') → viewS img ℓ (A h).1 = viewS img ℓ (A' h').1
/-- The answer to a private question the step gives, which the adversary chooses. -/
def privAnswerS (ch : SChoice) : Option (Nat × List (List Nat)) :=
  match ch.1 with
  | some (.call _ n args r ps) => match img.io.input n args with
    | some q => if img.decl.random q = [] ∧ (img.decl.privacy q).isSome then some (r, ps.map (·.bytes)) else none
    | none => none
  | _ => none
/-- The outputs of a history with the bytes the host reads for each. -/
def outsS (h : List SChoice) : List ((Nat × Nat × Nat) × List Nat) :=
  (traceOf os h).filterMap fun p => match p.2 with
    | .call k n args _ _ => (img.io.output n args).map fun o => (o, sentBytes img p.1 k n args)
    | _ => none
/-- The answers to input questions other than `q` in a history, with their thread and question, in order. -/
def answersButS (q : Nat) (h : List SChoice) : List (Nat × Nat × Nat) :=
  (traceOf os h).filterMap fun p => match p.2 with
    | .call k n args r _ => match img.io.input n args with
      | some q' => if q' = q then none else some (k, q', r)
      | none => none
    | _ => none
/-- The adversary chooses the answer to a private question from what it sees only: what the observer at `ℓ`
    sees, and every output; it never sees a random draw nor the program's data (the named assumption of the
    random source and of the host), as over A. -/
def PayloadBlindSF (ℓ : Nat) (A : SAdversary) : Prop :=
  ∀ h h', ReachedSF img os hw A h → ReachedSF img os hw A h' →
    (h.map fun ch => viewS img ℓ ch.1) = (h'.map fun ch => viewS img ℓ ch.1) →
    observe img hw ℓ (traceOf os h) = observe img hw ℓ (traceOf os h') → outsS img os h = outsS img os h' →
    enabledSeenS img os hw h = enabledSeenS img os hw h' → privAnswerS img (A h) = privAnswerS img (A h')
/-- Noninterference in probability on S at `ℓ`: any two valid adversaries that pick alike where the observer
    sees alike give every set of observations, with which threads can step after each step (as the observer
    of A and B sees it), the same probability after every number of steps. The probabilities are those of
    the field-dependent draw (`probSF`, `os.freshRandom`): a random answer's payload is drawn afresh only
    under row 17, and is the host's answer without it, as in `ProbGuaranteesS`. -/
def ProbSecure (ℓ : Nat) : Prop :=
  (∀ q ws, img.decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧
  ∀ A A', ValidSF img os hw A → ValidSF img os hw A' → OnceS img os hw A → OnceS img os hw A' →
    BlindSF img os hw ℓ A A →
    BlindSF img os hw ℓ A' A' → BlindSF img os hw ℓ A A' →
    ∀ k (T : List SObs × List (Nat → Prop) → Prop),
      probSF img os hw A (fun h => T (observe img hw ℓ (traceOf os h), enabledSeenS img os hw h)) k =
        probSF img os hw A' (fun h => T (observe img hw ℓ (traceOf os h), enabledSeenS img os hw h)) k
/-- The steps the threads of context `c` take in a history. -/
def stepsOfS (c : Nat) (h : List SChoice) : Nat :=
  ((List.range h.length).filter fun j => match (h[j]?).bind (fun ch => ch.1.bind SEv.thread) with
    | some k => ((lastS os (h.take j)).threads k).bind (fun t => img.decl.ctxOf t.entry) == some c
    | none => false).length
/-- Some thread of context `c` has not exited after the history. -/
def RunningS (c : Nat) (h : List SChoice) : Prop :=
  ∃ k t, (lastS os h).threads k = some t ∧ t.done = false ∧ img.decl.ctxOf t.entry = some c
/-- A thread of context `c` was forced out in the history while it ran: another thread stopped it, or a trap
    (of any thread) ended every thread. -/
def StoppedS (c : Nat) (h : List SChoice) : Prop :=
  ∃ j t, (lastS os h).threads j = some t ∧ img.decl.ctxOf t.entry = some c ∧ ∃ i ch, h[i]? = some ch ∧
    ((∃ k, ch.1 = some (.stopNow j k)) ∨ ∃ k, ch.1 = some (.trap k)) ∧
    ∃ u, (lastS os (h.take i)).threads j = some u ∧ u.done = false
/-- Context `c` has taken `n` steps and not ended by itself, as A's `StepsWithoutEnd`: a context forced out
    counts as one that did not end in time (forcing it out never meets a bound it declares). -/
def WithoutEndS (c n : Nat) (h : List SChoice) : Prop :=
  (n ≤ stepsOfS img os c h ∨ StoppedS img os c h) ∧ (RunningS img os c h ∨ StoppedS img os c h)
/-- The answers to question `q` in a history. -/
def answersOfS (q : Nat) (h : List SChoice) : Nat :=
  (h.filter fun ch => match ch.1 with
    | some (.call _ n args _ _) => img.io.input n args == some q
    | _ => false).length
/-- The answers to every question in a history: what the adversary gives (as A's `answersAll`). -/
def answersAllS (h : List SChoice) : Nat :=
  (h.filter fun ch => match ch.1 with
    | some (.call _ n args _ _) => (img.io.input n args).isSome
    | _ => false).length
/-- The first answer to question `q` in a history. -/
def firstAnswerS (q : Nat) (h : List SChoice) : Option Nat :=
  h.findSome? fun ch => match ch.1 with
    | some (.call _ n args r _) => if img.io.input n args = some q then some r else none
    | _ => none
/-- The adversaries differ in at most one answer to the private question `q` (with its stores, at the same
    addresses). -/
def NeighbourSF (q : Nat) (A A' : SAdversary) : Prop :=
  ∃ j, ∀ h, ReachedSF img os hw A' h → A' h = A h ∨
    (answersOfS img q h = j ∧ ∃ k n args r r' ps ps', (A h).1 = some (.call k n args r ps) ∧
      img.io.input n args = some q ∧ (A' h).1 = some (.call k n args r' ps') ∧
      ps'.map (fun p => p.addr) = ps.map (fun p => p.addr))
/-- The probabilistic guarantees on S, unconditionally: the declared random weights are positive, and
    for every valid adversary, up to the first crash or
    fault of memory (the payload of a random answer is drawn afresh at the declared weights only under
    row 17, `os.freshRandom`; without the field it is the host's answer, replaying ones included, as
    over A and B, and a text that declares random weights or a guessing bound must select the row for
    the goal to promise the bounds, `Goal.GabbroGoal`): every declared bound on ending holds,
    every context declared to end ends almost surely, every declared bound on the expected steps holds, every
    private question is differentially private with its factor in everything an observer at every level sees
    (outputs, the timing a co-resident party measures, transient observations) and in every output with the
    bytes the host reads for it (a released payload too, as over A), and no adversary that sees its
    view, every output, everything the lowest observer sees and which threads can step guesses a random answer
    better than declared. -/
def ProbGuaranteesS : Prop :=
  (∀ q ws, img.decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧ ∀ A, ValidSF img os hw A → OnceS img os hw A →
    (∀ c n p r, (c, n, p, r) ∈ img.decl.ends → ∀ m,
      probSF img os hw A (fun h => WithoutEndS img os c n (beforeHwS h)) m ≤ 1 - (p : ℚ) / r) ∧
    (∀ c, img.decl.terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ m,
      probSF img os hw A (fun h => WithoutEndS img os c n (beforeHwS h)) m ≤ ε) ∧
    (∀ c b, img.decl.expected c = some b → ∀ m, expSF img os hw A (fun h => (stepsOfS img os c (beforeHwS h) : ℚ))
      m ≤ b)
      ∧
    (∀ q p r A' ℓ, img.decl.privacy q = some (p, r) → ValidSF img os hw A' → OnceS img os hw A' →
      NeighbourSF img os hw q A A' →
      BlindSF img os hw ℓ A A → BlindSF img os hw ℓ A' A' → PayloadBlindSF img os hw ℓ A →
        PayloadBlindSF img os hw ℓ A' →
      ∀ m (T : List SObs × List (Nat → Prop) × List ((Nat × Nat × Nat) × List Nat) → Prop),
        probSF img os hw A (fun h => T (observe img hw ℓ (traceOf os (beforeHwS h)), enabledSeenS img os hw (beforeHwS
          h),
          outsS img os (beforeHwS h))) m ≤
          (p : ℚ) / r * probSF img os hw A' (fun h => T (observe img hw ℓ (traceOf os (beforeHwS h)),
            enabledSeenS img os hw (beforeHwS h), outsS img os (beforeHwS h))) m) ∧
    (∀ q p r b, img.decl.guess q = some (p, r, b) → img.decl.random q ≠ [] → BlindSF img os hw 0 A A →
      PayloadBlindSF img os hw 0 A →
      ∀ (G : List (Option SEv) → List ((Nat × Nat × Nat) × List Nat) → List SObs → List (Nat → Prop) → Nat) m,
        probSF img os hw A (fun h => answersAllS img (beforeHwS h) ≤ b ∧
          firstAnswerS img q (beforeHwS h) = some (G ((beforeHwS h).map fun ch => viewS img 0 ch.1)
            ((traceOf os (beforeHwS h)).filterMap fun p => match p.2 with
              | .call k n args _ _ => (img.io.output n args).map fun o => (o, sentBytes img p.1 k n args)
              | _ => none)
            (observe img hw 0 (traceOf os (beforeHwS h))) (enabledSeenS img os hw (beforeHwS h)))) m ≤ (p : ℚ) / r)
end
end Gabbro.Core.S
