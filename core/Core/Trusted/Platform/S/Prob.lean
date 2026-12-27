module
public import Core.Trusted.Platform.S.IdealS
public import Core.Trusted.Runs.Draws
/-
  Probabilities on S. A run is driven by an adversary, a function of the history so far that picks the next
  step of S (a thread's instruction, a drain, a system call with the operating system's answer, a write-back,
  a crash or fault when the hardware has them) or waits; only under row 17 (`os.freshRandom`) are the
  answers to the questions declared random drawn afresh, with their declared weights; without it the
  payload is the host's answer. Probabilities and expectations are taken over these draws for the first `n` steps; only
  the bounds on ending and expected steps stop at the first crash or fault of memory. The statements: noninterference
  in probability for adversaries that see only which thread acts, the steps of the hardware, the observations at `ℓ`
  and which threads can step after each step (`enabledSeenS`);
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
    the hardware (a completed write-back with its address, like an eviction); and of a transient run its whole
    script (where it goes, how far, which source each sampled word comes from) and the source of every sample of a party
    sharing the core, never the values they show; the writes of the
    parties outside the program, with the value only where the party's label is within `ℓ`. Never an address
    of code, the arguments of a call, any other answer, or the bytes of a store or of the memory (an input's host
    stores show with its answer, where its label is within `ℓ`, else only where they go: the host's time follows the
    addresses it stores to, and the whole range it fills is touched whatever it stores). A trap
    shows as a step of its thread: the scheduler picks the thread, the hardware decides whether it traps. The bits an
    instruction leaves undefined, in a script too, are no part of it (`SameUndef` compares them in a text without a
    secret, `AllPublicS`). -/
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
  | some (.spec k sc _) => some (.spec k (sc.map fun
      | .exec _ => .exec | .locked _ => .locked | .sample s _ => .sample s | e => e) [])
  | some (.sampled src _) => some (.sampled src 0)
  | some (.outside party a v) =>
    if img.decl.partyLabel party &&& ℓ = img.decl.partyLabel party then some (.outside party a v)
    else some (.outside party a 0)
  | e => e

/-- What an executed instruction leaves undefined, as the hardware chose it (`SInstr.undef`): the event shows none of
    it. -/
def undefS (img : SImage) (ch : SChoice) : List (Option Nat) :=
  match ch.1 with
  | some (.exec k rip) => ((img.code rip).bind fun i => (ch.2.threads k).map fun t => i.undef t.free).getD []
  | _ => []
/-- Two picks make the same choice of a bit both leave undefined, at the instruction and in the script of a transient
    run. -/
def SameUndef (img : SImage) (a b : SChoice) : Prop :=
  (∀ (i p q : Nat), (undefS img a)[i]? = some (some p) → (undefS img b)[i]? = some (some q) → p = q) ∧
  ∀ k k' sc sc' o o', a.1 = some (.spec k sc o) → b.1 = some (.spec k' sc' o') → sc = sc'
/-- The image computes with a key: the key store of the hardware then holds a secret of the program. -/
def SImage.keyed (img : SImage) : Prop := ∃ rip d k a, img.code rip = some (.mac d k a)
/-- The text has no secret above `ℓ`: every answer, every write of an outside party, every domain, whose clock reads
    have its level, and every region it creates, the durable one with what a start finds there included, is within `ℓ`,
    and the image has no key, which is a secret of the hardware no observer may see. No vendor says what a bit an
    instruction leaves undefined is made of: it may carry what the machine holds, a leftover in the registers and the
    flags included. So such a bit is a public choice of the hardware only in such a text, and a secret payload, from the
    first step on, in every other. -/
structure AllPublicS (img : SImage) (ℓ : Nat) : Prop where
  question : ∀ q, img.decl.qlabel q &&& ℓ = img.decl.qlabel q
  party : ∀ p, img.decl.partyLabel p &&& ℓ = img.decl.partyLabel p
  domain : ∀ d, img.decl.level d &&& ℓ = img.decl.level d
  region : ∀ rip b s l k p, img.ann rip = some (.alloc b s l k p) → l &&& ℓ = l
  keyless : ¬ img.keyed

section
variable (img : SImage) (os : Os) (hw : SHw)
/-- The threads that can step after each prefix of the history: what every scheduler sees. -/
def enabledSeenS (h : List SChoice) : List (Nat → Prop) :=
  (List.range (h.length + 1)).map fun j k => Enabled img os hw (lastS os (h.take j)) k
/-- The adversaries pick alike where the observer at `ℓ` sees alike, and which threads can step after each
    step (as over A and B), the bits an instruction leaves undefined included where the text has no secret above `ℓ`
    (`AllPublicS`). -/
def BlindSF (ℓ : Nat) (A A' : SAdversary) : Prop :=
  ∀ h h', ReachedSF img os hw A h → ReachedSF img os hw A' h' →
    (h.map fun ch => viewS img ℓ ch.1) = (h'.map fun ch => viewS img ℓ ch.1) →
    enabledSeenS img os hw h = enabledSeenS img os hw h' →
    observe img hw ℓ (traceOf os h) = observe img hw ℓ (traceOf os h') →
    viewS img ℓ (A h).1 = viewS img ℓ (A' h').1 ∧
      (AllPublicS img ℓ → SameUndef img (A h) (A' h'))
/-- The answer to a question that is not random the step gives, which the adversary chooses. -/
def privAnswerS (ch : SChoice) : Option (Nat × List (List Nat)) :=
  match ch.1 with
  | some (.call _ n args r ps) => match img.io.input n args with
    | some q => if img.decl.random q = [] then some (r, ps.map (·.bytes)) else none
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
/-- The revealed comparison a pick after `h` makes, with its thread and result. -/
noncomputable def toldS (h : List SChoice) (ch : SChoice) : List (Nat × Option Nat) :=
  tolds img ((ch.1.toList.map fun e => (lastS os h, e)) ++ [(ch.2, SEv.crash)])
/-- Two adversaries pick the same result of a revealed comparison where the observer sees alike and both make one, as
    `SameLowF` over A and B asks: the leg speaks of the runs in which the result is free (`freeTold`), as `Secure`. -/
def ToldAlikeS (ℓ : Nat) (A A' : SAdversary) : Prop :=
  ∀ h h', ReachedSF img os hw A h → ReachedSF img os hw A' h' →
    (h.map fun ch => viewS img ℓ ch.1) = (h'.map fun ch => viewS img ℓ ch.1) →
    enabledSeenS img os hw h = enabledSeenS img os hw h' →
    observe img hw ℓ (traceOf os h) = observe img hw ℓ (traceOf os h') →
    ∀ x ∈ toldS img os h (A h), ∀ y ∈ toldS img os h' (A' h'), x = y
/-- Noninterference in probability on S at `ℓ`: any two valid adversaries that pick alike where the observer
    sees alike give every set of observations, with which threads can step after each step (as the observer
    of A and B sees it), the same probability after every number of steps. The probabilities are those of
    the field-dependent draw (`probSF`, `os.freshRandom`): a random answer's payload is drawn afresh only
    under row 17, and is the host's answer without it, as in `ProbGuaranteesS`. -/
def ProbSecure (ℓ : Nat) : Prop :=
  (∀ q ws, img.decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧
  ∀ A A', ValidSF img os hw A → ValidSF img os hw A' → OnceS img os hw A → OnceS img os hw A' →
    BlindSF img os hw ℓ A A →
    BlindSF img os hw ℓ A' A' → BlindSF img os hw ℓ A A' → ToldAlikeS img os hw ℓ A A' →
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
/-- Some run on from the history, without a crash or a fault, reaches a step at which context `c` advances. -/
def CanGoOnS (c : Nat) (h : List SChoice) : Prop :=
  ∃ tr' s' k m, SRun img os hw (lastS os h) tr' s' ∧
    (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
      ∀ k' r v, e.2 ≠ .glitch k' r v ∧ ∀ k' r v npc fl, e.2 ≠ .glitchPc k' r v npc fl) ∧
    (traceOf os h).length ≤ m ∧ m < (traceOf os h).length + tr'.length ∧
    STrace.ctx (traceOf os h ++ tr') img m k = some c ∧
    Advances img os hw (fun i => ((traceOf os h ++ tr')[i]?).elim s' Prod.fst)
      (fun i => ((traceOf os h ++ tr')[i]?).elim .crash Prod.snd) m k
/-- Context `c` has not ended by itself and has taken `n` steps or can never advance again, as A's
    `StepsWithoutEnd`: a context forced out counts as one that did not end in time (forcing it out never meets a bound
    it declares), and so does one never started, unless the host refused a start. -/
def WithoutEndS (c n : Nat) (h : List SChoice) : Prop :=
  (n ≤ stepsOfS img os c h ∨ StoppedS img os c h ∨ ¬ CanGoOnS img os hw c h) ∧
    (RunningS img os c h ∨ StoppedS img os c h ∨
      (∀ k t, (lastS os h).threads k = some t → img.decl.ctxOf t.entry ≠ some c) ∧
        ∀ i ch k n args r ps, h[i]? = some ch → ch.1 = some (.call k n args r ps) → img.io.spawns n = true →
          (os.spawn (lastS os (h.take i)).hist n args).isSome)
/-- The answers to question `q` in a history. -/
def answersOfS (q : Nat) (h : List SChoice) : Nat :=
  (h.filter fun ch => match ch.1 with
    | some (.call _ n args _ _) => img.io.input n args == some q
    | _ => false).length
/-- The answers in a history, each with its question (as A's `answered`). -/
def answeredS (h : List SChoice) : List (Nat × Nat) :=
  h.filterMap fun ch => match ch.1 with
    | some (.call _ n args r _) => (img.io.input n args).map fun q => (q, r)
    | _ => none
/-- `A` and `A'` decide alike from what they see only: what the observer at `ℓ` sees, every output and which
    threads can step; they give the same answers to questions that are not random and never see a random draw
    nor the program's data, as over A and B; `free = some (q, j)` excepts the answer to `q` that comes after `j`
    earlier ones (with the bytes of its stores, not where they go). -/
def AlikeSF (ℓ : Nat) (free : Option (Nat × Nat)) (A A' : SAdversary) : Prop :=
  ∀ h h', ReachedSF img os hw A h → ReachedSF img os hw A' h' →
    (h.map fun ch => viewS img ℓ ch.1) = (h'.map fun ch => viewS img ℓ ch.1) →
    observe img hw ℓ (traceOf os h) = observe img hw ℓ (traceOf os h') → outsS img os h = outsS img os h' →
    enabledSeenS img os hw h = enabledSeenS img os hw h' → viewS img ℓ (A h).1 = viewS img ℓ (A' h').1 ∧
    (AllPublicS img ℓ → SameUndef img (A h) (A' h')) ∧
    (privAnswerS img (A h) = privAnswerS img (A' h') ∨ ∃ q j k n args r ps, free = some (q, j) ∧
      answersOfS img q h = j ∧ (A h).1 = some (.call k n args r ps) ∧ img.io.input n args = some q)
/-- The probabilistic guarantees on S, unconditionally: the declared random weights are positive, and
    for every valid adversary that stays within the declared fault envelope (the
    payload of a random answer is drawn afresh at the declared weights only under
    row 17, `os.freshRandom`; without the field it is the host's answer, replaying ones included, as
    over A and B, and a text that declares random weights or a guessing bound must select the row for
    the goal to promise the bounds, `Goal.GabbroGoal`): up to the first crash or fault of memory every declared
    bound on ending holds, every context declared to end ends almost surely and every declared bound on the
    expected steps holds; over the whole run every private question is differentially private with its factor in
    everything an observer at every level sees (outputs, the timing a co-resident party measures, transient
    observations) and in every output with the bytes the host reads for it (a released payload too, as over A),
    and no adversary that sees its view, every output, everything the lowest observer sees and which threads can
    step guesses a random answer better than declared. -/
def ProbGuaranteesS : Prop :=
  (∀ q ws, img.decl.random q = ws → ws ≠ [] → 0 < ws.sum) ∧ ∀ A, ValidSF img os hw A → OnceS img os hw A →
    (∀ h, ReachedSF img os hw A h → InEnvelope img (traceOf os h)) →
    (∀ c n p r, (c, n, p, r) ∈ img.decl.ends → ∀ m,
      probSF img os hw A (fun h => WithoutEndS img os hw c n (beforeHwS h)) m ≤ 1 - (p : ℚ) / r) ∧
    (∀ c, img.decl.terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ m,
      probSF img os hw A (fun h => WithoutEndS img os hw c n (beforeHwS h)) m ≤ ε) ∧
    (∀ c b, img.decl.expected c = some b → ∀ m, expSF img os hw A (fun h => (stepsOfS img os c (beforeHwS h) : ℚ))
      m ≤ b)
      ∧
    (∀ q p r A' ℓ, img.decl.privacy q = some (p, r) → ValidSF img os hw A' → OnceS img os hw A' →
      (∀ h, ReachedSF img os hw A' h → InEnvelope img (traceOf os h)) →
      (∃ j, AlikeSF img os hw ℓ (some (q, j)) A A') →
      AlikeSF img os hw ℓ none A A → AlikeSF img os hw ℓ none A' A' →
      ∀ m (T : List SObs × List (Nat → Prop) × List ((Nat × Nat × Nat) × List Nat) → Prop),
        probSF img os hw A (fun h => T (observe img hw ℓ (traceOf os h), enabledSeenS img os hw h, outsS img os h)) m ≤
          (p : ℚ) / r * probSF img os hw A' (fun h => T (observe img hw ℓ (traceOf os h), enabledSeenS img os hw h,
            outsS img os h)) m) ∧
    (∀ q p r b, img.decl.guess q = some (p, r, b) → img.decl.random q ≠ [] → AlikeSF img os hw 0 none A A →
      ∀ (G : List (Option SEv) → List ((Nat × Nat × Nat) × List Nat) → List SObs → List (Nat → Prop) → Nat) j m,
        probSF img os hw A (fun h => (Ref.answersFrom q j (answeredS img h)).length ≤ b ∧
          Ref.answerAt q j (answeredS img h) = some (G (h.map fun ch => viewS img 0 ch.1) (outsS img os h)
            (observe img hw 0 (traceOf os h)) (enabledSeenS img os hw h))) m ≤ (p : ℚ) / r)
end
end Gabbro.Core.S
