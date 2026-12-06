module

public import Core.Trusted.Code
public import Core.Trusted.DeclText
public import Core.Trusted.Reading
public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Ideal
public import Core.Trusted.Runs.Fair
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Runs.Prob
public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Runs.Compose
public import Core.Trusted.Runs.Shared
public import Core.Trusted.Runs.Forms
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Properties2
public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Platform.S.Rules
public import Core.Trusted.Runs.OnS

/-
  The goal over the trusted base. The model is the language: the code each program text elaborates to and
  the checker, both computable functions of the text (the guard refuses a goal theorem over a model that is
  not computed). The declarations, starting domains, releases and selected rows of the catalogue are read
  from the program text by the trusted base (`DeclText`), and every accepted program declares only in the
  listed forms. The text also fixes what the outside cannot choose: the label of every answer, the durable region
  (a crash ends every cell and handle in A, B and S; the durable cell created again keeps its contents) and the
  domain changes the program may make (a switch clears every register). The language runs on both base machines itself: machine A executes the code operationally,
  machine B executes the same code as a set of event graphs, without A. Every leg is stated twice, once
  over A and once over B, so that an error in either machine shows against the other. The goal says, for every accepted
  program and every hardware choice the selected rows of the one catalogue (`catalogue`) admit: every run of A
  satisfies every guarantee of A and releases only where it declares; every run of A, read event by event,
  is an execution in B; every execution in B satisfies every guarantee of B, the declared memory limits,
  the labels of stored data, the declared clauses, the clearance of outside parties, the confinement of
  shares, the hold limits, the declared releases and typed memory; at every observer level, the runs of A and the
  executions of B are noninterferent: what the outside parties up to that level see, and when they see it
  (every domain delays every other unless time-partitioned), and what co-resident software probes of the
  timing cells it shares, could have happened with every secret input zero, and over A and over B every
  set of such observations is as likely whatever the secrets, under every scheduler and outside that decide
  from what the observer sees; the program refines its ideal run, in which every private stretch of a
  context runs as one indivisible unit, over A and over B (`IdealB`); on every infinite run of A on which hardware
  and host are fair, every started context of the program that has not ended advances again (a synchronising
  step, or waiting for the outside), unless the hardware or the host crashes the machine; every execution of B in which a
  context has acted and not ended extends without a crash to one in which it acts again; a program whose
  atomics are sequentially consistent and that reads no clock behaves in B as in A when the outside writes no
  memory (sequential consistency); a program that reads no clock behaves the same on every hardware choice
  of the same confinement, hash and kinds of faults (only durations differ), in A and in B (in B unless only the
  new choice is multi-copy atomic, which every run of A is anyway); and a program that declares itself deterministic
  takes the same course for the same answers, in A and in B (so the checker refuses the declaration where
  the course depends on the schedule or on the value a clock shows); and under every adversary, with the
  answers to declared random questions drawn by their declared weights, every declared bound on ending, on
  almost-sure ending and on the expected number of steps holds, and every declared private source is
  differentially private with its declared factor, over A (`Prob`) and over B (`ProbB`); and every context of a
  domain with a declared share advances within its share of rounds of a scheduler that is fair with a bound;
  and accepted programs linked by sessions they declare dually, running together, keep every session and
  never wait for each other in a cycle for ever, over A (`Compose`) and over B (`ComposeB`); every effect of
  a run comes from a site of the text that names it, over A (`Forms`) and over B (`Sites`); and a program that
  declares how many faults of the memory it masks masks them, in A and in B. The observers of noninterference are the
  outside parties and the program's domains up to the observer's level; noninterference says that whatever
  they see of a run they see of a run with every secret zero. The code each program's rules produce on
  machine S, an x86-64 subset independent of A and B, keeps every leg stated over S alone (`S.SGoal`) under
  every operating system that keeps the host contract the text selects, and runs as meant: every run on S
  exchanges with the outside, context by context and in one order, what some run of A does, and every run of
  A is done so by some run on S. The model is not degenerate (`NonVacuous`): every leg over A, over B and
  over S that a program can break, and each of the other legs, is broken by some refused program; every kind
  of step and event occurs in a run of an accepted program; and the premise bundles of the conditional legs
  hold for accepted programs. The assumptions are the selected rows of the hardware catalogue (for S also
  that every instruction takes the same time and that no transient execution leaks), the selected host
  contract of the operating system (which also carries the links between linked programs authentically),
  and the fairness of hardware and host in the progress legs; the outside is free in both machines.
-/
@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies: for every program text, the code it elaborates to, and the
    checker, both functions computed from the text. The declarations, the starting domains and the selected
    rows are not supplied by the model: the trusted base reads them from the text itself (`DeclText`). -/
structure CodeModel where
  /-- The code a program text elaborates to, before the declared devices are placed. -/
  elaborate : String → Code
  /-- The checker: it decides every program text. -/
  accepts : String → Bool
  /-- The site of the text that each code address performs, if any (`Forms`). -/
  siteOf : String → Nat → Option Nat
  /-- The program rules of the translation to machine S, over forms that are pieces of the text (`S.Rules`). -/
  srules : S.Rules String

/-- The code of program `p`: its elaboration, with the program of every device the text declares placed by
    the trusted base from the declared device base on (`LibAB.withDevices`), each run by its context. -/
def CodeModel.code (M : CodeModel) (p : String) : Code :=
  Gabbro.Core.LibAB.withDevices (M.elaborate p) (deviceBaseOfText p) (devicesOfText p)

/-- The declarations of program `p`, read from its text. -/
def CodeModel.decl (_ : CodeModel) (p : String) : Decl := Decl.ofText p

/-- The domain every context of program `p` starts in, read from its text. -/
def CodeModel.initDom (_ : CodeModel) (p : String) : Ctx → Domain := domainsOfText p

/-- The rows of the catalogue program `p` selects, read from its text. -/
def CodeModel.rowsOf (_ : CodeModel) (p : String) : List Nat := rowsOfText p

/-- The selected rows of the one catalogue hold of the hardware choice `h`. -/
def CodeModel.rowsHold (M : CodeModel) (p : String) (h : Hw) : Prop :=
  ∀ i ∈ M.rowsOf p, (catalogue i).holds h

/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : String) (h : Hw) : CSys → Option CEv → CSys → Prop :=
  CStep (M.code p) (M.decl p) h

/-- The reference state program `p` starts in: its starting domains and the durable region its text declares. -/
def CodeModel.start (M : CodeModel) (p : String) : State := State.empty (M.initDom p) (durableOfText p)

/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : String) : CSys := codeInit (M.code p) (M.initDom p) (durableOfText p)

/-- The executions of B of program `p` under hardware choice `h`: with the durable region its text declares, and
    every answer with the label its text declares for the question (the outside chooses the payload, as in
    A's `OutsideStep`). -/
def CodeModel.execsB (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ExecutionOf (M.code p) h (M.decl p).outside (M.initDom p) x ∧ x.durRegion = durableOfText p ∧
    ∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid

/-- The runs of A of program `p` under hardware choice `h`, each read event by event as an execution. -/
def CodeModel.execsA (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
    x = Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
      (durableOfText p)

/-- The set of executions `E` of program `p` is noninterferent at observer level `ℓ` under the declared
    outside parties, clearances, releases and domain levels and the confinement of the hardware choice `h`. -/
def CodeModel.Secure (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (E : Execution → Prop) : Prop :=
  NoninterferentAt E (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level
    h.isolated h.outsideTouches h.wall ℓ

/-- The run of A of program `p` along the trace `tr`, read event by event as an execution. -/
def CodeModel.readOf (M : CodeModel) (p : String) (tr : List (Option CEv × CSys)) : Execution :=
  Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p)
    (durableOfText p)

/-- Noninterference over machine A at observer level `ℓ`: every run of A is matched by a run of A whose
    secrets at `ℓ` are zero, with the same timed inputs at `ℓ` and the same changes of the outside to the timing
    cells it shares, that the observer cannot tell apart: the same timed observations, and the same states
    of the shared timing cells as a co-resident party probes them. -/
def CodeModel.SecureA (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) : Prop :=
  ∀ tr, Trace (M.step p h) (M.init p) tr → ∃ tr', Trace (M.step p h) (M.init p) tr' ∧
    (M.readOf p tr').SecretsZero (M.decl p).outside ℓ ∧
    (M.readOf p tr').lowInputs (M.decl p).outside h.isolated ℓ = (M.readOf p tr).lowInputs (M.decl p).outside h.isolated ℓ ∧
    noiseOf tr' = noiseOf tr ∧
    (M.readOf p tr').lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ =
      (M.readOf p tr).lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ ∧
    sharedSeen h tr' = sharedSeen h tr

/-- What the observer at level `ℓ` sees of a run of A of program `p`: its timed observations and the states
    of the shared timing cells as co-resident software probes them. -/
noncomputable def CodeModel.lowObs (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) :=
  ((M.readOf p tr).lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
      (M.decl p).level h.isolated ℓ, sharedSeen h tr)

/-- What the observer at level `ℓ` sees of a chain of executions of B of program `p`: the timed observations
    of the execution it has reached. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) :=
  (lastExec (M.initDom p) hs).lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated ℓ

/-- The guarantees of the run of A of program `p` that takes the events `es`: every guarantee of A, its
    explicit forms of the guarantees B states separately, and every release is declared, the messages sent on
    every channel follow its declared protocol and reach, and a crash ends the memory of its start. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    RunGuaranteesExtra (M.start p) (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside (M.start p) (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) (M.start p) (emitted CEv.emit es)

/-- The guarantees of the execution `x` in B of program `p`: every guarantee of B, the declared memory
    limits, the labels of stored data, the declared clauses, the clearance of outside parties, the
    confinement of shares, the hold limits, the declared releases, typed memory, the declared protocols of
    channels and reach, every question asked and every context spawned once per start, one rank per lock,
    erasures ordered with every access to their cell, and a crash ends the memory of its start. -/
def CodeModel.BGuarantees (M : CodeModel) (p : String) (x : Execution) : Prop :=
  Consistent x (M.decl p).constDuration (M.decl p).budget (M.decl p).recover ∧ MemoryWithin x (M.decl p).memLimit ∧
    StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x (M.decl p).outside (M.decl p).clearance ∧
    SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit ∧ x.ReleasesDeclared (M.decl p).release ∧ Typed x ∧
    x.ProtocolsKept (M.decl p).protocol ∧ x.ReachKept (M.decl p).reach (M.decl p).outside ∧ AskOnce x ∧ SpawnOnce x ∧
    LockRanked x ∧ ErasesOrdered x ∧ CrashScoped x (M.decl p).outside (durableOfText p) ∧
    x.SwitchesDeclared (M.decl p).switches

/-- The declarations of program `p` in machine S's terms, as the trusted base reads them from its text: by
    context, with each start address named by the rules; the recovery invariant reads durable memory in
    words of eight bytes. -/
def CodeModel.sdeclOf (M : CodeModel) (p : String) : S.SDecl :=
  let d := Decl.ofText p
  { ctxOf := M.srules.entryCtx p, outside := d.outside, domain0 := domainsOfText p, level := d.level,
    clearance := d.clearance, memLimit := d.memLimit, budget := d.budget, share := d.share,
    holdLimit := d.holdLimit, reach := d.reach, release := d.release, protocol := d.protocol,
    session := d.session, ctDuration := d.constDuration, recover := fun b => d.recover (fun l => S.read64 b (8 * l)),
    deterministic := d.deterministic, faults := d.faults, random := d.random, ends := d.ends,
    terminates := d.terminates, expected := d.expected, privacy := d.privacy, guess := d.guess,
    sites := (sitesOf p).length, qlabel := labelOfText p, durable := durableOfText p, switches := d.switches }

/-- The host contract program `p` selects; a program that names no contract of the catalogue is refused
    (`GabbroGoal`), so the default never applies to an accepted program. -/
def CodeModel.scontract (_ : CodeModel) (p : String) : S.OsContract :=
  (S.osCatalogue (osOfText p)).getD S.genericContract

/-- The image of program `p` on machine S: the code its rules produce, with its declarations and the
    classification of system calls of its host contract. -/
def CodeModel.simage (M : CodeModel) (p : String) : S.SImage := M.srules.image p (M.sdeclOf p) (M.scontract p).io

/-- A hardware of S that the selected rows of program `p` admit: it crashes, faults in memory or faults in the
    processor only where a hardware choice the rows admit does. -/
def CodeModel.hwOkS (M : CodeModel) (p : String) (hw : S.SHw) : Prop :=
  ∃ h, M.rowsHold p h ∧ (hw.crashes = true → h.crashes = true) ∧ (hw.faults = true → h.faults = true) ∧
    (hw.cpuFaults = true → h.cpuFaults = true)

/-- Program `p` runs on S as it is meant to: every run of its code on S, under an operating system that keeps
    its host contract and on hardware its rows admit, exchanges with the outside, in one order and context by
    context, what some run of A of the program does, and each context of the program realises the same
    operations of the language, in order (so the marks of the code are the operations of the program, none left out and none
    made up); every run of A whose outside answers only questions asked is done so by a run on S under such
    an operating system, on every hardware of S with the same kinds of crash and fault; and when the code of A
    has only sequentially consistent atomics, no run on S executes a plain store marked atomic. -/
def CodeModel.SRealises (M : CodeModel) (p : String) : Prop :=
  (∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw → S.SRun (M.simage p) os hw S.SState.start tr s →
    S.FreshMaps (M.simage p).io (M.simage p).decl.durable tr →
    ∃ h es u, M.rowsHold p h ∧ ReachesBy (M.step p h) (M.init p) es u ∧
      S.exchangesAll (M.simage p) tr = aExchangesAll (emitted CEv.emit es) ∧
      ∀ c, (M.decl p).outside c = false → sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧
  (∀ h es u, M.rowsHold p h → ReachesBy (M.step p h) (M.init p) es u → AnswersAsked (emitted CEv.emit es) →
    ∀ hw : S.SHw, hw.crashes = h.crashes → hw.faults = h.faults → hw.cpuFaults = h.cpuFaults →
    ∃ os tr s, S.OsOk (M.scontract p) os ∧ S.SRun (M.simage p) os hw S.SState.start tr s ∧
      S.FreshMaps (M.simage p).io (M.simage p).decl.durable tr ∧
      S.exchangesAll (M.simage p) tr = aExchangesAll (emitted CEv.emit es) ∧
      ∀ c, (M.decl p).outside c = false → sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧
  (Code.ScOnly (M.code p) → ∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw →
    S.SRun (M.simage p) os hw S.SState.start tr s → ∀ (i : Nat) (st : S.SState) k rip o r,
      tr[i]? = some (st, S.SEv.exec k rip) →
      (M.simage p).code rip = some (.store o r) → (M.simage p).ann rip ≠ some .atomic)

/-- The legs of A for program `p` along the events `es`, one by one. -/
def CodeModel.AList (M : CodeModel) (p : String) (es : List (Option CEv)) : List Prop :=
  let i := M.start p
  let r := emitted CEv.emit es
  let d := M.decl p
  [MemorySafe i r, ToctouFree i r, LeakFree i r, Gabbro.Core.Ref.NoDownFlow i r, CryptoHygienic i r,
   Gabbro.Core.Ref.Erasure d.outside i r, Confinement i r, Gabbro.Core.Ref.LockDiscipline i r,
   Gabbro.Core.Ref.AskProvenance i r, Gabbro.Core.Ref.ConstTime d.constDuration i r, RightsOnlyShrink i r,
   Gabbro.Core.Ref.RaceFree i r, Gabbro.Core.Ref.BudgetsMet d.budget i r, Gabbro.Core.Ref.Required i r,
   Gabbro.Core.Ref.CrashConsistent d i r, CrashImages d i r, ClausesHold i r, BoundsMet d i r, Faithful i r,
   Gabbro.Core.Ref.OutsideCleared d i r, DisjointRun i r, LockExclusiveRun r, TypedRun i r, AskOnceRun i r,
   SpawnOnceRun i r, StoresWithinLabelRun i r, SharesConfinedRun i r, ReadsFromRealRun i r,
   ReleasesDeclared d i r, Gabbro.Core.Axiomatic.ProtocolsKept d.protocol r, Gabbro.Core.Ref.ReachKept d i r,
   Gabbro.Core.Ref.CrashScoped (durableOfText p) d.outside i r, Gabbro.Core.Ref.SwitchesDeclared d i r]

/-- The legs of A that hold on every run of A by the construction of the machine, so no program breaks them:
    constant time is the selected row `compare` (index 9), events are faithful and reads name real writes
    because the code reads what memory holds and the outside only writes (indices 18 and 27). They stay
    legs of the goal; the predicates themselves are broken by step lists in `Proofs.Ref`. -/
def aBuiltIn : List Nat := [9, 18, 27]

/-- The legs of B that hold on every execution of B by its construction (`ExecutionOf`): well-formedness,
    disjoint cells, exclusive locks and real reads-from are part of the runtime (indices 0, 3, 18, 19), and
    constant time is the selected row `compare` (index 11). -/
def bBuiltIn : List Nat := [0, 3, 11, 18, 19]

/-- The legs of B for program `p` on the execution `x`, one by one. -/
def CodeModel.BList (M : CodeModel) (p : String) (x : Execution) : List Prop :=
  let d := M.decl p
  [x.WellFormed, Spatial x, Temporal x, Gabbro.Core.Axiomatic.Disjoint x, Gabbro.Core.Axiomatic.RaceFree x,
   Gabbro.Core.Axiomatic.Current x, NoLeak x, Confined x, RightsShrink x, Gabbro.Core.Axiomatic.LockDiscipline x,
   Gabbro.Core.Axiomatic.AskProvenance x, Gabbro.Core.Axiomatic.ConstTime x d.constDuration,
   Gabbro.Core.Axiomatic.NoDownFlow x, CryptoHygiene x, Gabbro.Core.Axiomatic.Erasure x,
   Gabbro.Core.Axiomatic.BudgetsMet x d.budget, Gabbro.Core.Axiomatic.Required x,
   Gabbro.Core.Axiomatic.CrashConsistent x d.recover, LockExclusive x, ReadsFromReal x, MemoryWithin x d.memLimit,
   StoresWithinLabel x, ClausesKept x, Gabbro.Core.Axiomatic.OutsideCleared x d.outside d.clearance,
   SharesConfined x, HoldWithin x d.holdLimit, x.ReleasesDeclared d.release, Typed x, x.ProtocolsKept d.protocol,
   x.ReachKept d.reach d.outside, AskOnce x, SpawnOnce x, LockRanked x, ErasesOrdered x,
   Gabbro.Core.Axiomatic.CrashScoped x d.outside (durableOfText p), x.SwitchesDeclared d.switches]

/-- The legs of a run of an image on S, one by one. -/
def sRunList (tr : S.STrace) (img : S.SImage) : List Prop :=
  [S.MemSafe tr img, S.Disjoint tr img, S.RaceFree tr img, S.LockDiscipline tr img, S.LockExclusive tr img,
   S.Confined tr img, S.NoLeak tr img, S.Erasure tr img, S.MemoryWithin tr img, S.NoDownFlow tr img,
   S.ClausesKept tr img, S.Required tr img, S.AskProvenance tr img, S.Current tr img, S.CryptoHygiene tr img,
   S.ConstTime tr img, S.BudgetsMet tr img, S.HoldWithin tr img, S.CrashConsistent tr img,
   S.ProtocolsKept tr img, S.ReachKept tr img, S.ReleasesDeclared tr img, S.OncePerStart tr img,
   S.CtxKnown tr img, S.SwitchesDeclared tr img, S.StoresWithinLabel tr img]

/-- The legs of the code of an image on S that compare runs or follow runs without end, one by one. -/
def sImageList (img : S.SImage) (os : S.Os) (hw : S.SHw) : List Prop :=
  [∀ ℓ, S.Secure img os hw ℓ false, ∀ ℓ, S.Secure img os hw ℓ true, ∀ ℓ, S.ProbSecure img os hw ℓ,
   S.ProbGuaranteesS img os hw, S.Deterministic img os hw, S.SeqConsistent img os hw, S.Portable img os hw,
   S.Progresses img os hw, S.SharesKept img os hw, S.RefinesIdealS img os hw, S.EffectsFaithful img os hw,
   S.FaultsMasked img os hw]

/-- On the infinite run `state`, `label` of program `p`, every started context of the program that has not
    ended advances again, unless the hardware or the host crashes the machine first. -/
def CodeModel.Progresses (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) :
    Prop :=
  ∀ n c, (state n).ref.started c = true → (M.decl p).outside c = false → (state n).ref.ended c = false →
    ∃ m, n ≤ m ∧ (AdvancesAt (M.code p) state label m c ∨ label m = some (.env .crash))

/-- A reference step without its duration and without the value a clock showed: the ideal run takes the
    same steps in another order, so its timing may differ. -/
def Step.untimed : Step → Step
  | .alloc c base size label kind purpose _ layout exec => .alloc c base size label kind purpose 0 layout exec
  | .free c via _ => .free c via 0
  | .access c via ev a _ => .access c via ev a 0
  | .crypto c key nonce purpose algo _ => .crypto c key nonce purpose algo 0
  | .ctEq c a b _ => .ctEq c a b 0
  | .clockRead c _ => .clockRead c 0
  | .tick c _ => .tick c 0
  | r => r

/-- An event of a code run without durations and clock values. -/
def CEv.untimed : CEv → CEv
  | .act c r v _ _ _ => .act c (r.map Step.untimed) v 0 0 0
  | .spec c pc n _ _ => .spec c pc n 0 0
  | e => e

/-- The implementation machine of program `p` as the ideal construction reads it: a step of a program context
    is that context's step, the outside steps are the environment's, and a step is visible when another
    context or the outside can see it (`visibleTo`), so a unit is a whole private stretch of one context. -/
def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv
  step u e v := ∃ e', M.step p h u e' v ∧ e'.map CEv.untimed = e
  actor := fun _ e => match e with
    | some (.act c ..) => some c
    | _ => none
  visible e := match e with
    | some (.act _ _ v _ _ _) => v
    | some (.env _) => true
    | some (.spec ..) => false
    | some (.noise _ _) => true
    | some (.glitch ..) => true
    | none => false
  error _ := False

/-- The model is not degenerate. Accepted programs exist, their selected rows can hold, and the premise
    bundles of the conditional legs hold for accepted programs: a deterministic program on hardware without
    faults; a program that masks faults on hardware that faults; an infinite fair run of A with a context
    that has started and not ended; a program with sequentially consistent atomics and no clock with an
    execution in B in which the outside writes no memory; two different admitted hardware choices of the same
    kinds; accepted programs linked by dual sessions; a domain with a declared share. Every kind of event of S
    and every marked operation occurs in a run of an accepted program's code on S, and so does an output.
    Every single leg that a program can break is broken by some refused program: each guarantee of A
    (`AList`) and of B (`BList`) but those that hold by the construction of the machines (`aBuiltIn`,
    `bBuiltIn`), each guarantee of a run on S (`sRunList`) and of the code on S (`sImageList`);
    noninterference over A and over B; refinement of the ideal run over A and over B; progress on a fair run
    of A and in B; sequential consistency; determinism over A and over B; the probabilistic guarantees,
    shares, effects, masked faults and portability over A and B; the systems of linked programs; and running
    on S as meant. Every kind of reference step is taken in some run of an accepted program on A, and every
    kind of event occurs in some execution of an accepted program in B. -/
def CodeModel.NonVacuous (M : CodeModel) : Prop :=
  (∃ p, M.accepts p) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false) ∧
  (∃ p h k pt, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ h.faults = true) ∧
  (∃ p h state label n c, M.accepts p ∧ M.rowsHold p h ∧ IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
    FairRun (M.code p) (M.decl p) h state label ∧ (state n).ref.started c = true ∧ (M.decl p).outside c = false ∧
    (state n).ref.ended c = false) ∧
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧ M.execsB p h x ∧
    x.NoOutsideWrites (M.decl p).outside) ∧
  (∃ p h h', M.accepts p ∧ M.rowsHold p h ∧ M.rowsHold p h' ∧ h ≠ h' ∧ h.confined = h'.confined ∧ h.hash = h'.hash ∧
    h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧ h.crashes = h'.crashes ∧ Code.ClockFree (M.code p)) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), w ≠ [] ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧ DualSessions (fun k => M.decl (ps.getD k "")) ps.length w) ∧
  (∃ p h d n, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).share d = some n) ∧
  (∀ e : S.SEv, ∃ p os hw, ∃ tr : S.STrace, ∃ (s : S.SState) (i : Nat) (st : S.SState) (e' : S.SEv), M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.SRun (M.simage p) os hw S.SState.start tr s ∧ tr[i]? = some (st, e') ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ o : S.SOpV, ∃ p os hw, ∃ tr : S.STrace, ∃ s i, ∃ o' : S.SOpV, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.SRun (M.simage p) os hw S.SState.start tr s ∧ tr.op (M.simage p) i = some o' ∧ o'.ctorIdx = o.ctorIdx) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ s i k ch q v, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.SRun (M.simage p) os hw S.SState.start tr s ∧ tr.output (M.simage p) i k ch q v) ∧
  (∀ j, j < (M.AList "" []).length → j ∉ aBuiltIn → ∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ es u,
    ReachesBy (M.step p h) (M.init p) es u ∧ ¬ (M.AList p es).getD j True) ∧
  (∀ j, j < (M.BList "" (Execution.ofList [] fun _ => 0)).length → j ∉ bBuiltIn → ∃ p h, ¬ M.accepts p ∧
    M.rowsHold p h ∧ ∃ x, M.execsB p h x ∧ ¬ (M.BList p x).getD j True) ∧
  (∀ j, j < (sRunList [] (M.simage "")).length → ∃ p os hw tr s, ¬ M.accepts p ∧ M.hwOkS p hw ∧
    S.OsOk (M.scontract p) os ∧ S.SRun (M.simage p) os hw S.SState.start tr s ∧
    ¬ (sRunList tr (M.simage p)).getD j True) ∧
  (∀ j, j < (sImageList (M.simage "") ⟨fun _ _ _ _ _ => False, fun _ _ => none, fun _ => false⟩
      ⟨false, false, none, false⟩).length →
    ∃ p os hw, ¬ M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
      ¬ (sImageList (M.simage p) os hw).getD j True) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ M.SRealises p) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ ℓ, ¬ M.SecureA p h ℓ) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ ℓ, ¬ M.Secure p h ℓ (M.execsB p h)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ IdealRun.RefinesIdeal (implB (M.execsB p h) (M.decl p).outside) []) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧ FairRun (M.code p) (M.decl p) h state label ∧
    ¬ M.Progresses p state label) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ ProgressesB (M.execsB p h) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧
    ∃ x, M.execsB p h x ∧ x.NoOutsideWrites (M.decl p).outside ∧ ∀ y, M.execsA p h y → ¬ SameThreads Ev.untimed x y) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsA p h) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ ProbGuarantees (M.code p) (M.decl p) h (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) (M.initDom p)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ SharesKept (M.code p) (M.decl p) h (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ SharesKeptB (M.execsB p h) (M.decl p).outside (M.decl p).share) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
      (fun c => (devicesOfText p).any fun dv => dv.2.1 == c)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside
      (sitesOf p) (M.siteOf p) (fun c => (devicesOfText p).any fun dv => dv.2.1 == c)) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked (M.execsA p h) k pt) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked (M.execsB p h) k pt) ∧
  (∃ p h h', ¬ M.accepts p ∧ M.rowsHold p h ∧ M.rowsHold p h' ∧ h.confined = h'.confined ∧ h.hash = h'.hash ∧
    h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧ h.crashes = h'.crashes ∧ Code.ClockFree (M.code p) ∧
    ∃ x, M.execsA p h x ∧ ∀ y, M.execsA p h' y → ¬ SameThreads Ev.untimed x y) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    ¬ (SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k "")) ∧
      SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
        (fun k => M.decl (ps.getD k "")) hs ps.length w)) ∧
  (∀ p, M.accepts p → ∃ h, M.rowsHold p h) ∧
  (∀ r : Step, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s e t r', Reaches (M.step p h) (M.init p) s ∧
    M.step p h s e t ∧ r' ∈ CEv.emit e ∧ r'.ctorIdx = r.ctorIdx) ∧
  ∀ e : Ev, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ x i e', M.execsB p h x ∧ x.event i = some e' ∧
    e'.ctorIdx = e.ctorIdx

/-- The goal over the trusted base for the model `M`, under the one catalogue of rows. -/
def GabbroGoal (M : CodeModel) : Prop :=
  M.NonVacuous ∧
  (∀ p, M.accepts p → DeclsWellFormed p) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    M.AGuarantees p es) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsB p h x → M.BGuarantees p x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsA p h x → M.execsB p h x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ ℓ, M.SecureA p h ℓ ∧ M.Secure p h ℓ (M.execsB p h) ∧
    ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ) ∧
    ProbNoninterferentB (M.execsB p h) (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → IdealRun.RefinesIdeal (impl M p h) (M.init p) ∧
    IdealRun.RefinesIdeal (implB (M.execsB p h) (M.decl p).outside) []) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Progresses p state label) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ProgressesB (M.execsB p h) (M.decl p).outside) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → Code.ScOnly (M.code p) → Code.ClockFree (M.code p) →
    ∀ x, M.execsB p h x → (x.NoOutsideWrites (M.decl p).outside ∨ h.mca = true) →
      ∃ y, M.execsA p h y ∧ SameThreads Ev.untimed x y) ∧
  (∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' → h.confined = h'.confined → h.hash = h'.hash →
    h.faults = h'.faults → h.cpuFaults = h'.cpuFaults → h.crashes = h'.crashes → Code.ClockFree (M.code p) →
    (∀ x, M.execsA p h x → ∃ y, M.execsA p h' y ∧ SameThreads Ev.untimed x y) ∧
    ((h'.mca = true → h.mca = true) → ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → (M.decl p).deterministic = true → h.cpuFaults = false →
    DeterministicRuns (M.execsA p h) (M.decl p).outside ∧ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∀ p h, M.accepts p → M.rowsHold p h →
    ProbGuarantees (M.code p) (M.decl p) h (M.init p) ∧ ProbGuaranteesB (M.execsB p h) (M.decl p) (M.initDom p)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h →
    SharesKept (M.code p) (M.decl p) h (M.init p) ∧
      SharesKeptB (M.execsB p h) (M.decl p).outside (M.decl p).share) ∧
  (∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w →
    SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k "")) ∧
    SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
      (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∀ p h, M.accepts p → M.rowsHold p h →
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
      (fun c => (devicesOfText p).any fun dv => dv.2.1 == c) ∧
    EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p)
      (M.siteOf p) (fun c => (devicesOfText p).any fun dv => dv.2.1 == c)) ∧
  (∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    FaultsMasked (M.execsA p h) k pt ∧ FaultsMasked (M.execsB p h) k pt) ∧
  S.SGoal M.srules M.sdeclOf M.scontract (fun p => M.accepts p = true) M.hwOkS ∧
  ∀ p, M.accepts p → (S.osCatalogue (osOfText p)).isSome ∧ M.SRealises p

end Gabbro.Core.Goal
