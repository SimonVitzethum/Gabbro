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
public import Core.Trusted.Axiomatic.FlowB

/-
  The goal over the trusted base. The model is the language: the code each program text elaborates to and
  the checker, both computable functions of the text (the guard refuses a goal theorem over a model that is
  not computed). The declarations, starting domains, releases and selected rows of the catalogue are read
  from the program text by the trusted base (`DeclText`), and every accepted program declares only in the
  listed forms. The text also fixes what the outside cannot choose: the label of every answer, the durable region
  (a crash ends every cell and handle in A, B and S; the durable cell created again by the same domain, of the
  same kind and with a label the old one flows into, keeps its contents), the code each context begins with
  on S (`declare entry C L`) and the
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
  that the instructions S does not observe take time independent of their data: S observes the address of
  every access and of every transient one, every jump direction, every division's operands and, unless the row
  `dataIndependent` is selected, every arithmetic operand; a device
  the text declares acts as the program of its kind in the catalogue, `Platform.Devices`, which is part of its
  row, and on S is part of the host, confined to the windows given to it where the row `confined` names it;
  on S the rows `isolated`, `partitioned` and `timingFlush` count for nothing, since S shows every
  observation live to a party sharing the core),
  the selected host contract of the operating system (which also carries the links between linked programs
  authentically, and maps memory to outside parties only outside the durable region of the program: the
  host gives a device or itself no window onto the program's persistent memory; the host sees every system
  call and keeps what the calls pass to it to itself, so it is no observer; its time and its footprint in the
  caches on a call depend only on the call's number, the ranges it reads and fills and the addresses it stores
  to, and the bytes it reads, which S shows a co-resident party; a stop call completes before it returns), that every party reaching the
  program's memory is one the text declares (an outside party or a device: the platform has no other bus
  master that reaches it), that a crash ends every window the host gave an outside party (the platform resets
  its memory protection and its devices with the program), that a fault of the processor hits data only (the
  instruction pointer, the flags and the fetched code keep their values, `Hw.cpuFaults`) and a fault of memory
  never changes the code (the platform keeps the image intact, `Hw.faults`), that a device the text declares
  reaches memory coherently with the processors (a platform without coherent DMA is no platform of these rows),
  and the fairness of hardware and host in the
  progress legs; the outside is otherwise free in all three machines. The legs
  treat the hardware's release functions as functions and nothing more: a declared release sends their value,
  and the one cryptographic assumption is that a keyed hash the hardware computes (`Hw.mac`, the same on A, B
  and S, where it is a row of the target table: the processor's key store or the host's key service) reveals nothing of its data to the outside, whose keys the hardware generates and holds in its key
  store (`Hw.keyOf`) out of reach of every program, access and system call, and each of which hashes one data
  only (`CryptoHygiene`: an operation without a nonce is the one use of its key, so no released result is
  compared against another). An unkeyed hash releases nothing (a dictionary would invert it); that no one
  finds a second word with the hash of a given one (`Hw.hash`, second-preimage resistance) is assumed as well:
  a unit that installs only what hashes to a fused digest (the microcode unit) relies on it.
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
  srules : S.Rules

/-- The code of program `p`: its elaboration, with the program of every device the text declares placed by
    the trusted base from the declared device base on (`LibAB.withDevices`), each run by its context. -/
def CodeModel.code (M : CodeModel) (p : String) : Code :=
  Gabbro.Core.LibAB.withDevices (M.elaborate p) (deviceBaseOfText p) (devicesOfText p)

/-- The declarations of program `p`, read from its text. -/
def CodeModel.decl (_ : CodeModel) (p : String) : Decl := Decl.ofText p

/-- The domain every context of program `p` starts in, read from its text. -/
def CodeModel.initDom (_ : CodeModel) (p : String) : Ctx → Domain := domainsOfText p

/-- The instruction only computes in registers: it reaches no memory and calls no host. -/
def _root_.Gabbro.Core.Ref.Instr.computesOnly : Instr → Bool
  | .const .. | .arith .. | .jump .. | .branch .. | .stop | .mark .. | .require .. | .assert .. | .clock ..
  | .hash .. | .flushTiming | .fence .. | .msgPayload .. | .msgPresent .. => true
  | _ => false

open Classical in
/-- The rows of the catalogue program `p` selects, read from its text; a program whose code computes a keyed
    hash selects data-independent timing, the speculation barrier, speculation that follows the code and immunity
    to buffer sampling too (rows 5, 10, 12 and 15), since only there the operation shows nothing of its data, no
    transient run reaches a `mac` and shows its result, an oracle under the key, and no co-resident party samples
    a key from the buffers of the core; and a program whose code reaches memory or the host selects reliable
    registers (row 7): on S a fault of a register that holds an address or a system call's argument breaks memory
    safety, and no code defends against it, since every access goes through a register. -/
noncomputable def CodeModel.rowsOf (M : CodeModel) (p : String) : List Nat :=
  rowsOfText p ++ (if ∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu) then [5, 10, 12, 15] else []) ++
    if ∃ pc i, (M.code p).instr pc = some i ∧ i.computesOnly = false then [7] else []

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
    every answer with the label its text declares for the question (the outside chooses the payload, a word, as
    in A's `OutsideStep`), and every write of an outside party a word. -/
def CodeModel.execsB (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device (M.initDom p) x ∧ x.durRegion = durableOfText p ∧
    (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64) ∧
    (∀ i h e a d, x.event i = some (.access h e a d) → (M.decl p).outside e.ctx = true → e.value < 2 ^ 64) ∧
    (∀ i l v, x.event i = some (.fault l v) → v < 2 ^ 64) ∧
    ∀ i c base size gen owner label kind purpose dur ly, x.event i = some (.alloc c base size gen owner label kind purpose dur ly) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c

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
    secrets at `ℓ` are zero, with the same timed inputs at `ℓ`, the same changes of the outside to the timing
    cells it shares, faults of registers and starts of transient runs, that the observer cannot tell apart: the same timed observations, and the same states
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
    of the execution it has reached and, as over A, the timing cells it shares. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) :=
  ((lastExec (M.initDom p) hs).lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated ℓ, (lastExec (M.initDom p) hs).sharedSeen h.outsideTouches h.wall)

/-- The contexts program `p` declares as devices: their liveness is the device's named assumption. -/
def deviceCtx (p : String) (c : Ctx) : Bool := (devicesOfText p).any fun dv => dv.2.1 == c

/-- The guarantees of the run of A of program `p` that takes the events `es`: every guarantee of A, its
    explicit forms of the guarantees B states separately, and every release is declared, the messages sent on
    every channel follow its declared protocol and reach, and a crash ends the memory of its start. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    RunGuaranteesExtra (M.start p) (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept { M.decl p with outside := fun c => (M.decl p).outside c || deviceCtx p c } (M.start p)
      (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside (M.start p) (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) (M.start p) (emitted CEv.emit es)

/-- The guarantees of the execution `x` in B of program `p`: every guarantee of B, the declared memory
    limits, the labels of stored data, the declared clauses, the clearance of outside parties, the
    confinement of shares, the hold limits, the declared releases, typed memory, the declared protocols of
    channels and reach, every question asked and every context spawned once per start (and forced out only by its spawner), one rank per lock,
    erasures ordered with every access to their cell, a crash ends the memory of its start, and every handle a
    forced exit passes on was given before it. -/
def CodeModel.BGuarantees (M : CodeModel) (p : String) (x : Execution) : Prop :=
  Consistent x (M.decl p).constDuration (M.decl p).budget (M.decl p).recover (M.decl p).outside ∧ MemoryWithin x (M.decl p).memLimit ∧
    StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x (M.decl p).outside (M.decl p).clearance ∧
    SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit ∧ x.ReleasesDeclared (M.decl p).release ∧ Typed x ∧
    x.ProtocolsKept (M.decl p).protocol ∧ x.ReachKept (M.decl p).reach (fun c => (M.decl p).outside c || deviceCtx p c) ∧ AskOnce x ∧ SpawnsConfined x (M.decl p).device ∧
    LockRanked x ∧ ErasesOrdered x ∧ CrashScoped x (M.decl p).outside (durableOfText p) ∧
    x.SwitchesDeclared (M.decl p).switches ∧ GivesBeforeExit x

/-- The declarations of program `p` in machine S's terms, as the trusted base reads them from its text: by
    context, the context of each start address read from the entries the text declares (`declare entry C L`,
    the code the rules produce for line `L`); the recovery invariant reads durable memory in words of eight
    bytes. -/
def CodeModel.sdeclOf (M : CodeModel) (p : String) : S.SDecl :=
  let d := Decl.ofText p
  { ctxOf := M.srules.ctxOf p (entriesOfText p), outside := d.outside, domain0 := domainsOfText p, level := d.level,
    clearance := d.clearance, memLimit := d.memLimit, budget := d.budget, share := d.share,
    holdLimit := d.holdLimit, reach := d.reach, release := d.release, protocol := d.protocol,
    session := d.session, ctDuration := d.constDuration, recover := fun b => d.recover (fun l => S.read64 b (8 * l)),
    deterministic := d.deterministic, faults := d.faults, random := d.random, ends := d.ends,
    terminates := d.terminates, expected := d.expected, privacy := d.privacy, guess := d.guess,
    qlabel := labelOfText p, durable := durableOfText p, switches := d.switches,
    device := fun c => (devicesOfText p).any fun dv => dv.2.1 == c }

/-- The host contract program `p` selects, with the durable region the text declares as the memory the host
    backs persistently (every other byte is lost at a crash); a program that names no contract of the catalogue
    is refused (`GabbroGoal`), so the default never applies to an accepted program. -/
def CodeModel.scontract (_ : CodeModel) (p : String) : S.OsContract :=
  { (S.osCatalogue (osOfText p)).getD S.genericContract with
    persistent := fun x => match durableOfText p with
      | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n)
      | none => false }

/-- The image of program `p` on machine S: the code its rules produce, with its declarations and the
    classification of system calls of its host contract. -/
def CodeModel.simage (M : CodeModel) (p : String) : S.SImage := M.srules.image p (M.sdeclOf p) (M.scontract p).io

/-- A hardware of S that the selected rows of program `p` admit: it computes the release function of a
    hardware choice the rows admit, loads the image below `2 ^ 32` (the generic contract maps above), crashes,
    faults in memory or faults in the processor only where that choice does, runs its arithmetic in time independent of the data exactly when the row `dataIndependent` is
    selected, stops transient execution at `lfence` exactly when the row `speculationBarrier` is, and confines
    exactly the parties the row `confined` names to the windows the program opens to them. -/
def CodeModel.hwOkS (M : CodeModel) (p : String) (hw : S.SHw) : Prop :=
  ∃ h, M.rowsHold p h ∧ hw.hash = h.hash ∧ hw.mac = h.mac ∧ (hw.crashes = true → h.crashes = true) ∧
    (hw.faults = true → h.faults = true) ∧ (hw.cpuFaults = true → h.cpuFaults = true) ∧
    (∀ i, hw.retAddr i < 2 ^ 32) ∧ (hw.doit = true ↔ ∃ i ∈ M.rowsOf p, i % 16 = 5) ∧ (hw.specBarrier = true ↔ ∃ i ∈ M.rowsOf p, i % 16 = 10) ∧
    (hw.sampling = false ↔ ∃ i ∈ M.rowsOf p, i % 16 = 15) ∧
    (hw.specFollowsCode = true ↔ ∃ i ∈ M.rowsOf p, i % 16 = 12) ∧
    ∀ c, hw.confined c = true ↔ ∃ i ∈ M.rowsOf p, i % 16 = 0 ∧ i / 16 = c

/-- Program `p` runs on S as it is meant to: every run of its code on S, under an operating system that keeps
    its host contract and on hardware its rows admit, exchanges with the outside, in one order and context by
    context, what some run of A of the program does, and each context of the program realises the same
    operations of the language, in order (so the marked operations of the code are those of the program, none
    left out and none made up; spawns, ends, erasures, persists, questions and fences carry no mark: S's own
    legs and the exchanges cover them); a declared device is part of the host on S: no thread of the image runs it, and the program's
    exchanges with it are compared, never its own; every run of A whose outside answers only questions asked and
    passes the program no memory at all (the host of S maps memory only on a call, which A's outside does not
    model) is done so by a run on S under such
    an operating system in which the outside parties and devices write through windows exactly what they write
    and erase in the run of A outside the cells they created and kept, byte by byte and in order (so the code on S never waits for a write the program's outside
    does not make) (a run of A that explains a run of S crashes only where the run of S does, crashes included
    in the exchanges, takes no more faults of memory than it, and a fault of a register of the same context for
    each fault of a register of S, in order), on every hardware of S with
    the same hash, keyed hash and kinds of crash and fault; and when the code of A
    has only sequentially consistent atomics, no run on S executes a plain store marked atomic. -/
def CodeModel.SRealises (M : CodeModel) (p : String) : Prop :=
  (∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw → S.SRun (M.simage p) os hw (S.SState.start os) tr s →
    S.FreshMaps (M.simage p).io (M.simage p).decl.durable tr → S.OutsideKeeps tr (M.simage p) hw.confined →
    (∀ (i : Nat) st k rip t c, tr[i]? = some (st, S.SEv.exec k rip) → st.threads k = some t →
      (M.simage p).decl.ctxOf t.entry = some c → (M.sdeclOf p).device c = false) ∧
    ∃ h es u, M.rowsHold p h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.crashes = hw.crashes ∧ h.faults = hw.faults ∧
      h.cpuFaults = hw.cpuFaults ∧ ReachesBy (M.step p h) (M.init p) es u ∧
      ((emitted CEv.emit es).filter (fun r => match r with | .fault .. => true | _ => false)).length ≤
        (tr.filter fun q => match q.2 with | .fault .. => true | _ => false).length ∧
      (es.filterMap fun e => match e with | some (.glitch c ..) => some c | _ => none) =
        (tr.filterMap fun q => match q.2 with
          | .glitch k _ _ => (q.1.threads k).bind fun t => (M.simage p).decl.ctxOf t.entry
          | _ => none) ∧
      S.exchangesAll (M.simage p) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p).device e.1) ∧
      ∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
        sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧
  (∀ h es u, M.rowsHold p h → ReachesBy (M.step p h) (M.init p) es u → AnswersAsked (emitted CEv.emit es) →
    (∀ c d cap a, (M.decl p).outside c = true → Step.grant c d cap a ∉ emitted CEv.emit es) →
    (∀ c d cap, (M.decl p).outside c = true → Step.share c d cap ∉ emitted CEv.emit es) →
    ∀ hw : S.SHw, hw.hash = h.hash → hw.mac = h.mac → hw.crashes = h.crashes → hw.faults = h.faults → hw.cpuFaults = h.cpuFaults →
    ∃ keyOf os tr s, S.OsOk (M.scontract p) os ∧ S.SRun (M.simage p) os { hw with keyOf := keyOf } (S.SState.start os) tr s ∧
      S.FreshMaps (M.simage p).io (M.simage p).decl.durable tr ∧ S.OutsideKeeps tr (M.simage p) hw.confined ∧
      S.exchangesAll (M.simage p) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p).device e.1) ∧
      (∀ party, (M.decl p).outside party = true ∨ (M.sdeclOf p).device party = true →
        sOutsideBytes tr party = (aOutsideWrites (emitted CEv.emit es) party).flatMap wordBytes) ∧
      ∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
        sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧
  (Code.ScOnly (M.code p) → ∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw →
    S.SRun (M.simage p) os hw (S.SState.start os) tr s → ∀ (i : Nat) (st : S.SState) k rip o r,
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
   ReleasesDeclared d i r, Gabbro.Core.Axiomatic.ProtocolsKept d.protocol r, Gabbro.Core.Ref.ReachKept { d with outside := fun c => d.outside c || deviceCtx p c } i r,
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
   Gabbro.Core.Axiomatic.NoDownFlow x, CryptoHygiene x, Gabbro.Core.Axiomatic.Erasure x d.outside,
   Gabbro.Core.Axiomatic.BudgetsMet x d.budget, Gabbro.Core.Axiomatic.Required x,
   Gabbro.Core.Axiomatic.CrashConsistent x d.recover, LockExclusive x, ReadsFromReal x, MemoryWithin x d.memLimit,
   StoresWithinLabel x, ClausesKept x, Gabbro.Core.Axiomatic.OutsideCleared x d.outside d.clearance,
   SharesConfined x, HoldWithin x d.holdLimit, x.ReleasesDeclared d.release, Typed x, x.ProtocolsKept d.protocol,
   x.ReachKept d.reach (fun c => d.outside c || deviceCtx p c), AskOnce x, SpawnsConfined x d.device, LockRanked x, ErasesOrdered x,
   Gabbro.Core.Axiomatic.CrashScoped x d.outside (durableOfText p), x.SwitchesDeclared d.switches,
   GivesBeforeExit x]

/-- The legs of a run of an image on S, one by one. -/
def sRunList (tr : S.STrace) (img : S.SImage) : List Prop :=
  [S.MemSafe tr img, S.Disjoint tr img, S.RaceFree tr img, S.LockDiscipline tr img, S.LockExclusive tr img,
   S.Confined tr img, S.NoLeak tr img, S.Erasure tr img, S.MemoryWithin tr img, S.NoDownFlow tr img,
   S.ClausesKept tr img, S.Required tr img, S.AskProvenance tr img, S.Current tr img, S.CryptoHygiene tr img,
   S.ConstTime tr img, S.BudgetsMet tr img, S.HoldWithin tr img, S.CrashConsistent tr img,
   S.ProtocolsKept tr img, S.ReachKept tr img, S.ReleasesDeclared tr img, S.OncePerStart tr img,
   S.CtxKnown tr img, S.SwitchesDeclared tr img, S.StoresWithinLabel tr img, S.AnswersCurrent tr img, S.Typed tr img,
   S.SharedMarked tr img]

/-- The legs of the code of an image on S that compare runs or follow runs without end, one by one. -/
def sImageList (img : S.SImage) (os : S.Os) (hw : S.SHw) : List Prop :=
  [∀ ℓ, S.Secure img os hw ℓ false, ∀ ℓ, S.Secure img os hw ℓ true, ∀ ℓ, S.ProbSecure img os hw ℓ,
   S.ProbGuaranteesS img os hw, S.Deterministic img os hw, S.SeqConsistent img os hw, S.Portable img os hw,
   S.Progresses img os hw, S.SharesKept img os hw, S.Continues img os hw, S.RefinesIdealS img os hw, S.EffectsFaithful img os hw,
   S.FaultsMasked img os hw]

/-- On the infinite run `state`, `label` of program `p` with finitely many faults (a fairness premise of the
    hardware), every started context of the program (no device) that has not ended advances again, unless the
    hardware or the host crashes the machine first. -/
def CodeModel.Progresses (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) :
    Prop :=
  (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ ∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) →
  ∀ n c, (state n).ref.started c = true → (M.decl p).outside c = false → deviceCtx p c = false →
    (state n).ref.ended c = false → ∃ m, n ≤ m ∧ (AdvancesAt (M.code p) (deviceCtx p) (M.decl p).outside state label m c ∨ label m = some (.env .crash) ∨
      (state m).ref.ended c = true)

/-- Every context of program `p` (no device) that a run reached started and not ended waits for the outside or
    can go on, without a crash and without a fault of memory or of a register, to a synchronising step, as B's
    first progress conjunct: a context that only spins on what it has taken never continues, and a fault is
    never the way out of a loop. -/
def CodeModel.Continues (M : CodeModel) (p : String) (h : Hw) : Prop :=
  ∀ es u c, ReachesBy (M.step p h) (M.init p) es u → u.ref.started c = true → (M.decl p).outside c = false →
    deviceCtx p c = false → u.ref.ended c = false → Waiting (M.code p) (deviceCtx p) u c ∨ ∃ es' u' r v d cell w,
      ReachesBy (M.step p h) u es' u' ∧ some (.env .crash) ∉ es' ∧ (∀ l v, some (.env (.fault l v)) ∉ es') ∧
      (∀ c' pc r' v' cap, some (.glitch c' pc r' v' cap) ∉ es') ∧ some (CEv.act c (some r) v d cell w) ∈ es' ∧
      r.synchronizes (M.decl p).outside = true

/-- A reference step without its duration and the indices of other events it names: the ideal run takes the
    same steps in another order, so its timing and its indices may differ (a clock is the environment's input
    there, `impl`). -/
def Step.untimed : Step → Step
  | .alloc c base size label kind purpose _ layout exec => .alloc c base size label kind purpose 0 layout exec
  | .free c via _ => .free c via 0
  | .access c via ev a _ => .access c via { ev with rf := none } a 0
  | .crypto c key nonce purpose algo _ => .crypto c key nonce purpose algo 0
  | .ctEq c a b _ => .ctEq c a b 0
  | .tick c _ => .tick c 0
  | r => r

/-- An event of a code run without durations and clock values. -/
def CEv.untimed : CEv → CEv
  | .act c r v _ _ _ => .act c (r.map Step.untimed) v 0 0 0
  | .spec c pc n _ _ sc => .spec c pc n 0 0 sc
  | e => e

/-- A step of a context in `u` reads what steps of others write, or others read what it writes: a take or a
    pick (the messages and handles that arrived), an allocation or a release (which cells are free), and a
    store to durable memory (which the cache and a crash read). -/
def readsOthers (code : Code) (u : CSys) : CEv → Bool
  | .act _ (some (.alloc ..)) .. | .act _ (some (.free ..)) .. => true
  | .act _ (some (.access _ _ ev _ _)) .. => ev.kind.writes && u.ref.inDurable ev.loc
  | .act c none .. => match code.instr (u.ctl c).pc with
    | some (.take ..) | some (.pick ..) => true
    | _ => false
  | _ => false

/-- The implementation machine of program `p` as the ideal construction reads it: a step of a program context
    is that context's step, the outside steps are the environment's, and a step is visible when another
    context or the outside can see it (`visibleTo`) or it reads what others write (`readsOthers`), so a unit
    is a whole private stretch of one context; a clock shows what the environment chooses (the ideal run
    reorders the steps a clock counts); a fault is an error step of the environment, which may strike inside a
    unit; the ideal run takes the same. -/
def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv × Bool
  step u e v := ∃ e' w, CStep (M.code p) (M.decl p) { h with isolated := fun _ => false, wall := w } u e' v ∧
    e = e'.map fun x => (CEv.untimed x, readsOthers (M.code p) u x)
  actor := fun _ e => match e with
    | some (.act c .., _) => some c
    | _ => none
  visible e := match e with
    | some (.act _ _ v _ _ _, b) => v || b
    | some (.env (.fault ..), _) => false
    | some (.env _, _) => true
    | some (.spec .., _) => false
    | some (.noise _ _, _) => true
    | some (.glitch .., _) => false
    | none => false
  error e := match e with
    | some (.env (.fault ..), _) | some (.glitch .., _) => true
    | _ => false
  forces := fun _ e => match e with
    | some (.act _ (some (.preempt _ c')) .., _) => some c'
    | _ => none

end Gabbro.Core.Goal
