module

public import Core.Trusted.Code
public import Core.Trusted.Decl.WellFormed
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
  from the program text by the trusted base (`Decl.Text`), and every accepted program declares only in the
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
  step, or waiting for the outside), unless the hardware or the host crashes the machine or it is forced out; every
  execution of B in which a context of the program started in this start and has not ended extends without a
  crash or a fault to one in which it takes a synchronising step, and on every fair chain of executions it
  synchronises, waits for the outside or ends; a program whose
  atomics are sequentially consistent and that reads no clock behaves in B as in A when the outside writes no
  memory or the hardware is multi-copy atomic (sequential consistency); a program that reads no clock behaves the same on every hardware choice
  of the same confinement, hash, keyed hash, key store, crashes and kinds of faults (only durations and
  transient behaviour differ), in A and in B (in B unless only the
  new choice is multi-copy atomic, which every run of A is anyway); and a program that declares itself deterministic
  takes the same course for the same answers on hardware whose registers do not fault, in A and in B (a
  fault of a register is no answer; so the checker refuses the declaration where
  the course depends on the schedule or on the value a clock shows); and under every valid adversary that lets
  each answer to a declared random question arrive once per ask, drawn by its declared weights, every
  declared bound on ending, on almost-sure ending and on the expected number of steps holds, and every
  declared private source is differentially private with its declared factor against every adversary that
  decides from its view, and no adversary that decides from its view guesses the
  answer to a declared random question with more than its declared probability, over A (`Prob`) and over B
  (`ProbB`); and every context of a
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
  that an x86-64 processor runs the instructions of S as S defines them, with x86-TSO and no transient
  behaviour beyond `S.Transient` and `S.SState.sampleOf`; that the rows `hash` and `mac` of the target table
  do what `S.SHw` says of them: a `mac` begins with `lfence`, writes no memory, leaves no key material and
  clears every register outside S it uses; that the image is loaded below `2 ^ 32`, where no mapping of the
  host lies;
  that the instructions S does not observe take time independent of their data: S observes the address of
  every access and of every transient one, every jump direction, every division's operands, the operands of
  every unkeyed hash, the arguments of every system call (the payload of every output under a blind contract
  aside, a declared release included only there) with the bytes the host reads for it and, under a contract
  that is not blind, every other register and the flags of the caller, and, unless the rows
  `dataIndependent` and `bufferSamplingOff` are both selected, every arithmetic and comparison operand, every
  value a register move or `setcc` writes and every word a load, a store or a locked instruction moves, with
  the words of its line; a device
  the text declares acts as the program of its kind in the catalogue, `Platform.Devices`, which is part of its
  row, and on S is part of the host, confined to the windows given to it where the row `confined` names it;
  on S the rows `isolated`, `partitioned` and `timingFlush` count for nothing, since S shows every
  observation live to a party sharing the core; without the rows `speculationFollowsCode` and
  `bufferSamplingOff` a party sharing the core reads memory and registers itself, so a program that holds a
  secret (an answer above the lowest label, a random or private question, a guessing bound or a key) selects
  both: a key adds them itself, and for every other secret noninterference with time and the privacy and
  guessing bounds hold on S only with them; the privacy bound on S speaks of everything an observer at every
  level sees, the words threads load included, so a private answer reaches no word a thread loads before its
  noise is added (a sum of private records in registers only); every question above the lowest label (a
  secret, random or private answer) needs a blind contract on S, since otherwise the host's answer is seen;
  and the host mitigates its own branch-target and return speculation on every entry,
  as the row `speculationFollowsCode` states),
  the selected host contract of the operating system (which also carries the links between linked programs
  authentically, and maps memory to outside parties only outside the durable region of the program: the
  host gives a device or itself no window onto the program's persistent memory; the host sees every system
  call and keeps what the calls pass to it to itself, so it is no observer; it keeps the program's memory
  resident and to itself outside calls too (no compression, merging of equal pages, swapping or dumping of it,
  no access to it by another process, speculative too: no path of the host through a conditional branch, a
  speculative race or code another process loads into it reaches the program's pages or saved registers
  transiently, for example since they are absent from its direct map; the host's branch-target and return
  speculation is the hardware half, which the row `speculationFollowsCode` covers, and without that row S
  lets another process read them through it); it keeps the registers, the flags and the instruction pointer
  it saves outside calls (on a preemption or an interrupt) to itself as it keeps memory (no tracing,
  profiling or other architectural read of them by another party, such as `ptrace`, perf sampling or
  `/proc`; transient reads stay with the row `speculationFollowsCode`) and exposes no energy, power or
  current reading of the processor, its package or its memory to another party; no other party changes a
  thread's registers, flags or instruction pointer, runs a handler in it, or ends one thread while the others
  run (a signal ends the whole program, which is a crash, `Hw.crashes`, that row 8 excludes, or is ignored;
  threads end by the exit and stop calls, a trap or a crash); and its handling of a page takes time and leaves a footprint that
  depend on the page's address only; its time and its footprint in the
  caches on a call depend only on the call's number, the ranges it reads and fills and the addresses it stores
  to, its arguments and, under a contract that is not blind, every register of the caller (the host saves them
  on entry; a blind host saves and handles them in time and footprint independent of their values), the
  bytes it reads and,
  of an input, the answer and the bytes it stores, which S shows
  a co-resident party, but not on the payload of an output nor on the answer of an input under a contract that states a blind path (`S.SysIO.blind`, contract
  `1` of the catalogue), where it also answers an output alike whatever its payload in the arguments, at
  the same view;
  the host backs the durable region with storage that reads zero at the program's first start and that
  nothing but the program changes between starts, and the platform makes a line written back (a completed
  flush, an eviction) durable at once, eight aligned bytes atomically on power failure (its persistence
  domain, as ADR or eADR provide) (a store edited offline is no store of this contract);
  a call keeps the registers and the flags the contract says it keeps (`S.SysIO.keeps`; the generic contract
  keeps all but `rax`, `rcx` and `r11`, as Linux does on x86-64); a stop call completes before it
  returns, and a revoke call closes its window before it returns zero; a fault of a division ends the program; a grant or share of an outside party is ordered after
  everything that party did before, as a host's mapping with its shootdown is), that every party reaching the
  program's memory is one the text declares (an outside party or a device: the platform has no other bus
  master that reaches it), that a crash ends every window the host gave an outside party (the platform resets its memory protection and its devices with the program, and non-durable memory reads zero at every start, as a loader zeroes recycled pages), that a fault of the processor hits data only (the
  instruction pointer, the flags and the fetched code keep their values, `Hw.cpuFaults`), and on S that the
  processor's registers do not fault at all (`hwOkS` selects row 7, `reliableCompute`, for every program,
  `rowsOfS`: on S every access and every call goes through a register, so a fault there breaks memory safety
  against which no code defends; lockstep cores or hardened logic), that a fault of memory never changes the
  code (the platform keeps the image intact, `Hw.faults`, and no party outside, confined or not, reaches it), and that it never changes the runtime's own
  bookkeeping either: which cells exist with which extent, generation, kind and label, which handles a context
  holds, which locks are held, and the return addresses of calls (the model keeps these outside of memory, so
  a memory fault hits only the data words of cells; the platform keeps them in memory a fault does not reach,
  such as memory with error correction), that no party observes the platform physically beyond what the machines show (power
  draw, electromagnetic emanation, probing of buses or memory, remanence of memory after power-off), that a
  device the text declares
  reaches memory coherently with the processors (a platform without coherent DMA is no platform of these rows),
  and the fairness of hardware and host in the
  progress legs; the outside is otherwise free in all three machines. The legs
  treat the hardware's release functions as functions and nothing more: a declared release sends their value,
  and the one cryptographic assumption is that a keyed hash the hardware computes (`Hw.mac`, the same on A, B
  and S, where it is a row of the target table: the processor's key store or the host's key service) reveals nothing of its data to the outside, whose keys the hardware generates and holds in its key
  store (`Hw.keyOf`) out of reach of every program, access and system call, and each of which hashes one data
  only (`CryptoHygiene`: an operation without a nonce is the one use of its key, so no released result is
  compared against another); a wrap (`wrap`, a row of the target table as well) puts the key under another
  key into its destination, and that the wrapped key reveals nothing of either key is an instantiation
  duty of the platform (named with `PlatformOk`), not a predicate on `Hw`: A and B leave the destination's words as they are, as if the wrapped key were a value
  independent of the key (a modelling choice, not part of the assumption: A and B leave the destination's
  words as they are, and no wrap goes into the durable range, so the hygiene legs forbid reading or
  read-modify-writing the destination's words back
  before a write to them intervenes, and the divergence stays unobservable). An unkeyed hash releases nothing (a dictionary would invert it); that no one
  finds a second word with the hash of a given one (`Hw.hash`, second-preimage resistance) is assumed as well:
  a unit that installs only what hashes to a fused digest (the microcode unit) relies on it. A keyed operation
  (`mac`, `crypto`, `wrap`) takes time and leaves a footprint independent of the value of its key (the
  hardware's durations see no key). The key store is
  volatile, so every key, the attestation key of a measurement unit included, is fresh at every start; that a
  verifier learns the attestation key of each start (as a TPM certifies a fresh attestation key under its
  persistent endorsement key, which no program reaches and which certifies only keys) is assumed of the
  platform that declares such a unit. A crash closes every channel to the outside, so a peer begins a new
  session with the restarted program (the protocol legs walk each start anew). A microcode update a unit installs during a run changes no row: the
  selected rows hold of the hardware before and after every update. The source that answers a declared random question (an entropy device
  of the catalogue or the host's random service, under the host contract) draws each answer anew, independent
  of every earlier draw and of everything the outside chooses, with the weights the text declares for the
  question, answers each ask at most once (no second answer to an ask arrives), and shows the draw to no
  party but the program: the probabilistic legs (bounds on ending, on
  expected steps and on guessing, over A, B and S) rest on it, as noninterference rests on the host keeping
  answers to itself.
-/
@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies: for every program text, the code it elaborates to, and the
    checker, both functions computed from the text. The declarations, the starting domains and the selected
    rows are not supplied by the model: the trusted base reads them from the text itself (`Decl.Text`). -/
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

open Classical in
/-- The rows of the catalogue program `p` selects, read from its text; a program whose code computes a keyed
    hash or another keyed operation (`mac`, `crypto`, `wrap`) or creates a key cell selects data-independent timing, the speculation barrier, speculation that follows the code and immunity
    to buffer sampling too (rows 5, 10, 12 and 15), since only there the operation shows nothing of its data, no
    transient run reaches a `mac` and shows its result, an oracle under the key, and no co-resident party samples
    a key from the buffers of the core. A program under a host contract with a blind path selects data-independent timing
    (row 5) and immunity to buffer sampling (row 15) too: only there does the processor move a payload the host leaves unseen without showing it, in time and in buffer traffic. A program that compares in constant time (`ctEq`) selects row 5 as well: the words a comparison
    reads reach no view of the hardware, so only on hardware whose time follows no value (no
    value-following prefetcher, a fixed clock) does the comparison's time show nothing of them; its
    footprint may still follow its result where the core samples its buffers, which the result shows anyway; and
it selects row 15 (no buffer sampling) as well, since the touch clause of row 5 binds only where sampling
is off. -/
noncomputable def CodeModel.rowsOf (M : CodeModel) (p : String) : List Nat :=
  rowsOfText p ++ (if (∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb 1 pu ly ex) then [5, 10, 12, 15] else []) ++
    (if ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b) then [5, 15] else []) ++
    (if ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = true then [5, 15] else [])

/-- The selected rows of the one catalogue hold of the hardware choice `h`, and the host it stands for takes a
    send blindly exactly when the host contract the text selects states a blind path. A text whose selected rows
    no duration function satisfies together is refused by the checker; well-formedness alone does not exclude it. -/
def CodeModel.rowsHold (M : CodeModel) (p : String) (h : Hw) : Prop :=
  (∀ i ∈ M.rowsOf p, (catalogue i).holds h) ∧ h.PlatformOk ∧
    h.blindHost = ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false

/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : String) (h : Hw) : CSys → Option CEv → CSys → Prop :=
  CStep (M.code p) (M.decl p) h

/-- The reference state program `p` starts in: its starting domains and the durable region its text declares. -/
def CodeModel.start (M : CodeModel) (p : String) : State := State.empty (M.initDom p) (durableOfText p)

/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : String) : CSys := codeInit (M.code p) (M.initDom p) (durableOfText p)

/-- Every entry `p` declares names an instruction below the device base, no two declared contexts share
    an entry, and context `0` without a declared entry starts at `0`: a declared context never starts in
    device code, at another declared context's entry or in nothing. A declared entry line is also a form-start
    line of the rules' partition, so `Rules.ctxOf` finds the form beginning there for its context — the first
    declared at that address where empty templates collide, a collision `ImageKept`/`SRealises` refuse.
    Undeclared contexts' entries (and whether `0` itself holds an instruction) are the elaboration's defaults, bound only through the goal's device-base tail and `SRealises`. -/
def CodeModel.EntryBound (M : CodeModel) (p : String) : Prop :=
  (∀ c l, (c, l) ∈ entriesOfText p → (M.decl p).device c = false →
    (M.code p).entry c = l ∧ l < deviceBaseOfText p ∧ (M.code p).instr l ≠ none) ∧
  (∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ → l₁ ≠ l₂) ∧
  ((∀ l, (0, l) ∉ entriesOfText p) → (M.code p).entry 0 = 0) ∧
  (∀ c l, (c, l) ∈ entriesOfText p → l ∈ M.srules.formStartLines p)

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
  NoninterferentAt E h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level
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
    (M.readOf p tr').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ =
      (M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ ∧
    sharedSeen h tr' = sharedSeen h tr

/-- What the observer at level `ℓ` sees of a run of A of program `p`: its timed observations, the states of
    the shared timing cells as co-resident software probes them, and which contexts can act after each step
    (the scheduler, which never runs a context that cannot act, sees it). -/
noncomputable def CodeModel.lowObs (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List (Ctx → Prop) :=
  ((M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
      (M.decl p).level h.isolated ℓ, sharedSeen h tr, enabledSeen (M.code p) (M.decl p) h (M.init p) tr)

/-- What the observer at level `ℓ` sees of a chain of executions of B of program `p`: the timed observations
    of the execution it has reached and, as over A, the timing cells it shares and which contexts can add an
    event after each step. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List (Ctx → Prop) :=
  ((lastExec (M.initDom p) hs).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated ℓ, (lastExec (M.initDom p) hs).sharedSeen h.outsideTouches h.wall,
    enabledSeenB (M.execsB p h) (M.decl p) (M.initDom p) hs)

/-- The contexts program `p` declares as devices: their liveness is the device's named assumption. -/
def deviceCtx (p : String) (c : Ctx) : Bool := (devicesOfText p).any fun dv => dv.2.1 == c

/-- The guarantees of the run of A of program `p` that takes the events `es`: every guarantee of A, its
    explicit forms of the guarantees B states separately, and every release is declared, the messages sent on
    every channel follow its declared protocol and reach, and a crash ends the memory of its start. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) hw ∧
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
    erasures ordered with every access to their cell, and a crash ends the memory of its start. -/
def CodeModel.BGuarantees (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : Prop :=
  Consistent x (M.decl p).constDuration (M.decl p).budget (M.decl p).recover (M.decl p).outside ∧ MemoryWithin x (M.decl p).memLimit ∧
    StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x hw (M.decl p).outside (M.decl p).clearance ∧
    SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit ∧ x.ReleasesDeclared (M.decl p).release ∧ Typed x ∧
    x.ProtocolsKept (M.decl p).protocol ∧ x.ReachKept (M.decl p).reach (fun c => (M.decl p).outside c || deviceCtx p c) ∧ AskOnce x ∧ SpawnsConfined x (M.decl p).device ∧
    LockRanked x ∧ ErasesOrdered x ∧ CrashScoped x (M.decl p).outside (durableOfText p) ∧
    x.SwitchesDeclared (M.decl p).switches

/-- The legs of A for program `p` along the events `es`, one by one. -/
def CodeModel.AList (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : List Prop :=
  let i := M.start p
  let r := emitted CEv.emit es
  let d := M.decl p
  [MemorySafe i r, ToctouFree i r, LeakFree i r, Gabbro.Core.Ref.NoDownFlow i r, CryptoHygienic i r,
   Gabbro.Core.Ref.Erasure d.outside i r, Confinement i r, Gabbro.Core.Ref.LockDiscipline i r,
   Gabbro.Core.Ref.AskProvenance i r, Gabbro.Core.Ref.ConstTime d.constDuration i r,
   Gabbro.Core.Ref.RaceFree i r, Gabbro.Core.Ref.BudgetsMet d.budget i r, Gabbro.Core.Ref.Required i r,
   Gabbro.Core.Ref.CrashConsistent d i r, CrashImages d i r, ClausesHold i r, BoundsMet d i r, Faithful i r,
   Gabbro.Core.Ref.OutsideCleared d hw i r, DisjointRun i r, LockExclusiveRun r, TypedRun i r, AskOnceRun i r,
   SpawnOnceRun i r, StoresWithinLabelRun i r, SharesConfinedRun i r, ReadsFromRealRun i r,
   ReleasesDeclared d i r, Gabbro.Core.Axiomatic.ProtocolsKept d.protocol r, Gabbro.Core.Ref.ReachKept { d with outside := fun c => d.outside c || deviceCtx p c } i r,
   Gabbro.Core.Ref.CrashScoped (durableOfText p) d.outside i r, Gabbro.Core.Ref.SwitchesDeclared d i r]

/-- The legs of A that hold on every run of A by the construction of the machine, so no program breaks them:
    constant time is the selected row `compare` (index 9), events are faithful and reads name real writes
    because the code reads what memory holds and the outside only writes (indices 17 and 26), and the cells
    that are not freed lie apart because the allocator and the outside create a cell only apart from them
    (index 19, as B's index 3), and the answer an effect rests on is the newest one the context received
    because the code takes it as `newestReceived` at the effect (index 1, as B's index 5). They stay
    legs of the goal; the predicates themselves are broken by step lists in `Proofs.Ref`. -/
def aBuiltIn : List Nat := [1, 9, 17, 19, 26]

/-- The legs of B that hold on every execution of B by its construction (`ExecutionOf`): well-formedness,
    disjoint cells, exclusive locks and real reads-from are part of the runtime (indices 0, 3, 17, 18),
    constant time is the selected row `compare` (index 10), and the answer an effect rests on is the newest
    the context received, as `AuthIdx` picks it (index 5). -/
def bBuiltIn : List Nat := [0, 3, 5, 10, 17, 18]

/-- The legs of B for program `p` on the execution `x`, one by one. -/
def CodeModel.BList (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : List Prop :=
  let d := M.decl p
  [x.WellFormed, Spatial x, Temporal x, Gabbro.Core.Axiomatic.Disjoint x, Gabbro.Core.Axiomatic.RaceFree x,
   Gabbro.Core.Axiomatic.Current x, NoLeak x, Confined x, Gabbro.Core.Axiomatic.LockDiscipline x,
   Gabbro.Core.Axiomatic.AskProvenance x, Gabbro.Core.Axiomatic.ConstTime x d.constDuration,
   Gabbro.Core.Axiomatic.NoDownFlow x, CryptoHygiene x, Gabbro.Core.Axiomatic.Erasure x d.outside,
   Gabbro.Core.Axiomatic.BudgetsMet x d.budget, Gabbro.Core.Axiomatic.Required x,
   Gabbro.Core.Axiomatic.CrashConsistent x d.recover, LockExclusive x, ReadsFromReal x, MemoryWithin x d.memLimit,
   StoresWithinLabel x, ClausesKept x, Gabbro.Core.Axiomatic.OutsideCleared x hw d.outside d.clearance,
   SharesConfined x, HoldWithin x d.holdLimit, x.ReleasesDeclared d.release, Typed x, x.ProtocolsKept d.protocol,
   x.ReachKept d.reach (fun c => d.outside c || deviceCtx p c), AskOnce x, SpawnsConfined x d.device, LockRanked x, ErasesOrdered x,
   Gabbro.Core.Axiomatic.CrashScoped x d.outside (durableOfText p), x.SwitchesDeclared d.switches]

/-- The A legs are 32 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem CodeModel.AList_length (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) :
    (M.AList p hw es).length = 32 := rfl

/-- The B legs are 35 literal entries, as `Statement`'s nonvacuity lengths measure. -/
theorem CodeModel.BList_length (M : CodeModel) (p : String) (hw : Hw) (x : Execution) :
    (M.BList p hw x).length = 35 := rfl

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
    deviceCtx p c = false → u.ref.ended c = false → Waiting (M.code p) (deviceCtx p) u c ∨ ∃ es' u' r v d cell w t,
      ReachesBy (M.step p h) u es' u' ∧ some (.env .crash) ∉ es' ∧ (∀ l v, some (.env (.fault l v)) ∉ es') ∧
      (∀ c' pc r' v' cap, some (.glitch c' pc r' v' cap) ∉ es') ∧ M.step p h u' (some (CEv.act c (some r) v d cell w)) t ∧
      r.synchronizes (M.decl p).outside = true ∧ r.givesFresh u'.ref

/-- A reference step without its duration and the indices of other events it names: the ideal run takes the
    same steps in another order, so its timing and its indices may differ (a clock is the environment's input
    there, `impl`). -/
def Step.untimed : Step → Step
  | .alloc c base size label kind purpose _ layout exec => .alloc c base size label kind purpose 0 layout exec
  | .allocFail c size label kind purpose _ layout exec => .allocFail c size label kind purpose 0 layout exec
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
  | .act _ (some (.alloc ..)) .. | .act _ (some (.allocFail ..)) .. | .act _ (some (.free ..)) .. => true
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
  strikes e := match e with
    | some (.glitch c .., _) => some c
    | _ => none
  forces := fun e => match e with
    | some (.act _ (some (.preempt _ c')) .., _) => some c'
    | _ => none
  endsAll e := match e with
    | some (.env .crash, _) => true
    | _ => false

end Gabbro.Core.Goal
