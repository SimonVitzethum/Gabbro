module

public import Core.Trusted.Code
public import Core.Trusted.Platform.Start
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
  domain changes the program may make (a switch clears every register). The language runs on both base machines itself:
  machine A executes the code operationally,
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
  memory or the hardware is multi-copy atomic (sequential consistency); a program that reads no clock behaves the same
  on every hardware choice
  of the same confinement, hash, keyed hash, key store, crashes and kinds of faults (only durations and
  transient behaviour differ), in A and in B (in B unless only the
  new choice is multi-copy atomic, which every run of A is anyway); and a program that declares itself deterministic
  takes the same course for the same answers and the same decisions of the memory provider (allocation
  outcomes are inputs, as `InputAt` reads them), up to renaming the instances allocations receive, on hardware
  whose registers do not fault, in A and in B (a fault of a register is no answer; a clock reading is an
  answer like any other, so the declaration speaks of runs that read the same clock values); and under every
  adversary valid under the field's policy (letting each answer to a declared random question arrive at
  most once per ask and drawing its payload afresh at the declared weights only on hardware carrying
  row 17, `freshRandom`; without the row the payload is the adversary's, every such adversary and
  replaying or correlated sources included), every
  declared bound on ending, on almost-sure ending and on the expected number of steps holds, and every
  declared private source is differentially private with its declared factor against every adversary that
  decides from its view, and no adversary that decides from its view guesses the
  answer to a declared random question with more than its declared probability, over A (`Prob`) and over B
  (`ProbB`); and every context of a
  domain with a declared share advances within its share of rounds of a scheduler that is fair with a bound;
  and accepted programs linked by sessions they declare dually, running together, keep every session
  where both ends select row 20 (`authenticLink`) and never wait for each other in a cycle for ever on
  fair system runs, over A (`Compose`) and over B (`ComposeB`); every effect of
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
  hold for   accepted programs. The assumptions are the selected rows of the hardware catalogue — the host duties
  named below that rows 24 to 27 name (no undeclared access, resident private memory, no physical
  observation, no restore) are conjuncts of `GabbroGoal`: every accepted text selects all four rows, and
  without a row one step per machine under the same guard occurs on A, B and S and breaks a
  leg — the effects differ: an `undWrite` writes a word and its durable contents on A, only an
  event on B and one byte of RAM (with a stale entry) on S; an `undRead` reads a word on A,
  only an event on B and only a byte address on S; an `undSet` sets a register, its handle and
  the instruction pointer in one step on A and B, but on S register and instruction pointer
  are two steps (`undSet`/`undRip`) with no handle or label; a `copyOut`/`physObs` records a
  word on A, a byte with its value on S and only an event on B; on A and S a restore replays
  the whole state (on B a restore is the hardware event `.restore`, which `CryptoHygiene`
  forbids in every execution; its effect on the contexts is not modelled, since every
  execution containing it already breaks that leg); the remaining host
  duties (signals or handlers in a thread beyond row 22, no counter exposed) are tier-3 named assumptions of the
  platform outside the Lean statement, as PERFECT-MODEL §7 lists them (for S also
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
  `dataIndependent` (which `hwOkS` ties to a fixed frequency and no value-following prefetch, row 5) and
  `bufferSamplingOff` are both selected, every arithmetic and comparison operand, every value a register
  move or `setcc` writes and every word a load, a store or a locked instruction moves, with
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
  authentically where the receiving end selects row 20, and maps memory to outside parties only outside the
  durable region of the program: the
  host gives a device or itself no window onto the program's persistent memory; the host sees every system
  call and keeps what the calls pass to it to itself, so it is no observer; it keeps the program's memory
  resident and to itself outside calls too under row 25 (`residentPrivate`, selected by every accepted
  text: no compression, merging of equal pages, swapping or dumping of it, and no copy of a word leaves
  memory — without the row a `copyOut` step places such a copy where an observer reads it, and
  `MemorySafe` resp. `MemSafe` on S breaks; no access to it by another process is row 24 below,
  speculative too: no path of the host through a conditional branch, a
  speculative race or code another process loads into it reaches the program's pages or saved registers
  transiently, for example since they are absent from its direct map; the host's branch-target and return
  speculation is the hardware half, which the row `speculationFollowsCode` covers, and without that row S
  lets another process read them through it); under row 24 (`noUndeclaredAccess`, selected by every
  accepted text) no party outside the declarations — no hypervisor without confidential computing, no
  system-management or secure-monitor firmware, no management engine, no tracer, debugger or profiler
  — reads or writes the program's memory or registers: it keeps the registers and the instruction pointer
  it saves outside calls (on a preemption or an interrupt) to itself as it keeps memory (on S also
  the flags, which A and B do not have: no tracing,
  profiling or other architectural read of them by another party, such as `ptrace`, perf sampling or
  `/proc`; transient reads stay with the row `speculationFollowsCode`) and no other party changes a
  thread's registers or instruction pointer (on S also its flags; without the row an `undRead`, `undWrite` or
  `undSet` step does so and breaks `MemorySafe`/`Typed` resp. `MemSafe` on S); it exposes no energy, power or
  current reading of the processor, its package or its memory to another party (row 26,
  `noPhysicalObservation`, below); no other party
  runs a handler in it; but an outside party may at any
  instruction boundary stop a single thread while the others run (a `preempt` outside step, its handles and
  locks passing as at a program preempt) only where row 22 (`noSignals`) does not hold: under row 22 the
  host stops no single context of the program and lets no handler run in one, so no such step occurs there
  (in A and in B alike); a signal that ends the whole program is a crash, `Hw.crashes`, that row 8
  excludes, or is ignored; threads end by the exit and stop calls, a trap or a crash); that a host stops
  a single thread without row 22 yet without handing its handles to the outside party is open work of
  the model, not part of this contract; and its handling of a page takes time and leaves a
  footprint that
  depend on the page's address only; its time and its footprint in the
  caches on a call depend only on the call's number, the ranges it reads and fills and the addresses it stores
  to, its arguments and, under a contract that is not blind, every register of the caller (the host saves them
  on entry; a blind host saves and handles them in time and footprint independent of their values), the
  bytes it reads and,
  of an input, the answer and the bytes it stores, which S shows
  a co-resident party, but not on the payload of an output nor on the answer of an input under a contract that states a
  blind path (`S.SysIO.blind`, contract
  `1` of the catalogue), where it also answers an output alike whatever its payload in the arguments, at
  the same view;
  the host backs the durable region with storage whose contents at a start are free (whatever a previous
  deployment, a disk from another system or loader boot data left there: no start reads zero there by
  promise; a first allocation of the region zeroes its words (no earlier cell there keeps them),
  and a program carrying a declared recovery invariant carries it for every such contents (a
  sanitising step cannot precede a crash at the first step); outside the region a start
  reads zero), and
  between starts nothing but the program changes it, and the platform makes a line written back (a completed
  flush, an eviction) durable at once — eight aligned bytes atomically on power failure only under row 11
  (`persistAtomic`; without it a crash may tear an aligned word between its old and new halves, which a
  `fault` step shows) (a store edited offline is no store of this contract);
  a call keeps the registers and the flags the contract says it keeps (`S.SysIO.keeps`; the generic contract
  keeps all but `rax`, `rcx` and `r11`, as Linux does on x86-64); a stop call completes before it
  returns, and a revoke call closes its window before it returns zero; a fault of a division ends the program; a grant
  or share of an outside party is ordered after
  everything that party did before, as a host's mapping with its shootdown is), that every party reaching the
  program's memory is one the text declares (an outside party or a device: the platform has no other bus
  master that reaches it; that no undeclared party reaches it is row 24, `noUndeclaredAccess`, above:
  privileged software below the program — a hypervisor without confidential computing,
  system-management or secure-monitor firmware, a management engine — and a second process with
  tracer rights are the undeclared parties whose reads, writes and register settings the row's
  steps show and the rows of every accepted text exclude), that a crash ends every window the host
  gave an outside party (the platform resets its memory
  protection and its devices with the program, and non-durable memory reads zero at every start, as a loader zeroes
  recycled pages), that a fault of the processor hits data only (the
  instruction pointer, the flags and the fetched code keep their values, `Hw.cpuFaults`), and on S that the
  processor's registers do not fault where row 7 is selected (`hwOkS` ties row 7, `reliableCompute`, to
  `SHw.cpuFaults = false` where the text selects it, and every accepted text does: on S every access and
  every call goes through a register, so a fault there breaks memory safety against which no code defends;
  lockstep cores or hardened logic), that a fault of memory never changes the
  code and never changes the runtime's own bookkeeping either — which cells exist with which extent,
  generation, kind and label, which handles a context holds, which locks are held, and the return addresses
  of calls — only under row 18 (`imageIntact`, `Hw.imageIntact`, selected by every accepted text: the
  platform keeps the image intact and keeps the bookkeeping in memory a fault does not reach, such as memory
  with error correction, and no party outside, confined or not, reaches either; the model keeps the
  bookkeeping outside of memory, so a memory fault hits only the data words of cells there, and on S the
  image's bytes lie in memory at its addresses, which a fault or an outside write overwrites only without
  the row), that under row 26 (`noPhysicalObservation`, selected by every accepted text) no party
  observes the platform physically beyond what the machines show
  (power
  draw, electromagnetic emanation, probing of buses or memory, remanence of memory after power-off;
  without the row a `physObs` step observes any word at observer level zero and breaks
  `MemorySafe` resp. `MemSafe` on S), and under row 27 (`noRestore`, selected by every accepted
  text) no snapshot restore, rollback, fork or duplicate of the running state occurs (without
  the row a `restore` step rewinds the key and nonce bookkeeping and breaks `CryptoHygienic`
  resp. `CryptoHygiene` on S), that a
  device the text declares
  reaches memory only under the rows the text selects: a queued device write is visible to the processors
  once drained, at once coherently only under row 13 (`dmaCoherent`), and behind a translation the device
  cached it may still write through the stale translation after its window was revoked until the platform
  flushes that cache, which it does only under row 21 (`iommuFlushOnRevoke`),
  and the fairness of hardware and host (row 19, selected by every accepted text: `Hw.fair` with
  `Hw.fairBound` on A and B, `Os.fairSched` with `Os.fairBound` under the selected contract on S; the
  fields are the named assumption and no step reads them, and real runs are fair under it; the
  progress legs quantify over fair runs themselves (`FairRun`/`Fair`) and the shares legs over runs
  fair with every positive bound (no leg takes the named bound as its bound), and over fair system
  runs (on A with buffer delivery as part of fairness; on B and S scheduler fairness, the delivery
  duties in the stuck and extension clauses));
  the outside is otherwise free in all three machines. The legs
  treat the hardware's release functions as functions and nothing more: a declared release sends their value,
  and the one cryptographic assumption is that a keyed hash the hardware computes (`Hw.mac`, the same on A, B
  and S, where it is a row of the target table: the processor's key store or the host's key service) reveals nothing of
  its data to the outside, whose keys the hardware generates and holds in its key
  store (`Hw.keyOf`) out of reach of every program, access and system call, and each of which hashes one data
  only (`CryptoHygiene`: an operation without a nonce is the one use of its key, so no released result is
  compared against another); a wrap (`wrap`, a row of the target table as well) puts the key under another
  key into its destination, and that the wrapped key reveals nothing of either key is an instantiation
  duty of the platform (named with `PlatformOk`), not a predicate on `Hw`: A and B leave the destination's words as they
  are, as if the wrapped key were a value
  independent of the key (a modelling choice, not part of the assumption: A and B leave the destination's
  words as they are, and no wrap goes into the durable range, so the hygiene legs forbid reading or
  read-modifying the destination's words back, or comparing such a word against a different word,
  before a write to them intervenes (a comparison of a destination word against itself reads the same
  word twice and is excepted), and the divergence stays unobservable). An unkeyed hash releases
  nothing (a dictionary would invert it). No injectivity of `Hw.hash` or `Hw.mac` is assumed (`CryptoOk`
  carries none): a digest in a register is truncated to a word, so distinct data collide there, and that no
  one finds a second word with the hash of a given one is no part of the statement — a unit that installs only
  what hashes to a fused digest (the microcode unit) carries a collision as a possible event, excluded only
  by a declared probabilistic bound, never by `CryptoOk`. A keyed operation
  (`mac`, `crypto`, `wrap`) takes time and leaves a footprint independent of the value of its key (the
  hardware's durations see no key). The key store is
  volatile, so every key, the attestation key of a measurement unit included, is fresh at every start; that a
  verifier learns the attestation key of each start (as a TPM certifies a fresh attestation key under its
  persistent endorsement key, which no program reaches and which certifies only keys) is assumed of the
  platform that declares such a unit. A crash closes every channel to the outside, so a peer begins a new
  session with the restarted program (the protocol legs walk each start anew). A microcode update a unit installs during
  a run changes no row: the
  selected rows hold of the hardware before and after every update. The source that answers a declared random question
  (an entropy device
  of the catalogue or the host's random service, under the host contract) is fresh only under row 17
  (`Hw.freshRandom` on A and B, the actual field `Os.freshRandom` on S, tied to the selected contract
  one-sidedly by `OsOk.freshRandom`: selection forces the field, the field may be set without
  selection): under the field it draws each answer anew, independent
  of every earlier draw and of everything the outside chooses, answers each ask at most once (no second
  answer to an ask arrives; on S the ask is the call step itself, clause `OnceS`), and a blind
  adversary's decisions do not depend on the draw's value (`BlindF`/`PickMatch` compare picks without
  random payloads, the view nulls them). The weights the text declares
  for the question are the semantics of the `random` question, not of the device or the host: the draw
  replaces the answer's payload with a fresh draw at those weights only under the row (`expOfF` on A,
  `probBF` on B, `probSF` on S). Every accepted text that declares a random question or a guessing bound
  selects row 17 (`GabbroGoal`), so the probabilistic legs (bounds on ending, on expected steps and on
  guessing, over A, B and S) rest on the selected row there, as noninterference rests on the host keeping
  answers to itself; without the row they quantify over every valid adversary's payloads, replaying and
  correlated ones included (the bounds on ending, expected steps and privacy, which need no fresh source,
  hold over those histories on A, B and S alike).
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
  /-- The loader of the model: from a code and a boot input to a start state with its entry
      controls, or failure. `GabbroGoal` judges this field (`LoaderOkFreeCtl`): the canonical
      loader delivers every declared start unchanged with the free entry controls. -/
  loadFree : Code → (Ctx → Domain) → Option (Nat × Nat) → (Loc → Nat) →
    Option (State × (Ctx → Ctl)) := Gabbro.Core.Ref.canonicalLoaderFreeCtl

end Gabbro.Core.Goal
