# Plan: the trusted base and its legs

This plan holds the architecture of everything a reader must trust for the guarantees of the language and the
order in which it is built. `PERFECT-MODEL.md` §7 states the honest limits, §8.4 the legs.

## 1. Architecture

```
 Text of the language ──elaboration (the model)──▶ code of the shared instruction set (Instr)
        │                                              │                         │
        │ checker: a relation defined by rules         ▼                         ▼
        ▼                                   Base A: executes the code     Base B: executes the code
 accepted programs ─────── goal ─────────▶  operationally on Ref.State   as event graphs (Thread)
                                            every run keeps A's legs     every execution keeps B's legs
                                                    │
                                                    ▼
                                    I: the ideal run, built from A's runs by the generic construction
```

- **The language runs on A and B.** Every form is elaborated into code of `Instr`. A gives every
  instruction one operational meaning on `Ref.State` (`Code`); B gives the same code an independent
  meaning as event graphs (`Axiomatic/Thread`). The model supplies the elaboration, the declarations, the
  hardware rows and the checker; it chooses no step, reports nothing and projects nothing.
- **A and B catch the errors of the model and the checker.** Nothing is guarded: an unsafe instruction
  executes and violates a guarantee. The goal (`Goal.GabbroGoal`) claims every guarantee of A for every run
  and every guarantee of B for every execution of every accepted program, so a checker rule that admits an
  unsafe program, or an elaboration that drops a check, makes the goal unprovable.
- **Two different machines.** A is sequentially consistent and operational; B is axiomatic and admits weak
  reads (coherent reads from real writes). They share only `Event` and the syntax of `Instr`.
- **libAB around them.** Devices (IOMMU, DMA, accelerator and ray-tracing cores, interrupt controllers,
  timers) are not in A or B: they are programs of `Instr` in `Core/Katalog/Rows/LibAB`, run as contexts, with their
  tables as cells; a hardware row names a device's program. libAB is untrusted and proved.
- **The outside is free in both**, and the hardware rows (with host fairness for progress) are the only
  premises.
- **After they are finished, the base is pinned by hash and stays unchanged.**

## 2. Rules of the base

- Location `core/Core/Trusted/` (definitions, statements, doc comments); proofs only in `core/Core/Trusted/Proofs/`.
  It imports nothing but itself and Mathlib/Init; the guard's `trustedBaseModules` lists every counted module.
- Size and content: the limit of PERFECT-MODEL §7 (guard `trustedBaseLimit`), doc comments included; a doc
  comment for every declaration; no tactics, `decide`, meta definitions or computed tables in base files;
  every module under `core/Core/Trusted/` outside `Proofs/` stands in exactly one trusted list (tier 1 or
  tier 3) and lies in the import closure of `Goal.Statement`; modules a later step brings into the goal
  wait in `core/Core/Staged/` and are trusted only once moved there.
- **Axioms are ZFC only:** no `axiom` declaration; `#print axioms` shows `propext`, `Classical.choice`,
  `Quot.sound`. The guarantees of B are definitions over natural numbers, finite lists and relations.
- **Not vacuous:** every guarantee of A and B is refutable by a run that violates exactly it, one non-trivial run
  satisfies all, and every event kind of B occurs in a consistent run.
- **Statements are about the path taken.** A run guarantee is stated over the reference run that exactly this
  run emits (`ReachesBy`, `emitted`), never over "some run reaching the same state".

## 3. Guarantees of A and B

Every leg is one guarantee of A and one of B. A leg missing on one side is open work, not an accepted difference.

| Leg | A (`stepGuarantees` / `RunGuarantees`) | B (`Consistent`) |
|---|---|---|
| spatial and temporal memory safety | `memorySafe` | `spatial`, `temporal` |
| disjoint allocations | `memorySafe` (its `alloc` clause) | `disjoint` |
| race freedom | `raceFree` | `raceFree` |
| no stale check (TOCTOU) | `toctouFree` | `current` |
| no leak | `leakFree` | `noLeak` |
| confinement | `confinement` | `confined` |
| rights only shrink | `rightsOnlyShrink` | `rightsShrink` |
| lock discipline | `lockDiscipline` | `lockDiscipline`, `lockExclusive` |
| answer provenance | `askProvenance` | `askProvenance` |
| constant-time comparison | `constTime` | `constTime` |
| no downward flow | `noDownFlow` | `noDownFlow` |
| cryptographic hygiene | `cryptoHygienic` | `cryptoHygiene` |
| erasure | `erasure` | `erasure` |
| budgets | `budgetsMet` | `budgetsMet` |
| order obligations | `required` | `required` |
| crash consistency | `crashConsistent`: the declared recovery invariant holds of the durable contents at every crash; a crash may come at any point | `crashConsistent`: every durable contents a crash may fall back to (the may-/must-persist images of the execution) satisfies the declared recovery invariant |
| faithful events | `faithful`: an access event belongs to the acting context; a read returns what its named write wrote, or the current word | `rfShape` in `WellFormed`: reads-from names a write to the same address that does not happen after the read |
| declared releases | `ReleasesDeclared`: a send marked as a release goes on a channel the program declares for its context | `Execution.ReleasesDeclared` |
| noninterference at every observer level, timed | `NoninterferentAt` over the runs of A read as executions: the observer sees sends, questions, every change of a cell it can read and every handle passed to it, each with its domain's time; only declared releases are not seen | `NoninterferentAt` over the executions of B |
| time isolation | an isolated domain's clock is its own elapsed time (`Exec.clock`); durations come from the domain's timing cell, which the hardware row partitions; timing towards an observer is part of noninterference | the clock is free in B (it carries no isolation); timing towards an observer is part of noninterference |
| typed memory | `memorySafe`: every access goes to a slot of the cell's layout with its type and width | `Typed`: the same against the layout the allocation event carries |
| declared clauses | `clausesHold`: the base evaluates the declared clause in the state at the `clause` instruction | `ClausesKept`: the clause event of `assert`, evaluated from registers |
| bounds | `budgetsMet` (time) and `boundsMet` (live words of a domain after every step, frames included; hold time of every lock), measured from the state | `budgetsMet`; `MemoryWithin` (live words of a domain at every event); `HoldWithin` (hold time) |
| progress | on every fair infinite run (`FairRun`, strong fairness; a run may wait at any step) every started context that has not ended advances again: a synchronising step (lock, join, spawn, end, send, ask, passing a handle) or waiting for the outside, directly for an answer or through a chain of locks and joins (`Waiting`; a cycle is a deadlock), unless the outside crashes; spinning on memory is no progress | `ProgressesB`: an execution in which a context acted and has not ended extends without a crash to one in which it acts again |

These legs are the ONE basis of every goal theorem (PERFECT-MODEL §8.4): the properties of the model are their
readings over the abstraction, and the completeness theorem `MeldungVollstaendigAussage` shows that nothing in the
machine changes what a leg speaks about without a reference step.

## 4. Work, in order

Each step is done when the named theorems build on `dev`, `#print axioms` of each shows only the three standard
axioms, and the guard (layout, standalone imports, pins) is green.

1. **Base A.** An abstract CPU with 25 step kinds, the per-step guarantees above, `Reach`,
   `RunGuarantees`, one refutation and one independence theorem per guarantee. A new allocation
   zeroes its words; `Correct` is stated over the path taken and includes race freedom, budgets and progress
   without stuck states; a question is asked once.
2. **Base B.** 25 event kinds, 20 guarantees in `Consistent`, `guaranteesIndependent`, `everyEventOccurs`,
   `nonVacuousB`. The nonce guarantee is value-based, a join needs an ended context, a revoke
   ends the life of its cell.
3. **Generic building blocks.** Order obligations (`mark` of a point, `require` of a marked point; in B
   the mark is handed to the requirement), durability and crash (A tracks unpersisted writes per context; in B
   every event is handed to a later crash), and the hand-over of a handle to another context (in A and B the grant is
   ordered before every later step of the receiver). B has 19 independent guarantees (mutual exclusion included), A 15 step guarantees; each is
   refuted by a run that breaks only it. Barriers, device phases, declared jumps, suspension, erase-before-reuse
   and unmap-before-reuse are mapped onto order obligations by the abstraction.
4. **The ideal run `I` in the trusted base.** (`Trusted/Ideal`): stated over any machine (steps, the context of each
   step, visible steps, the words a step touches). A unit of a context is a visible step with the hidden steps up to
   the next visible one, so the machine cannot choose its units. `RefinesIdeal` demands of every run that a hidden step
   and a step of somebody else on one word have a visible step or the end of the hidden step's context between them.
   Proved: such a run is, up to exchanging neighbours that touch no common word, one with every unit in one piece; a
   one-step machine refines it, and so does any alternation of contexts on registers and timing cells over A and B; a
   machine with a race (a value read between a visible step and the silent write after it) does not.
5. **Differences of A and B.** Each by the stronger variant: a lock is acquired only when free (B
   states mutual exclusion); an effect cites only an answer its own context received; erasure covers whole
   cells and counts the creation of a cell as its zeroing in both; only freed memory is reused and a free is
   handed to the reuse in B (quarantined or revoked memory is never reused); a spawned context starts in the
   domain its spawn names in B. Further differences show up as unprovable legs of the machine.
6. **Nothing reported, the outside free, hardware the only premise.** `Decl` holds every
   declaration a leg reads; `clause` names only its point and the base evaluates it; memory limits are
   measured from the state; `Faithful` in A and `ReadsFromReal` in B (both guarantees, not shape
   conditions); crash consistency is the declared recovery invariant at any crash; every guarantee is
   stated for exactly the accepted programs; the goal `GabbroGoal` is the one statement over them, with the
   selected rows and fairness as its only premises.
7. **The language on A and B.** The shared instruction set `Instr`, its meaning in A (`Code`) and in
   B (`Axiomatic/Thread`, `ExecutionOf` with the runtime axioms), the goal `GabbroGoal` over `CodeModel`,
   and `cstep_faithful`.
8. **Nothing else changes state.** The package guard refuses a declaration naming a state or a step
   outside `Core/Trusted` and libAB.
9. **Devices and the rest of the base.** The libAB catalogue of every device the plans need
   (`LibAB/Devices`, structural profiles proved from the code), labels that follow the data into sends,
   hold-time limits, B's memory limits (`MemoryWithin`, refutable), a crash restarting every context in B,
   and the guard on the shape of a goal theorem.
10. **B admits every run of A.** `aRunsAreBExecutions` (`Proofs/AB`): every run of A that keeps A's
   guarantees, crashes included, read event by event, is an execution of B of the same code under the same
   hardware choice (well-formed reading, B's runtime with durable reads, every context's thread restarting at
   every crash, spawn before every event, outside parties as B allows).
11. **The goal without loopholes.** The checker and the elaboration are computed (`accepts : String →
   Bool`, and the guard refuses a goal theorem over a model that uses a noncomputable or replaced Core
   definition); noninterference at every observer level over the runs of A and the executions of B
   (`Axiomatic/Secrecy`, refutable and satisfiable); progress on every fair infinite run of A
   (`Fair`: strong fairness of hardware and host as a property of the run, fair runs exist from every state,
   and the leg implies progress as a possibility); `NonVacuous` asks for refused programs that break
   noninterference and progress.
   Then: releases are declared in the text and checked in A and B; the observer sees time and every change
   of a cell it can read and every handle passed to it; progress in A means advancing (visible, or waiting
   for an answer), a run may wait anywhere so a deadlock is not hidden by a crash; progress in B as
   extension without a crash; `NonVacuous` asks for a refused program per non-structural leg (A, B,
   noninterference over A and over B, refinement, progress in A and in B). Not closable without `M₀`:
   that the legs hold together for a non-trivial checker (that is `GabbroGoal M₀` itself) and how much the
   checker accepts (completeness against the rules of `M₀`; exact completeness against the semantic legs is
   impossible for a computed checker, since noninterference and progress are undecidable). Limits of the
   statement: noninterference is possibilistic (no probabilities in A and B) and time is the domain's own
   elapsed time, not a global clock.
12. **No chosen catalogue, typed memory in B, shaped outside writes.** The goal is `GabbroGoal M`
   over the one catalogue of the trusted base (`catalogue`: confinement of an outside party, an isolated
   clock, a private timing cell; selected by `declare confined/isolated/partitioned`), so no goal theorem
   chooses its own hardware assumptions; the allocation event of B carries the layout and B checks typed
   memory (`Typed`); a confined outside party writes, in A and in B, only inside a cell it holds and to a
   slot of its layout, so a program may hand writable memory to a confined party, while an unconfined one
   breaks memory safety and needs a row that confines it.
13. **Plan guarantees, wave 1.** Sequential consistency of programs without atomics (B29: every
   execution of B is a run of A, context by context, `Axiomatic/Behaviour`); the same behaviour on every
   hardware choice of the same confinement and hash for a program that reads no clock (B28); determinism of a
   program that declares it (B35, over A and B); the program's own domains as observers of noninterference at
   their declared level (B18, B41: what a domain reads and the clock it sees). Open in later waves: timing that
   depends on addresses and speculative execution (B16, B17), faults and hammering (B32, B44), probabilities
   (B11), waiting bounds with a fair lock (B13), availability (B25), and the guarantees bound to forms (B8 and
   B21 per function, B9, B10, B14, B20, B30, B34, B37, B38, B39, B40).
14. **Plan guarantees, wave 2.** Timing follows addresses (an instruction changes its domain's timing
   cell by what it is and the address it accesses), and the hardware speculates (`Transient`, step `spec`
   of A: at any point it may run code of a context transiently, from any address, with the context's
   registers and the current memory, changing only the timing cell; a fence stops it). Constant time and
   speculation safety (B16, B17) are thereby part of the timed noninterference leg: a secret that reaches an
   address, even transiently, shows in the time of a later observation unless a fence or a private timing
   cell stops it. `cstep_time_isolated` covers transient execution.
15. **Plan guarantees, wave 3: faults of the memory.** (B32, B44): the hardware may change a word and
   its durable contents by itself (`Hw.faults`; step `fault` of A, event `fault` of B, ordered in program
   order of context `0` like a crash belongs to every context), and only the row for reliable memory
   (`declare reliable`: a named defence such as error correction or refresh against row hammering) excludes
   it. In B a fault is an update that is durable at once, which reads may see; noninterference counts it as
   an input. Every leg therefore holds on hardware with faults or only under the named row; the
   `protected(detect | correct)` forms that tolerate faults come with `M₀`. `aRunsAreBExecutions` carries
   faults.
16. **Plan guarantees, wave 4: probability.** (B11, B40): machine A as a decision process
   (`Runs/Prob`). An adversary, an arbitrary function of the history, picks every step, so the scheduler and
   every answer of the outside stay adversarial; only the answers to declared random questions
   (`declare random Q W0 W1 …`, or `declare uniform Q N` for a uniform value below `N`) are drawn with their weights, independently. Probabilities and expectations
   are finite sums over the rationals for the first `n` steps. Under every valid adversary: every declared
   bound on ending holds (`declare ends C N P R`), every context declared to end ends almost surely
   (`declare terminates C`), every declared bound on the expected number of steps holds
   (`declare expected C B`), and every declared private source is differentially private
   (`declare privacy Q P R`: changing one answer to `Q` changes the probability of any set of sent messages
   by at most `P/R`) against every adversary that decides from its view (`Adversary.Blind`: which context
   acts and the outside's own steps, never the program's data or a private or random answer, and every
   message sent), and no such adversary that lets at most `K` answers arrive guesses the first answer to a
   random question with probability above `P/R` (`declare guess Q P R K`, the information-theoretic security
   form of cryptography). Refutable and satisfiable (`ProbRefutable`). Reductions to hardness rows need a
   cost model of adversaries (arbitrary functions have no cost), which the base does not have. The same legs hold over B
   (`Axiomatic/ProbB`): a run of B is a chain of executions, each one event longer; the adversary picks the
   next execution (scheduling, weak reads, answers) and only answers to random questions are drawn; both
   machines share the decision process `Runs/Draws`.
17. **Plan guarantees, wave 5: protocols.** (B34): a channel declares a protocol
   (`declare protocol CH S Q T …`, transitions from state `0` over the question of a message); the
   messages each context sends on the channel walk it, in A over the run and in B in program order
   (`ProtocolsKept`). Messages carry no type beyond their question, so a protocol orders kinds of
   messages, not their contents.
18. **Plan guarantees, wave 6: fair locks.** (B13): a lock is a ticket lock. A context that reaches
   `lock` first draws the lock's next ticket (step `lockWait` of A, event `lockWait` of B); it takes the lock
   only when the lock is free and its ticket is served; a crash voids every ticket. In B the waits for one
   lock are ordered by a hand-over and the runtime axiom `lockFifo` says that no later waiter takes the lock
   first; `aRunsAreBExecutions` proves both for the reading (`Runtime/Tickets`, `Runtime/Fifo`). With the
   progress leg this is starvation freedom: a waiter is overtaken by nobody who came later.
19. **Plan guarantees, wave 7: availability.** (B25): a domain declares a share (`declare share D N`).
   On every infinite run of A on which hardware and host are fair with a bound `K` (a context enabled for
   `K` steps acts within them), a started context of a domain with share `N` that has not ended advances
   within `N·K` steps unless the outside crashes (`SharesKept`); in B every execution in which such a
   context acted extends without a crash by at most `N` events to one in which it acts again
   (`SharesKeptB`).
20. **Plan guarantees, wave 8: sequential consistency with atomics.** (B29): B orders the sequentially
   consistent accesses in one order that extends happens-before, in which a sequentially consistent read
   sees the latest sequentially consistent write of its word that no crash lies after, or a write that does
   not happen before it (runtime axiom `scOrder`, C11 §29.3; the reading satisfies it in the order of its
   events). The leg: every context that is no outside party behaves, in a program whose atomics are all
   sequentially consistent and that has no fence, in B as in A in every execution without memory writes of the
   outside. Relaxed writes of an outside party
   (a device writing by DMA) may be seen in different orders by different contexts on hardware that is not
   multi-copy atomic, so no language can claim sequential consistency for them.
21. **The outside sends what it likes.** An outside party may send any message to any running context
   at any time, asked or not (A's outside step `recv` and B's runtime have no condition on questions).
   Answer provenance is the program's duty: an effect cites as its authority only an answer to a question
   the program asked (in A the question is among those asked; in B an ask happens before the answer), and
   every question is asked once. Waiting for the outside covers every question. The outside also shares timing state: it may set
   the state of every timing cell it shares at any time (`Hw.outsideTouches`, step `noise` of A: other
   software on the same core or cache); only the row `partitioned` keeps a domain's cell from it.
22. **Devices in the trusted base.** The programs of the 24 libAB devices are part of the trusted base
   (`Trusted/Platform`). A program declares the devices it relies on (`declare device KIND C P …`,
   `declare devicebase B`), and the trusted base places each device program from the device base on, moves
   its jumps, and lets context `C` run it (`withDevices`); the code of the goal is the model's elaboration
   with these devices, so the model cannot change or drop a device. The device program says what
   the working device does, not what the real one is trusted for: the environment may take a declared device
   over at any time (`busSide`), and only its confinement (row `confined`) is assumed; the properties of every
   device program stay theorems in libAB.
23. **Two programs together.** Two accepted programs run together, each on its own machine A, linked
   by wires that carry sends on a channel of one as messages of a question of the other (`Runs/Compose`). A
   wire is authentic: the outside sends no message on a wired question, everything else stays free. Each
   link carries one session that both programs declare (`declare session CH Q SIDE S D Q' T …`), the first
   as side 0 and the second as side 1. The leg: until a wired message is lost (its receiver has not started
   or has ended) or a program crashes, the messages over every link walk its session; and on fair runs
   without loss or crash the two programs never wait for each other for ever. Waiting on the outside or on
   a partner that waits on the outside stays allowed.
24. **Reach of components and masked faults.** (B42, the machine part of B32): a context may declare
   its reach (`declare sends C CH …`, `declare asks C Q …`); in A and in B it then sends only on those
   channels, asks only those questions, passes no handle to an outside party and starts only contexts whose
   declared reach lies within its own, so a dependency run in such a context reaches nothing beyond it. A
   program may declare `declare faults K [P]`: every execution with at most `K` faults of the memory has a
   fault-free execution in which every context received and sent at least the same, in the same order, up to
   its first mark `P` (the detection; without `P` faults are corrected). The end state of parallel blocks
   (B35) and attestation of the image (B37) need the forms and the image and come with `M₀` and the compiler.
25. **Timing as real hardware has it.** The duration of an instruction may depend on its address and
   the values of its registers, and the timing state on address, branch outcome, memory address and the
   registers before and after (dividers, predictors, store forwarding, value-following prefetch). Rows
   `bounded N` (worst-case duration, needed for budgets and hold limits), `dataindependent` and `compare N`
   (selected by `declare consttime N`; without it no comparison duration is claimed). An observer sees
   every event at a time shaped by all earlier events unless its domain is time-partitioned; a clock that
   is not time-partitioned shows a function of the program's timeline the hardware chooses; noninterference
   over A also compares the shared timing cells as co-resident software probes them, with the outside's
   changes to them as inputs.
26. **Findings for the goal.** (a) registers and execution units may fail
   (`Hw.cpuFaults`, step `glitch` of A changing a number and a handle, a silent rule of B threads, row
   `reliablecompute`); (b) labels, clearances, levels and channels are sets of compartments (`Flows`,
   `joinLabel`), so incomparable parties and distinct endpoints exist; (c) noninterference in probability
   over A for every pair of valid adversaries that decide from the observer's view and differ only in
   secret payloads; validity and blindness of adversaries are judged on the histories they reach, which
   made the privacy and guessing legs non-degenerate; (d) composition of any number of programs with no
   cycle of waits; (e) declarations stand in the header of the text.
27. **Decided ahead of time.** Every property the language promises is decided by the checker before the
   program runs: probabilistic bounds are properties of the program, holding whatever the scheduler and
   the outside do, and no adversary can stop the machine (a crash comes only from the hardware or the host,
   `Hw.crashes`, row `nocrash`). A run-time check exists only where the program text writes one or where a
   value comes from the outside or is otherwise unknown ahead of time (an answer, a word an outside party
   wrote, a measured duration); the elaboration of `M₀` and the compiler insert no other check, and a
   property the checker cannot decide ahead of time is refused, not checked at run time.
28. **Devices complete, configured right, DMA for every program.** Besides the devices of the plans,
   the trusted base holds the standard device classes (real-time clock, watchdog, GPIO, I2C, SPI, USB
   xHCI, SATA AHCI, SD/MMC, virtio block and net, CAN, audio, display scan-out, sensors) and architecture
   rows for Arm (SMMUv3, GIC and ITS, generic timer, PSCI, SCMI, RME, MPAM, PMU, debug), RISC-V (IOMMU,
   PLIC, APLIC, IMSIC, ACLINT, SBI, PMP/ePMP, WorldGuard, Zkr, HPM) and x86 (VT-d, AMD-Vi, IOAPIC, local
   APIC, HPET, ACPI PM, RDRAND, TDX/SEV-SNP). A device without a row stays an outside party, confined by
   its IOMMU row. Misconfigured constants of a standard device are corrected before the device is placed
   (`DeviceParams.normalize`); the elaboration of `M₀` and the compiler correct every further
   misconfiguration of a standard device they can decide (register order, queue sizes, alignment) instead
   of refusing the program, and refuse only what no correction can repair. DMA needs no kernel: any
   program may declare a DMA engine and lend it the cells to copy (`share`); the engine keeps authority and
   uses only the handles it is given (`dmaProgram_keepsAuthority`, its profile), so it reaches no other
   cell. A program under a host uses a device of the host the same way through the host's IOMMU row.
   Mapping a DMA region through system calls of the host is program logic: the program allocates the
   buffer, asks the host (a question, a send), shares the cell with the device as an outside party, and
   takes the answer; the language guarantees only that nothing but the shared cells is reachable, that
   the cell's label flows to the party's clearance, and that every answer is checked where it is used.
   The host may also provide memory itself: an outside party allocates a fresh cell and grants it to a
   context of the program or shares it with one (a mapped region, a window of device registers), in A and
   in B; the cell lies in the outside party's domain, so the checker keeps outside parties out of domains
   with a memory limit.
   Composition is as strong as each program: every program is proved safe against an arbitrary outside, so
   every leg of each program holds whatever its partners do; the system leg adds what needs the partners,
   sessions kept and no cycle of waits. Sequential consistency is claimed without writes of outside parties
   unless the program selects the row for multi-copy-atomic hardware (Arm v8, RISC-V, x86 are), whose axiom
   in B orders the sequentially consistent accesses and the outside writes in one order.
   A crash restarts every context that had started, an over-approximation of a reboot: every guarantee
   then holds for more runs, not fewer.
29. **Every leg on A and on B.** The goal states every leg twice, once over A and once over B, so that an
   error of either machine shows against the other; a leg on one side only is a finding. The safety
   legs pair up (memory safety with spatial, temporal, disjoint and typed memory; TOCTOU with `Current`;
   leak freedom with `NoLeak`; confinement with `Confined`, `SharesConfined` and `SpawnsConfined`; no downward
   flow with `StoresWithinLabel`; answer provenance with `AskOnce`; lock discipline with `LockExclusive`;
   bounds with `MemoryWithin` and `HoldWithin`; faithful events with `ReadsFromReal`). Over B: noninterference
   in probability (`ProbNoninterferentB`, adversaries that pick the next execution and see of the program
   only which context acts), the ideal run (`IdealB`: a state is the events so far, a step the next event of
   an execution, visible as in A), portability on hardware of the same multi-copy atomicity, composition
   (`ComposeB`: the executions of the programs tied by a delivery of linked sends, each end's view of a link
   walks its session, and no group of contexts waiting on each other's programs is stuck), effects from
   their sites (`Sites`: the controls a context comes to in an execution); over A: masked faults;
   `NonVacuous` asks for refused programs against the ideal run and determinism over B too. Each new leg of B
   is refuted (`LegsRefutableB`). Also: the timing cells in B (`Axiomatic/Timing`). Every instruction is followed by its
   tick, whose duration comes from the state its domain's timing cell has there, and by its touch, which
   changes that state; the outside touches the cells it shares, and a clock shows the wall clock of the ticks
   before it, or in a time-partitioned domain the time of the ticks charged to that domain, in A and in B (`Step.touch`, `Step.spec`, `Step.noise`).
   Noninterference over B compares the outside's touches and the states of the shared cells as a co-resident
   party with a clock probes them, as `SecureA` does. A transient run follows the code instruction by instruction in B as in A
   (`TransientB`), and where the hardware confines speculation its accesses reach only cells the context
   holds, created before and not ended since (`MayReach`). `NonVacuous` asks for every kind of event in an execution of B as for every
   kind of step in a run of A; portability over B needs only that the new hardware choice is not multi-copy
   atomic where the old one is not (every run of A is).
30. **Machine S and the compilation theorem.** S is the part of x86-64 the language compiles to
   (`Platform/S`): threads with the sixteen registers, a byte memory under x86-TSO, the instructions `mov`,
   `add`/`sub`/`and`/`or`/`xor`/`imul`, `div`, `cmp`, `jmp`/`jcc`, the locked `xchg`/`cmpxchg`, `mfence` and
   `syscall`; no devices (assumed emulated behind system calls). S covers x86-64 only; it serves fuzzing and is the target of the proved translation of every form x86-64 can run, on which the bootstrap rests (PERFECT-MODEL §8.7 items 6 and 7); it grows by the instructions those rules use, their encoding and the image format. The other targets are reached through their target tables and the image gate (B6/C9), not through an S of their own. S assumes only the hardware and the
   operating system's contract for system calls (`Os`). S is independent of A and B. It depends only on the
   instruction rules `M₀` defines with its syntax: for every syntax form, a minimal sequence of S
   instructions and the rule under which it runs without a check at run time (only data from outside is
   checked). The theorems of S follow from these rules alone, not from A, B or `GabbroGoal`: every program
   compiles to S and runs there one to one as the language means it, memory-safe, race-free and keeping
   every invariant, with a satisfiability lemma and a refuting program. S1 is the machine. The
   templates, the rules and the theorems come with `M₀`'s syntax (M₀.1–M₀.3).
31. **`M₀`.** Open. `M₀` is the one `CodeModel` of `core/`. A minimal language comes first (M₀.0a: every leg but
   `NonVacuous`; M₀.0b: one thin form per step kind, then `goal_satisfiable`), so that a leg no program can meet
   shows before the forms are many; its invariants and theorems are then extended form by form. The full
   language is built in five layers, each green before the next, and the goal is proved for it as a whole:
   - *M₀.1 Syntax.* The abstract syntax of every form of `Ast/Inventory` (about 400 entries: existing,
     planned, low-level, further) as one inductive family, read by the grammar of `Text`, with a small source
     semantics; the declarations stay the header the trusted base reads.
   - *M₀.2 Elaboration.* Every form becomes a fragment of `Instr` with an interface: the registers it reads
     and writes, the handles it holds before and after, the reference steps it may emit, and the points it
     marks. Fragments compose by placement and jump moving (as `link` does for devices); no form inserts a
     run-time check (item 27). One pinned theorem says that `lower` preserves the source meaning of every
     form (PERFECT-MODEL §8.7). Standard devices are configured by the elaboration, which corrects what it
     can decide (item 28).
   - *M₀.3 Checker.* A computed function of the text: typing with labels as compartments, ownership and
     authority of handles, lock ranks and hold limits, the clause calculus deciding every declared clause,
     the static bounds (time with `bounded`, memory per start, probabilities ahead of time), the reach of
     contexts and the sessions of links. It decides or refuses.
   - *M₀.4 Preservation.* One invariant of the reference state and the controls of an accepted program
     (typing of every register and cell, ownership, labels, lock ranks, open waits), shown to hold at the
     start and to be kept by every step of A: by every instruction of every elaborated fragment, by every
     outside step, crash and fault the hardware choice admits, by transient execution and noise. Every
     per-step guarantee of `RunGuarantees` follows from it. The legs of B follow from an invariant over the
     executions of B themselves, kept by every event in happens-before order: `aRunsAreBExecutions` says that
     every run of A is an execution of B, and B has further executions, so no leg of B follows from it.
   - *M₀.5 The relational and liveness legs.* Noninterference (A with co-resident probes, B, and in
     probability) by an unwinding relation built from the label typing; refinement of the ideal run from
     the private stretches of the fragments; progress and progress in B from lock ranks, the absence of
     cycles of waits and the fairness of the run; sequential consistency, portability and determinism from
     the race freedom the typing gives; the probabilistic legs from the static analysis; composition from
     the session typing; reach, masked faults and shares from their checks.
   - *Non-degeneracy.* One accepted program that reaches every reference step kind, and for every
     non-structural leg one refused program that breaks it, both written in the syntax of M₀.1.
   - *M₀ wholly under the goal.* The goal speaks about the reference steps of the code, so a form that
     hid its effect inside a cell (an arena or a table reusing slots of one cell, a lock or a channel built
     from plain memory, a scheduler in code) would keep every leg and still betray the programmer: a
     slot-reuse use-after-free is exactly this. Two rules close it. (1) Every concept with a lifetime, an
     authority or a synchronisation is an instruction of the trusted base with its own reference step
     (allocation, free, grant, share, lock, send, spawn, clock, crypto, release); M₀ never emulates one in
     plain memory, and every object with its own lifetime (an arena slot, a table entry, a region) is a
     cell of its own with its own generation. (2) The trusted base reads the
     skeleton of the lifetime, authority and synchronisation forms only: which of them occur and where (as it
     reads the header), with the class of reference step each stands for, and the goal has the leg that every
     execution of such a form emits a step of its class and every step of these classes comes from such a form
     (`Runs/Forms`, `EffectsFaithful`, `CodeModel.siteOf`, and over B `Axiomatic/Sites`, `EffectsFaithfulB`).
     Every other form and the whole translation stay outside the trusted base (PERFECT-MODEL §8.7), carried by
     the preservation theorem; a form that hides an effect breaks a leg instead of the programmer's expectation.
   The order of this work, with the minimal language (M₀.0a, M₀.0b) before it and the open rows of the promise after it, is the table of PERFECT-MODEL §8. Work order inside: the core fragment that reaches every step kind first (it is needed for non-degeneracy), then
   the remaining forms one by one, each with its fragment, its checker rule and its case of M₀.4 and M₀.5;
   then the base and the goal are pinned by hash. Estimate: several months; the critical path is M₀.4.

## 5. Who writes what

The lead writes every design (the abstraction, every change of a base statement). Delegated agents prove fixed
statements and mechanical moves; each delivery's statement diff is read before it is merged. Agents build only
their changed modules and importers in one call; the integration build measures pins and registrations.
