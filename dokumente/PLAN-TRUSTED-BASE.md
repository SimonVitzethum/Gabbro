# The trusted base and its legs

What a reader must trust for the guarantees of the language, the rules it keeps, and the table of its legs over A and
over B. The honest limits are PERFECT-MODEL §7.1, the legs in full §8.6, the order of the work §8.

## 1. Architecture

```
 Text of the language ──`lower` (the model)──▶     code of the shared instruction set (Instr)
        │                                              │                         │
        │ checker: `accepted p` gives `Local p`        ▼                         ▼
        ▼                                   Base A: executes the code     Base B: executes the code
 accepted programs ─────── goal ─────────▶  operationally on Ref.State   as event graphs (Thread)
                                            every run keeps A's legs     every execution keeps B's legs
                                                    │
                                                    ▼
                                    I: the runs of A in which every unit runs whole
```

- **The language runs on A and B.** Every form is elaborated into code of `Instr`. A gives every
  instruction one operational meaning on `Ref.State` (`Code`); B gives the same code an independent
  meaning as event graphs (`Axiomatic/Thread`). The model supplies the elaboration, the declarations, the
  hardware rows and the predicate the checker decides; it chooses no step, reports nothing and projects nothing.
- **A and B catch the errors of the model and the checker.** Nothing is guarded: an unsafe instruction
  executes and violates a guarantee. The goal (`Goal.GabbroGoal`) claims every guarantee of A for every run
  and every guarantee of B for every execution of every accepted program, so a checker rule that admits an
  unsafe program, or a translation of a form that drops a check, makes the goal unprovable.
- **Two different machines.** A is sequentially consistent and operational; B is axiomatic and admits weak
  reads (coherent reads from real writes). They share only `Event` and the syntax of `Instr`.
- **libAB around them.** Devices (IOMMU, DMA, accelerator and ray-tracing cores, interrupt controllers,
  timers) are not in A or B: they are programs of `Instr` in `Core/Katalog/Rows/LibAB`, run as contexts, with their
  tables as cells; a hardware row names a device's program. libAB is untrusted and proved.
- **The outside is free in both.** The premises are the hardware rows and, of a hosted program, the contract of its
  OS, whose fairness and answers the progress legs use.
- **At M12 the base is pinned by hash and stays unchanged.**

## 2. Rules of the base

- Location `core/Core/Trusted/` (definitions, statements, doc comments); proofs only in `core/Core/Trusted/Proofs/`.
  It imports nothing but itself and Mathlib/Init; the guard's `trustedBaseModules` lists every counted module.
- Size and content: the limit of the guard `trustedBaseLimit`, doc comments included; a doc
  comment for every declaration; no tactics, `decide`, meta definitions or computed tables in base files;
  every module under `core/Core/Trusted/` outside `Proofs/` stands in exactly one trusted list (tier 1 or
  tier 3) and lies in the import closure of `Goal.Statement`; modules a later step brings into the goal
  wait in `core/Core/Staged/` and are trusted only once moved there.
- **Axioms are ZFC only:** no `axiom` declaration; `#print axioms` shows `propext`, `Classical.choice`,
  `Quot.sound`.
- **Not vacuous:** every guarantee of A and B is refutable by a run that violates exactly it, one non-trivial run
  satisfies all (`NonVacuous`), and every event kind of B occurs in a consistent run.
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
| use of keys: a number once with a key, a key for its purpose, no given key under a number, a revealed cell holds the value of its function (PERFECT-MODEL §8.9) | `keyHygienicAt` | `CryptoHygiene` |
| erasure | `erasure` | `erasure` |
| budgets | `budgetsMet` | `budgetsMet` |
| order obligations | `required` | `required` |
| crash consistency | `crashConsistent`: the declared recovery invariant holds of the durable contents at every crash; a crash may come at any point | `crashConsistent`: every durable contents a crash may fall back to (the may-/must-persist images of the execution) satisfies the declared recovery invariant |
| faithful events | `faithful`: an access event belongs to the acting context; a read returns what its named write wrote, or the current word | `rfShape` in `WellFormed`: reads-from names a write to the same address that does not happen after the read |
| declared releases | `ReleasesDeclared`: a send marked as a release goes on a channel the program declares for its context | `Execution.ReleasesDeclared` |
| noninterference at every observer level, timed | `NoninterferentAt` over the runs of A read as executions: the observer sees sends, questions, every change of a cell it can read and every handle passed to it, each with its domain's time; only declared releases are not seen | `NoninterferentAt` over the executions of B |
| time isolation | an isolated domain's clock is its own elapsed time (`Exec.clock`, `Ref.ClockPrefix`); durations come from the domain's timing cell, which the hardware row partitions | `Axiomatic.ClockPrefix`: equal prefixes of an isolated domain have equal clocks |
| typed memory | `memorySafe`: every access goes to a slot of the cell's layout with its type and width | `Typed`: the same against the layout the allocation event carries |
| clauses | `clausesHold`: the clause, evaluated in the state at the `clause` instruction | `ClausesKept`: the clause event of `assert`, evaluated from registers |
| bounds | `budgetsMet` (time) and `boundsMet` (live words of a domain after every step, frames included; hold time of every lock), measured from the state | `budgetsMet`; `MemoryWithin` (live words of a domain at every event); `HoldWithin` (hold time) |
| progress | on every fair infinite run (`FairRun`, strong fairness; a run may wait at any step) every started context that has not ended advances again: a synchronising step (lock, join, spawn, end, send, ask, passing a handle) or waiting for the outside, directly for an answer or through a chain of locks and joins (`Waiting`; a cycle is a deadlock), unless the outside crashes; spinning on memory is no progress | `ProgressesB`: an execution in which a context acted and has not ended extends without a crash to one in which it acts again |

These legs are the one basis of `GabbroGoal`: every other property the language promises is a theorem read off them
(PERFECT-MODEL §7).

## 4. Limits of the legs

- Noninterference is about what an observer can see in some run, with time; it does not bound a probability. Probability
  has its own statement (`ProbGuarantees`).
- No adversary has a cost: a row such as `hard.unforgeable(f)` is a statement about a function, not about the effort to
  break it.
- A leg that needs a duration needs the duration rows of its processor; without them the bound is stated in steps.
