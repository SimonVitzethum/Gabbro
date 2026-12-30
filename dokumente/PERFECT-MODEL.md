# PERFECT-MODEL — the one definition of Gabbro's goal theorem, its model and the way there

Status: **binding**. This file is the only place where the goal theorem, the model it speaks about and the steps to it
are defined. Every other document points here and holds no version of its own. It changes only by an explicit decision,
shown as a concrete diff before merge. Two sections stand in files of their own, binding alike: 8.8 in
[MODEL-PROGRAM-PROOFS.md](MODEL-PROGRAM-PROOFS.md) and 8.9 in [MODEL-CRYPTO.md](MODEL-CRYPTO.md).

The first part can be read and released by itself. Everything after it defines its words.

## The whole in one view

**The promise.**

> For every text `a` that denotes a program `E` which the checker accepts, and for every hardware, host OS and
> environment described by the catalogue rows `E` selects: **every run of the implementation is a run of the ideal
> meaning `I` of `E` with the same environment answers and the same effects in the same order, under the hardware
> and OS fairness of the selected rows no thread hangs whose next `I` step is enabled, and no secret leaks within
> the modelled effects (§7 names what they exclude).**

**Exactly four things are assumed** (§7). There is no fifth; every other limit is open work of the model.

| Assumption | What it holds |
|---|---|
| the program's logic | what the program does beyond the language: that its clauses say what its author wants, that a module it loads is genuine (`Genuine`) |
| the Lean kernel | that it accepts only proofs, on the axioms `propext`, `Classical.choice`, `Quot.sound` |
| the selected hardware rows | that the silicon behaves as the named rows say, those about functions of cryptography included (§2.4, §8.9) |
| the contract of the host OS | of a hosted program: what its calls do, that it schedules fairly, and that memory which is not shared is written and read by nobody outside the program, by whatever way (§7) |

**What is guaranteed.** Every line holds for every accepted program, over every run of machine A and over every
execution of machine B, each stated by itself, and over S for the images of the bootstrap. Column three names the legs.

| Guarantee | What it says | Leg | Defined in |
|---|---|---|---|
| Meaning | a run is the ideal run with the same answers and effects | `RefinesIdeal`, `EffectsFaithful(B)` | §2, §3.4, §3.6 |
| Memory safety | every access through a held handle to a live, large enough cell of the right type; nothing freed is used | `MemorySafe` | §2.2, §8.3 |
| Races | two conflicting accesses are ordered, with devices too | `RaceFree` | §2.2 |
| Contracts and invariants | no written clause is false where it is reached; invariants hold wherever they must, after a crash too | `InvariantsPreserved`, clause and recovery legs | §2.2, §3.2 |
| Stale answers | no effect rests on an answer that may have become false (TOCTOU) | `ToctouFree` | §2.2, §4 |
| Leaks | nothing is held when its holder has ended | `LeakFree` | §2.2 |
| Secrets | an observer learns nothing above its level, by value, time, address, speculation or probability, but the declared releases | `SecureA`, `Secure`, `S.Secure`, `ProbNoninterferent(B)` | §1, §2.1, §3.8 |
| Erasure | an ended secret leaves no trace in the machine | `Erasure` | §2.1 |
| Keys | a number once with a key, a key for its purpose, only values of named functions leave | `CryptoHygienic` | §8.9 |
| Isolation | domains keep memory, budgets and, where declared, time apart; components act only with granted authority | `BudgetsMet`, `TimeIsolation`, `gabbro_confined` | §2.1, §2.6 |
| Locks, deadlock, progress | ranks are kept, no cycle of waits; with fair hardware and host no thread hangs, and every context that its text does not declare endless ends | lock legs, `Progresses`, `ProgressesB`, `Finishes`, `FinishesB`, `S.Finishes` | §3.7 |
| Bounds | stack, memory, cost and declared times are kept | `WithinBounds` | §3.7 |
| Portability, sequential consistency, determinism, composition, privacy, attestation | for the programs that ask for them | `gabbro_portable`, `gabbro_sc` and §2.6 | §2.3, §2.6 |
| Faults of the hardware | where a program protects a part, a fault within its envelope is corrected or seen | `gabbro_faults` | §2.5 |

The checker decides every clause and is exact: what it accepts is right, what it refuses with a counterexample is wrong,
and the rest it refuses as *not decided*, by that name. No proof is asked of a user, and no check runs that the program
did not write. No guarantee costs run time in code that does not use what it protects (§1).

**What is not promised.** What a program does within its logic; physical effects outside the rows; anything about
hardware or a host that breaks a selected row; that a function of cryptography is hard to break; for a text that names a
time channel open (`declare opentiming`, `declare openfrequency`), what this channel tells (§1).

**The machines.** *A* executes the core text step by step on a small abstract computer, sequentially consistent. *B*
reads the same text as graphs of events with weak memory, written without A. Neither guards anything: an error of the
language is executed and shows as a broken guarantee. The outside answers what it wants when it wants and writes any
memory it holds, a crash may come at any point, a declared device may be taken over. *S* is x86-64 as far as the
bootstrap needs it, with its weak store order and speculation. *I* is no machine but the runs in which every unit is
whole. A table for each target describes its processor for the end compiler (§7.1, §7.2, §8.6).

**From the source text to the bytes** (§8.4 has the sixteen theorems).

| From | To | Theorem | Whose program |
|---|---|---|---|
| text | forms | the parser returns what the grammar says | each program below |
| forms | core text | `lower_correct`: the core text does what the forms say | |
| accepted core text | every guarantee | `checker_correct`, `legs_of_local`: this is `GabbroGoal` | the model |
| core text | bytes of the bootstrap | `confirm_correct`, `translate_correct`; the kernel evaluates both once, for C1 | C1, the first compiler |
| source | answer and certificate | `gpruef_correct`, `checker_deployed` | the end checker, compiled by C1 |
| core text | bytes for every target | one theorem for each pass and each table | the end compiler, compiled by C1, then by itself |
| source | running bytes | `gabbro_promise` joins them all | |

Every program of this chain is proved once, for every input. No single output is checked, no test is a premise.

**The steps** (§8 has contents and gates).

| Steps | What stands after them |
|---|---|
| H, M₀.0a, M₀.0b | a small language with every kind of step and every leg proved: the goal is satisfiable |
| P, D | the kernel evaluates `translate` and `confirm` fast enough; the duties of platform and host are fields and rows |
| M₀.0c | everything that changes the state of the machine, in thin forms: calls, keys, interruption, translation, memory, scopes |
| M₀.3a, M₀.1, M₀.2, M₀.3 | clauses, all forms of SYNTAX.md, the checker of the model |
| M₀.4, M₀.5, G2 to G6, M12 | every guarantee proved from acceptance: `GabbroGoal M₀` |
| T1, T2, T3, K | `translate`, `confirm`, C1 and the end checker as bytes |
| E1 to E5 | GIR, the table of x86-64, the end compiler, its deployment, further targets |

**What may be said when.** After M12: the model is proved. After K: the deployed checker accepts only what the rules
allow. "Gabbro is verified" only after E4.

## 1. The promise

The promise stands above. Everything `I` allows is the program's logic. Every violation of the properties of §2.2 and of
the legs of `GoalLegs` is an error and is excluded; the properties of §2.2 are defined over machine primitives, so an
error class nobody thought of still violates them. A result the language defines (the `else` of a full region, a refused
outside answer) is no error. *Effects* are all effects the semantics records: outside questions and answers, device
accesses, outputs, stops, internal state changes and authority effects. An unauthorised internal write that is undone
before any output is an error too. The user is not a premise, and hardware enters only as catalogue rows.

**Every error is a defect of the language.** A violation that a run of an accepted program can show, of a property of
§2.2, of a leg, of a declared contract, invariant or bound, is a defect of the model, the checker or the compiler. It is
never intended behaviour, never the program's logic and never recorded as an accepted gap: the checker refuses such
programs, and the model makes every such violation visible, so that a defect leaves the goal unprovable instead of
hidden (§8.3).

**The checker decides every clause** within the step limit that the program states. No complete decision procedure is
claimed; what every checker must at least decide is a promise of use (§3.2) and no part of a guarantee. There are no
proofs of clauses and no user premise.

**No guarantee is bought with run-time cost on code that does not need it.** What the checker decides costs nothing at
run time. The remaining work is proportional to the use of what it protects, and the compiler may fuse it: the check of
an outside answer where it arrives, the overwrite of storage that held a secret, speculation barriers only in code that
handles high data, budget enforcement only for declared budgets, and the branch after a relaxed atomic load on AArch64
and RISC-V (§3.4).

**Run-time checks only for what comes from outside, and a failed check never ends the program.** What the checker cannot
know is checked where the program writes it, when it arrives: outside and device answers, discovery data, computed
addresses that select in held authority, hardware capabilities, anything a row leaves unknown. Every such check has an
`else` channel that `Local` requires the program to handle, and the program ALWAYS goes on there. An answer that
violates its declared type or its row is a failed check like any other, so no guarantee rests on the content of an
outside answer.

**Premises.** Only hardware rows are premises of safety, information flow and erasure; every other party (outside
software, firmware services, guests, network peers, confined devices) may break its row (§2.4). Over A and B only
progress needs the contract of the host beside them; an image, over S and over the tables of the targets, needs the
fields of that contract that §7 lists.

### Secrets and the settings of the machine

Some rows a secret needs are settings of the machine and hold for every context of it. A text selects rows 12 and 15 as
soon as it has one of these: a key cell (its allocation or an instruction on one; it selects row 10 and the row of its
release too); a label above zero on a question, on the clearance of an outside party, on a domain (with a device or
without: a clock read there has that label), on a channel, on an allocation (durable contents keep the label of theirs)
or on a send; a question declared random, with a privacy budget or with a guessing bound; a constant-time comparison. No
label comes from anywhere else but the one of leftovers (§2.7). Each but the keyed operations also selects the host
contract that hides what a call shows the host. The list is wider than the secrets a text really holds: a public random
number costs these rows too.

**Time.** Row 5 (`dataIndependent`) says that at one clock frequency no duration follows a value, row 37
(`fixedFrequency`) that the frequency follows none either. Neither can be had everywhere: the cores of a package share
its power budget, and on some processors only the operating system may switch the timing mode on. So a text of the list
states for each how it stands (`TimingStated`, `FrequencyStated`): it selects the row, or it names the channel open.
With neither it is refused, and with both. `declare openfrequency` opens the frequency alone, `declare opentiming` the
time that operands take and the frequency with it.

| | Both rows | `openfrequency` | `opentiming` |
|---|---|---|---|
| no branch, address, loop count or instruction of operand-dependent work on a labelled value; no transient run off the text and no transient load past an older store of its own (row 12); nothing left in buffers or registers of a core, by value, time or trace (row 15) | holds | holds | holds |
| an observer learns nothing from the frequency | holds | open | open |
| an observer learns nothing from the time that instructions take for their operands or for the words they move, a prefetcher that follows values included | holds | holds | open |
| legs over S that compare runs | all | leave out exactly the operands (`S.observe`), which only the frequency shows | leave out exactly the operands (`S.observe`), on hardware of every kind the other rows admit; the order of steps, addresses, branches, outputs and every byte the host reads stay compared |
| legs over A and B that compare two runs (`SecureA`, `Secure`, `ProbNoninterferent(B)`, privacy and guessing in `ProbGuarantees(B)`) | hold | hold: a change of the frequency is noise, alike in both runs; what a clock reading in the program tells through it they do not cover | hold on hardware where no operand moves a duration (`timeKept`), and say nothing where one does |
| every leg about one run | holds | holds | holds, on all hardware the rows admit |

So with `opentiming`, on a processor whose operands move durations, the program itself may read a secret off its clock:
two readings around an addition of secret words may differ with the words, and what follows may depend on it. Then the
declared levels, privacy budgets and guessing bounds do not bound what a reading tells. Who names the channel open
accepts this. A text that reads no clock has no such way: each of its contexts does, but for the times, exactly what it
does with those times taken away, and there the legs hold (`untimed_noninterference`); what remains is the time as an
observer outside measures it, and the order among contexts that the scheduler may let follow it.

The rows ask for these settings everywhere. Settings for a part of a run are open work (X21, §8.1).

## 2. The theorems

**The goal that is built is `GabbroGoal M₀`** (`core/Core/Trusted/Goal/Statement.lean`): the legs of A, B and S over
every run of every accepted program text, with `M.NonVacuous`. Its text is pinned by hash and not restated here.

**What a user is promised is `GabbroGoal M₀` together with the theorem of `lower`** (§8.7 item 2). `GabbroGoal` alone
speaks of core text and says nothing about a form whose translation is wrong; `lower_correct` alone says nothing about
races or secrets. Step E4 joins them, with the parser and the compiler, in `gabbro_promise` (§8.4), and only then is the
promise kept.

The names `gabbro_goal`, `gabbro_ni`, `gabbro_safety`, `gabbro_faults`, `gabbro_compose`, `gabbro_deterministic`,
`gabbro_attested`, `gabbro_dp`, `gabbro_confined`, `gabbro_portable` and `gabbro_sc` are names of promises, not of
further theorems: each is written out so that a reader can hold the goal against it, and each is a conjunct of
`GabbroGoal` or an open step of §8 that adds one. A promise is kept only when the conjuncts say at least as much.

| Promise item | Conjunct of `GabbroGoal` | State |
|---|---|---|
| refinement of the ideal run, same effects in the same order | `RefinesIdeal (impl M p h)`, over B `implB`, over S `RefinesIdealS`: the units of every run within the declared fault envelope are whole (§3.4) | stated over A, B and S. Whole units follow from the memory legs and rows 7, 24, 27 and 30 (`refinesA_accepted`, `refinesB_accepted`), over S from the guarantees and row 30 (`refinesS_accepted`). That such a run with its units in one piece is again a run is proved up to memory faults: over A also up to the write-backs of §3.4, over B but for time (`rearrangedB_accepted`), over S (`rearrangedS_accepted`) |
| safety legs of §2.2 over A and over B | `AGuarantees`, `BGuarantees`, `execsA → execsB`; with a fault envelope on faulting memory too, in every run within it (`WithinEnvelope(B)`, on S `faultsIn tr ≤ k`) | stated. **Open:** secrecy, effect sites, flows and answer currency under memory faults, and an envelope for faults of registers and execution units (row 7 is selected by every text) |
| noninterference at every observer level, timed, and in probability | `SecureA`, `Secure`, `ProbNoninterferent(B)`, over S `S.Secure`; with an open time channel as §1 says | stated |
| progress per context under hardware and host fairness | `Progresses`, `Continues`, `ProgressesB` | stated |
| the end of every context not declared endless, under the same fairness | `Finishes`, `FinishesB`, `S.Finishes` | stated |
| determinism | `DeterministicRuns`, between any two machines the rows admit that compute the same hashes, the keys the program makes as input: the courses of a context are prefixes of each other; the other run's course is a prefix of the renamed course of a run in which the context ended, and equal when it ended in both; the policy binds the operations written exact and the stated orders — an approximate operation with an `@error` bound may take the fastest result within it (§2.6) | stated |
| composition, masked faults, probabilistic bounds and privacy budgets | `SystemKept(B)`, `FaultsMasked`, `ProbGuarantees(B)` | stated |
| portability, sequential consistency | `SameThreads` legs: over A without condition; over S within the fault envelope, since past it a fault may make private words shared, and what a load then sees depends on the depth of the store buffer; over B under row 9, which a text with an outside or device writer selects, and for `ScOnly ∧ ClockFree` without it | stated |
| effects only where the text names them | `EffectsFaithful(B)`. That a site is ever acted on is no promise (an error path no run takes is safe); `NonVacuous` shows an accepted text that acts on every site, one behind a branch on an answer and one in a loop (`SiteReached(B)`) | stated |
| the meaning of the core text is fixed by the base | `M.elaborate p = elaborateText p` over core lines | stated; the blocks read today move to `Lang/` with M₀.1 |
| a form means what its core text does | a proved theorem per form in `Lang/`; declarations pass line for line | **open: M₀.1** |
| `WellFormedText ↔ ∃ E, Denotes`, one denotation, round trip of the text | `DeclsWellFormed`, `stripText?`, `WellFormedText` only | **open: M₀.1** |
| every form occurs in an accepted program whose run performs it | every step kind and transient choice only | **open: M₀.1** |
| every clause kind can be refused | none | **open: G2** |
| `Erasure` over pairs of runs | the erasure legs of A and B at every domain switch, free, quarantine and revoke; timed noninterference | stated over one run; that the leg of A gives that of B is proved (`agree_erasure`), the converse is open and no separating run is known. Pairs of runs: **open: G3** |
| `TimeIsolation` over pairs of runs | the clock prefix legs `Ref.ClockPrefix` and `Axiomatic.ClockPrefix`, without faults, under rows `32n + 1`, `32n + 2` and `14` of an `isolated n` declaration: every clock reading of domain `n` is `Hw.clock` of the number of the start and the domain's own steps before the read | **prefix form stated and proved** (`clockPrefixA`, `clockPrefixB`). **Open: G3**, that the durations of the domain do not depend on another domain: a cell shared between them whose value steers its control flow makes them differ; timed noninterference carries this equality meanwhile |
| `WithinBounds`: stack, memory, cost, time | `budgetsMet`, `boundsMet` (live words, hold time), `MemoryWithin`, `HoldWithin` | **partial: G4** (stack, cost, memory of a domain) |
| `I.Determined`, `I.Progress` | none | **open: G5** |
| `InvariantsPreserved` | a clause a core text carries is never false when it is reached, over A, B and S; the recovery invariant holds at every crash | **partial:** that every written invariant stands at every point where it must hold comes with its forms (M₀.1 to M₀.3) |
| `gabbro_confined`; genuine modules, `gabbro_attested` | none | **open: G6** |
| the image of every target | S for x86-64, then the table of each target (§8.4) | **open: T1 to E5** |

The words of the statements below, by the names that are built:

| Word | What it is |
|---|---|
| `Denotes a E` | `a` is a source text, `E` its core text: `Parse a F` and `E = lower F` (§8.7) |
| `Runs E H ρ` | `ρ` is a run of A over `E` under the hardware `H`; the same statement is made again for every execution of B, and for the image on S |
| `I.Runs E ι` | a run whose units are whole (§3.4, `WholeUnits`) |
| `Refines E H ρ ι` | `ι` is `ρ` with its units taken in one piece (`RefinesIdeal`), and every leg holds at every cut |
| `Accepted E` | the checker of the model accepts `E`; from it follows `Local E` (§3.2) |
| `HardwareCore`, `Hardware` | the selected hardware rows; these and the contract of the host OS (§2.4) |

```lean
theorem gabbro_goal :
    NonEmpty                                              -- §2.1: nothing below holds vacuously
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H, HardwareCore (catalogue E) H →
      (∀ s, AdmissibleStart E H s → ∃ ρ, Runs E H ρ ∧ start ρ = s)
    ∧ ∀ ρ, Runs E H ρ → ∃ ι, I.Runs E ι ∧ Refines E H ρ ι

theorem gabbro_ni :
    NINonEmpty                                            -- §3.8: NI, erasure and time isolation are non-degenerate
  ∧ NI
  ∧ Erasure                                               -- §3.8: an ended secret leaves no trace
  ∧ TimeIsolation                                         -- §2.1: no timing channel between time-isolated domains
```

`gabbro_goal` says that the promise is not vacuous and that every run of every accepted program refines ONE run of `I`;
`gabbro_ni` that no secret leaks. The names are pinned definitions:

```lean
def NonEmpty : Prop :=
    (∀ a, WellFormedText a ↔ ∃ E, Denotes a E)
  ∧ (∀ a E E', Denotes a E → Denotes a E' → E = E')
  ∧ (∀ f : Form, ∃ a E, Contains a f ∧ Denotes a E ∧ Accepted E ∧ Realises f a E)
  ∧ (∀ E, Accepted E → CatalogueWellFormed (catalogue E))
  ∧ (∀ K, CatalogueWellFormed K → ∃ H h, Hardware K H ∧ FairRuns K H h)
  ∧ (∀ a E, Denotes a E → Accepted E → ∀ H, Hardware (catalogue E) H → ∃ s, AdmissibleStart E H s)
  ∧ (∀ a E, Denotes a E → Accepted E → ∀ H s h, Hardware (catalogue E) H → AdmissibleStart E H s →
        FairRuns (catalogue E) H h → ∃ ρ, Runs E H ρ ∧ start ρ = s ∧ hw ρ = h)
  ∧ (∀ E, Accepted E → I.Determined E ∧ I.Progress E)
  ∧ (∀ k : ClauseKind, ∃ a E E', Denotes a E ∧ Accepted E ∧ WithClause k E E' ∧ ¬ Accepted E')
                                                          -- every clause kind can be refused
  ∧ (∀ K H, Hardware K H → HardwareCore K H)
  ∧ (∃ a E H ρ, Denotes a E ∧ Accepted E ∧ HardwareCore (catalogue E) H ∧ ¬ Hardware (catalogue E) H ∧
        Runs E H ρ)                                       -- an environment party breaks its row
  ∧ (∃ a E H ρ, Denotes a E ∧ Accepted E ∧ HardwareCore (catalogue E) H ∧ Runs E H ρ ∧ LoadsModule ρ)
                                                          -- a run that loads a genuine module

def Refines (E H ρ ι) : Prop :=
    RefinesIdeal E ρ ι                                    -- §3.6: same effects, same order
  ∧ (∀ t : Cut ρ, GoalLegs E H ρ t)                       -- the guarantees of every cut
  ∧ (Hardware (catalogue E) H ∧ FairRuns (catalogue E) H (hw ρ) →   -- §3.7: progress under the full rows
       (∀ x, ¬ Hangs E ρ ι x) ∧ ClassProgress (progressClass E) ρ ι ∧ BudgetsMet E ρ)
  ∧ WithinBounds E ρ                                      -- stack, memory, cost, time

def NI : Prop :=
  ∀ E H s, Accepted E → HardwareCore (catalogue E) H → AdmissibleStart E H s →
    ∀ ρ₁, Runs E H ρ₁ → start ρ₁ = s →
      (∃ ρ₂, Runs E H ρ₂ ∧ start ρ₂ = s ∧ SamePolicy E ρ₁ ρ₂)
    ∧ ∀ ρ₂, Runs E H ρ₂ → start ρ₂ = s → SamePolicy E ρ₁ ρ₂ →
        LowEquivalent E (LowObservation E ρ₁) (LowObservation E ρ₂)

def Erasure : Prop :=
  ∀ E H₁ H₂ ρ₁ ρ₂, Accepted E → HardwareCore (catalogue E) H₁ → HardwareCore (catalogue E) H₂ →
    Runs E H₁ ρ₁ → Runs E H₂ ρ₂ → SameLowEnvironment E H₁ H₂ → LowEqual E (start ρ₁) (start ρ₂) →
    SamePolicy E ρ₁ ρ₂ → ∀ n, LowEventAt E ρ₁ n → LowEventAt E ρ₂ n →
      LowEqual E (StateWithoutLiveSecrets E ρ₁ n) (StateWithoutLiveSecrets E ρ₂ n)

def TimeIsolation : Prop :=
  ∀ E H ρ₁ ρ₂ A B, Accepted E → HardwareCore (catalogue E) H → TimeIsolated E A B →
    Runs E H ρ₁ → Runs E H ρ₂ → SameOutside E B ρ₁ ρ₂ → SameStart E B ρ₁ ρ₂ →
      TimedObservation E B ρ₁ = TimedObservation E B ρ₂

def NINonEmpty : Prop :=
    (∃ E H₁ H₂ ρ₁ ρ₂, Accepted E ∧ Hardware (catalogue E) H₁ ∧ Hardware (catalogue E) H₂ ∧
        Runs E H₁ ρ₁ ∧ Runs E H₂ ρ₂ ∧ SameLowEnvironment E H₁ H₂ ∧ AdmissibleStart E H₂ (start ρ₂) ∧
        LowEqual E (start ρ₁) (start ρ₂) ∧ SamePolicy E ρ₁ ρ₂ ∧
        HighAnswersDiffer E ρ₁ ρ₂)                        -- the same high question, different answers
  ∧ (∃ E H₁ H₂ ρ₁ ρ₂, LocalWithoutFlow E ∧ ¬ Accepted E ∧
        Hardware (catalogue E) H₁ ∧ Hardware (catalogue E) H₂ ∧ Runs E H₁ ρ₁ ∧ Runs E H₂ ρ₂ ∧
        AdmissibleStart E H₁ (start ρ₁) ∧ AdmissibleStart E H₂ (start ρ₂) ∧ SameLowEnvironment E H₁ H₂ ∧
        LowEqual E (start ρ₁) (start ρ₂) ∧ SamePolicy E ρ₁ ρ₂ ∧
        ¬ LowEquivalent E (LowObservation E ρ₁) (LowObservation E ρ₂))
                                                          -- a leaking program exists and is refused
  ∧ (∃ E H₁ H₂ ρ₁ ρ₂ m n, Accepted E ∧ Hardware (catalogue E) H₁ ∧ Hardware (catalogue E) H₂ ∧
        Runs E H₁ ρ₁ ∧ Runs E H₂ ρ₂ ∧ SameLowEnvironment E H₁ H₂ ∧ LowEqual E (start ρ₁) (start ρ₂) ∧
        SamePolicy E ρ₁ ρ₂ ∧ m < n ∧ LowEventAt E ρ₁ n ∧ LowEventAt E ρ₂ n ∧
        StoredSecretsDiffer E ρ₁ ρ₂ m ∧ SecretsEndedBy E ρ₁ ρ₂ m n)
                                                          -- a stored secret differs, then ends
  ∧ (∃ E H ρ₁ ρ₂ A B, Accepted E ∧ Hardware (catalogue E) H ∧ TimeIsolated E A B ∧ Runs E H ρ₁ ∧
        Runs E H ρ₂ ∧ SameOutside E B ρ₁ ρ₂ ∧ SameStart E B ρ₁ ρ₂ ∧ DomainStateDiffers E A ρ₁ ρ₂)
                                                          -- domain A really differs while B is compared
```

### 2.1 What the names mean

`#print axioms` of the goal theorem is exactly `propext`, `Classical.choice`, `Quot.sound`. `GabbroGoal` is ONE pinned
concrete definition, and the pin covers every definition it depends on. The bindings below are part of the definitions.

- **Text.** `a` is raw text. An independent, source-spanned parse relation accounts for EVERY token of `a` (a parser
  that reads `print 1; print 2` as `print 1` violates it); the deployed parser is proved to agree with it.
  `WellFormedText` is grammar and typing as Lean predicates, without acceptance or any parser; printing and parsing
  round-trip modulo an explicit relation of trivia. `Realises f a E` ties ONE occurrence of the form `f` in `a` to its
  transitions in one admissible run (for a declaration form: its effect on the unit).
- **Catalogue.** `CatalogueWellFormed K` is an approved selection of rows whose composition is valid; it follows from
  `Local`. `Hardware K H` says that the environment `H` behaves as the rows say on the OUTSIDE side: when and whether it
  answers; permitted non-answers are explicit in the rows. `hw ρ` is the schedule of the run (core steps, interrupts and
  deliveries, crash points with their recovery under the persistence envelope) with the total reactive policy of the
  outside; an offered delivery is recorded even when the implementation fails to consume it, so a failure never makes a
  run inadmissible or unfair. `FairRuns K H` are the schedules and policies fair in the sense of the rows, independent
  of any program; the seventh conjunct of `NonEmpty` lifts every one of them to a run from every admissible start.
- **Starts.** `AdmissibleStart E H s` are the starts the rows allow (every legal boot input, start assignment and
  initial outside state), defined without the loader: a loader that drops a legal input is caught, and its failure at an
  admissible start is in scope. Every run starts at one, and from every one a run exists.
- **Runs.** `Runs E H` are exactly the maximal runs from the real loader and `start`, stuck and failing ones included,
  and are defined without acceptance. `Cut ρ` are all finite prefixes, also one that issues an invalid request, violates
  authority or gets stuck: an implementation failure stays in scope.
- **Loaded modules.** `Genuine E ρ` holds when every module `ρ` loads is the image the verified compiler made from a
  unit accepted against the declared interface. The language does not check it; it is the program's logic (a hash from
  its own build, a signature, an attestation). `Runs E H` contains exactly the runs with `Genuine E ρ`. This is the one
  premise about program logic, visible here; a program that loads no module satisfies it.
- **`GoalLegs`** is the whole guarantee, every leg for every accepted program, over the machines of `core/` alone.
- **Clauses** (`requires`, `ensures`, invariants of types, modules, locks and loops, `decreases`) are formulas of the
  clause language (SYNTAX.md 7.2). Every formula has a meaning over the state, quantifiers and functions included;
  whether a checker decides it is a second question. The checker computes verification conditions over the meaning of
  the body: weakest preconditions per function, the rely of the whole program from its invariants and unit boundaries,
  `old` snapshots, measures. A clause is accepted only when its conditions are valid, refused with a counterexample only
  when that makes one of them false, and otherwise refused as not decided. A loop or recursion carries the invariant or
  measure its clause needs as a written clause or one the checker found, decided the same way. `ClauseKind` lists the
  kinds; the last conjunct about clauses in `NonEmpty` shows that each can be refused.
- **Generated obligations.** A partial operation without an `else` is guarded by a fact the checker decides, or refused.
  The compiler adds no guard. Internal deadlock is excluded by rank: locks by their ranks, every `await` and join by the
  rank of the context or flag that can enable it, so no cycle of waits is accepted.
- **`BudgetsMet E ρ`.** Every domain with a declared budget (a share of cycles per period on its cores, a memory
  ceiling, a device bandwidth) receives at least that share in every period and its memory up to the ceiling, whatever
  other domains do, on fair hardware. `Local` refuses budgets whose sum exceeds the platform. Speculative execution
  takes real time, which every clock and observation shows, but it is charged to no budget and no hold limit, since the
  hardware may repeat it without bound.

**`NI`.** Two runs from one and the same admissible start are compared; for every admitted run a comparison run exists.
`SamePolicy` means the same total policies for the LOW outside choices (outside parties, hardware scheduling, answers to
low questions), defined on public history before either run; decisions of program code and high choices stay inside the
runs and are never equated by a premise. `SameLowEnvironment` and `LowEqual` are equalities of PUBLIC PROJECTIONS (the
same rows, public parameters, answers to low questions and public metadata), never of the whole object, so environments
that differ only in a secret are always compared. `LowObservation` is every low event of §3.4 with its public metadata:
questions, arrivals, device accesses with their addresses, public memory and outputs, low termination, the declared time
of `timed` blocks, for constant-time code its control, addresses and cost, and speculative accesses under every
predictor the rows allow. `LowEquivalent` is equality up to each declared release, as that release authorises.

**`Erasure`.** `StateWithoutLiveSecrets E ρ n` is the WHOLE state at the `n`-th low event (registers of every core,
stack slots, all memory, released and quarantined regions, buffers lent to devices, copies the outside sees) without the
storage of high values whose lifetime has not ended. Who reads the entire machine then learns nothing of secrets that
are no longer live. A lifetime ends at scope exit, `consume`, the release of the region or its `take back`; the step
that ends it overwrites the storage. The program writes no erasure and the compiler may not remove one; it may fuse it
with a later write or defer it to the next low event, and only storage that held a high value is overwritten. In A and
B:

- every free, quarantine and revoke of a cell, and every switch of domain, needs the secret words erased before it;
- at a switch, a cell that another running context of the domain holds live stays (`StaysInDomain`); when the last one
  leaves, the whole domain is erased. The durable cell may stay while nobody holds it (`LeftDurable`): only a creation
  for the same domain keeps its contents. A cell the program ended is no exception, its end owed the erasure;
- the domain that wrote a secret answers for it in the start that wrote it, whoever owns the cell; after a crash the
  owner of the durable cell alone (`State.ownedSecrets`, on B and S `AnswersFor`), at every later switch unless the word
  was erased since or the cell stays there;
- a cell the leaving context took over from one it forced out, and one whose handle went to a context that has not
  started, count as held and are owed;
- the erasure happens before the switch. One by a context that still runs in the domain counts by its place in the run;
  an eraser that has ended, was forced out or left is waited for;
- registers and handles are cleared at the switch. What caches and predictors still hold is no subject of erasure: the
  timing cell of the domain is apart (row 2) or reset by `flushTiming`, and timed noninterference judges what it shows.

**`TimeIsolation`.** For two domains `isolated in time`, everything `B` observes (outputs, answers, every clock, the
arrival of interrupts and replies) is the same in two runs that differ only in `A`, given the same answers and start for
`B`. The time of a step comes from a timing semantics in which every shared piece the rows name (caches, translation
caches, predictors, prefetchers, the interconnect) may change any duration arbitrarily, unless a row says it is
partitioned or reset by a named flush. `Local` admits such a pair only when each shared piece is partitioned or flushed
at every switch between them, the switch takes a fixed time, interrupts of one are not delivered while the other runs,
the siblings of a core run one domain at a time, and domains that share an unpartitioned interconnect never run at once
on different cores. A domain whose cores are not dedicated (`Hw.corePartitioned`: a sibling may run, the frequency may
move) has no such guarantee from its timing cell alone, so rows 1 and 2 demand it beside partitioning and flushes.

### 2.2 The safety theorem beside it

The goal implies these properties through the refinement of `I`. As a safety net they are legs of their own, stated
directly over the runs of A and again over the executions of B:

```lean
theorem gabbro_safety :
    SafetyNonEmpty                                -- each of the six is violated by some run of some unit
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H, HardwareCore (catalogue E) H → ∀ ρ, Runs E H ρ →
      MemorySafe E H ρ ∧ InvariantsPreserved E H ρ ∧ RaceFree E H ρ ∧ ToctouFree E H ρ ∧ LeakFree E H ρ
      ∧ CryptoHygienic E H ρ
```

The six are defined over machine primitives only, never over `I`, `Refines` or `Accepted` (§6 item 3), so an error in
the ideal meaning, the refinement or the checker cannot hide a violation. They hold on EVERY run, fair or not.

- **`MemorySafe`.** Every access is to an allocated, live, in-extent location through a handle the acting context holds
  with the needed right, with the type and width of the layout of that generation. No write to executable code; no
  release of a released or foreign object; a free needs the write right or the creator of the cell, an erasure the write
  right; no integer becomes an address (§8.3).
- **`InvariantsPreserved`.** Every declared invariant (type, lock, module, loop) holds at every cut at which no context
  is inside a writer of it, at every release and at every acquisition of its lock.
- **`ToctouFree`.** Every committed outside effect is `ValidAtCommit` under every outside history the rows admit; none
  is authorised by an earlier answer (§4).
- **`LeakFree`.** At every cut at which a context has ended it holds no linear resource (region, handle, device value,
  lent region, module handle, lock, outside object) that it did not hand over, return or quarantine; at the end of a run
  every resource is back or in quarantine, and there are exactly those whose device did not give them back. A context
  that never ends owes it for its ended callees and scopes. A handle counts only when the program gave it (`Owes`): the
  context created the cell; a context of the program granted or shared it; the context forced out one that owed it; or
  it used a cell that a context of the program created while it held the handle. A handle that an outside party pushes
  on a context that never uses it is its provider's; its use stays bound by the memory and race legs. A context may end
  with the durable cell in place, secrets included (`State.keeps`, `KeepsAt`, `CrashScoped`); a change of domain owes
  it, and a free erases its secrets first.
- **`CryptoHygienic`.** §8.9. That a tag or a signature is genuine is what its row says about the function, never a
  consequence of an equality.
- **`RaceFree`.** In the happens-before of the run (`StepHb` in A, `Hb` in B) every two conflicting accesses (a common
  byte, one a write, one non-atomic) are ordered:
  - *Widths.* An access covers 1, 2, 4 or 8 bytes of a word at a multiple of that number. Two accesses of the program
    that share a byte but cover different ranges race even when both are atomic, since no vendor says what a read then
    finds (`Mixed` in A, `StartedAt` in B). The width of an outside party makes no access of the program race.
  - *Order.* A releasing write synchronises only with an acquiring read that reads it directly: no edges of fences, no
    release sequences, and the checker refuses programs that would need them. A grant or share is ordered before every
    later step of its receiver. A mark and its requirement are ordered by neither machine (`Required`). So this order
    and RC11 are incomparable in general; they agree on code the checker admits.
  - *Devices.* Memory is normal or device memory from its creation. Between the two only the fences `before device` and
    `after device` order anything (`deviceSync`, `ThroughDevice`), so a doorbell or a status read without its fence is a
    race with the device. The words over which a declared device talks to the program are device memory, and no context
    does a read-modify-write on device memory, a failed exchange included (`RegistersKept`).
  - *Stray reads.* A predicted load may read a register the program never reads and so clear a status or take the head
    of a queue. Without row 56 (`deviceReadsQuiet`) a word of device memory changes at any time to any value
    (`undWrite`), and such a run is not memory safe. The row holds where the platform maps the region without own
    accesses of the processor: uncached on x86, Device memory on Arm, the attributes of the region on RISC-V;
    write-combining or Arm Normal non-cacheable memory only where reading has no effect. A text that declares a device
    or an outside party or allocates device memory selects it.
  - *Revoke.* An access or device write through a handle by an outside party happens before a later revoke of this
    handle (no crash between), since row 21 finishes a revoke only when every earlier access through the mapping has
    completed. It reaches only a revoke, not a free or a quarantine, only accesses before it, and only outside parties:
    a context other than `0` that no earlier step spawned. What a device did before its takeover happens before the
    takeover, and that before every later revoke, so a driver that takes its buffer back by a revoke is race free
    against a compromised device too. Against an erasure the accesses of a device count only while it is not compromised
    (`TakenOver`), those of an outside party never.
  - *Reuse.* After a completed revoke one free through the writable handle of the cell is memory safe (`Reclaims`), and
    before it the holder may erase the cell's words through the same handle; other contexts see that erasure, so it is
    ordered after the revoke. The next allocation there has the next generation. A free of a quarantined cell that was
    never revoked stays refused.

### 2.3 Corollaries

Stated for users and pinned like the theorems; proved from `gabbro_goal`, `I.Determined` and the memory model, without a
new premise, each with its `_satisfiable` lemma:

```lean
theorem gabbro_portable :                       -- the same behaviour on every target
  ∀ a E, Denotes a E → Accepted E → TargetNeutral (catalogue E) →
    ∀ H₁ H₂ ρ₁ ρ₂ ι₁ ι₂, HardwareCore (catalogue E) H₁ → HardwareCore (catalogue E) H₂ →
      Runs E H₁ ρ₁ → Runs E H₂ ρ₂ → Refines E H₁ ρ₁ ι₁ → Refines E H₂ ρ₂ ι₂ →
      SameAnswers ρ₁ ρ₂ → SameChoices E ι₁ ι₂ → Effects ρ₁ = Effects ρ₂

theorem gabbro_sc :                             -- data-race freedom gives sequential consistency of every
                                                -- context that is no outside party
  ∀ a E, Denotes a E → Accepted E → OnlySeqCst E → ∀ H ρ, HardwareCore (catalogue E) H → Runs E H ρ →
    ∃ ι, I.Runs E ι ∧ Refines E H ρ ι ∧ Interleaving ι
```

- `TargetNeutral K`: the selected rows name no CPU model, register or instruction. `SameAnswers` equates the outside
  answers, `SameChoices` the resolutions of the named choice points of `I.Determined`; `Effects` is the ordered effect
  trace of §1. So a program that resolves no choice point differently has byte-identical effects on x86-64, AArch64 and
  RISC-V 64.
- `OnlySeqCst E`: every atomic access of `E` is `seq_cst` (locks, channels and `await` allowed). `Interleaving ι`: one
  total order of all accesses extends program order, and every read reads the last write before it. The user of such a
  program reasons over interleavings only.

### 2.4 Hardware rows, the OS row, and other environment rows

Only the first two of three kinds of rows are premises of the promise at all.

**The hardware rows** (`HardwareCore K H`). They speak of processors, memory and its order, translation and its caches,
interrupts and timers, partitions and flushes, fault envelopes, random sources, attestation hardware, every device that
can write all memory because nothing confines it (enabled only with its checked identity, LOW-LEVEL-SYNTAX-PLAN §4.6),
and of the privileged software below the program that it cannot exclude (firmware in system management mode, a secure
monitor, a hypervisor), unless a confidential-computing row isolates it. The one catalogue is `catalogue`
(`Trusted/Platform/Hardware.lean`): row `32 * a + k` is kind `k` with the argument `a`. *Always* means that every
accepted text selects it, *device* that a text with a declared device or outside party does. A row keeps out an attacker
that has a step of its own on the machines; the last column names it.

| Row | Says | Selected by | Without it |
|---|---|---|---|
| `32c` `confined` | outside party or device `c`, and whatever takes it over, reaches only the pages of cells it holds | every declared one | it writes any cell: refused |
| `32n+1` `isolated`, `32n+2` `partitioned` | the clock of domain `n` goes by its own steps; its timing cell and cores are its own (no sibling, fixed frequency) | `isolated n` | a noise step may touch the cell |
| 3 `reliable` | memory holds what was written; only with a defence against hammering, in hardware or by guard rows that the checker decides (LOW-LEVEL-SYNTAX-PLAN §4.22); memory without one has no such row | a text without a fault envelope | `fault` |
| `32m+4` `bounded` | an instruction takes at most `m` for each unit of its work (`workWords`: one, and one for each word an allocation, erasure or persist goes through, each page mapped, unmapped or protected, each handle a forced exit passes on) | a declared budget or hold limit | no bound of time holds |
| 5 `dataIndependent`, 37 `fixedFrequency` | §1; on S `SHw.doit` without `valPrefetch`, and `SHw.fixedFreq` | the list of §1, or the channel is open | |
| `32n+6` `compare` | a constant-time comparison takes exactly `n` | `declare constTime n`; only with that line | |
| 7 `reliableCompute` | registers and execution units do not fail | always | `glitch`, with 29 also `glitchPc`: the address is any word |
| 8 `noCrash` | the machine does not crash | never with a durable region | `crash` |
| 9 `multiCopyAtomic` | a store reaches all others at once; always so on x86 | device | |
| 10 `speculationBarrier` | a fence stops younger instructions; a timing flush too only with it | a keyed operation or key | |
| 11 `persistAtomic` | eight aligned bytes persist as a whole | a durable region | torn words |
| 12 `speculationFollowsCode` | a transient run starts at its context and leaves the code only by a mispredicted jump, straight on; no redirect by return stack or branch history (`rsbSafe`, `bhiSafe`); no load past an older store of its own to the word (`storeBypass`) | the list of §1 | transient runs anywhere |
| 13 `dmaCoherent`, 45 `messageOrdered` | device writes are coherent and visible when complete; an interrupt of a device stands behind its earlier writes | device; 45 by choice | §2.7 |
| 14 `timingFlush` | a flush of the timing cell leaves one state and takes one time | `isolated n` | |
| 15 `bufferSamplingOff` | nothing transient reads data of another context from a buffer, register or predictor, nor a stale quotient (`divStaleSafe`); time and trace of an instruction follow no register it does not name | the list of §1 | a sample, or a quotient at the top label |
| `32m+16` `pageBound` | a page has at most `2 ^ m` words | by choice | |
| 17 `freshRandom` | each ask of a declared random question is answered at most once, independent of every earlier draw and of all the outside chooses; the declared weights are the meaning of the question | a random question, a guessing bound | the outside picks |
| 18 `imageIntact` | image and bookkeeping of the runtime stay as they are (W^X, ECC, no DMA into them, the loader delivers exactly the image) | always | `hwFlip` at field 18 |
| 19 `fair` | the platform is fair: it lets every context run and every store arrive; no leg takes its bound as its own | always | |
| 20 `authenticLink` | no message is forged on a fed question at the context its wire names (`Wire.dst`, `SLink.dstOf`), and they arrive in order, once, unchanged (a forged one to another context of the receiver stays possible) | a declared session | delay, reorder, copy, loss and corruption in flight; a crash of the sender takes back nothing sent |
| 21 `iommuFlush` | a revoke is done only when every access through the mapping has completed and no translation is left | device | writes through stale translations |
| 22 `noSignals`, 54 `lineDelivered` | the host stops no single context and runs no handler in one; a line raised while enabled is delivered at least once after its last raise | device; 54 by choice | `preempt` |
| `32r+23` | the function of release `r` has the hardness its row names (§8.9) | the release | |
| 24 `noUndeclaredAccess` | nobody outside the declarations (hypervisor, management firmware or engine, tracer, debugger, profiler, core dump) reads or writes a word, register, saved control or flag | always | `undRead`, `undWrite`, `undReg`, `undRegRead`, `undFlagsRead`, `undFlagsSet` |
| 56 `deviceReadsQuiet` | §2.2, stray reads | device, device memory | `undWrite` on device memory |
| 25 `residentPrivate` | no page is swapped, copied out or mapped at a second address | always | `copyOut`, `aliasPage` |
| 26 `noPhysicalObservation` | nobody measures power, radiation or the bus, or reads memory after a power loss | always | `physObs`, `physObsCF` |
| 27 `noRestore` | no snapshot is restored, no running state duplicated | always | `restore`, `fork` |
| 28 `monotonicClock` | below | a clock read | a reading is any function; `clockJump` |
| 29 `stableHw` | every row field holds over the whole run | always, added by `rowsOfText` | `hwFlip` and every step another field forbids |
| 30 `noPartialReset` | no single started context is reset; no warm restart that keeps device caches | always, added by `rowsOfText` | `resetDev`, on S the restart of one thread |
| 31 `zeroesFresh` | a fresh allocation is zero in memory and durable contents | always | `allocFresh`: old contents, labelled top where unwritten |

What these rows ask of a deployment (`SSBD`, eIBRS with return thunks, the SRSO and BHI mitigations, an IBPB on entry,
fences around flushes, protected pages) stands beside `catalogue`. A row that has no step on S (4, 9, 13, 14, 21) binds
there nothing; 31 is the duty `Os.zeroesMaps` of the host. A field that cannot change during a run by row 29 has a
visible `hwFlip` step without it; what the flipped machine then does is not modelled in every guard. **Open:** a reset
of the queued writes of one device alone has no step (`resetDev` forgets all). On B a restore is an event the crypto leg
forbids; its effect on contexts is not modelled.

*Selection.* Rows come only from the text. `rowsOfText` adds 29 and 30, `declare constTime n` counts as row `32n + 6`,
and no `declare os` as host contract `0`. A kind above 31 is refused, and a kind without argument stands only with
argument zero, except 37, 45, 54 and 56. Satisfiability is proved jointly for the rows a platform uses (§3.3).

**Clocks.** What a clock instruction reads is `Hw.clock` of the number of the start and of the steps its context's clock
goes by: those since the last crash, in an isolated domain only that domain's own. Row 28 asks three things of every
start, with one resolution `n > 0`: the first reading is below `2 ^ 63`; every reading is below `2 ^ 64`; a later
stretch of duration `t` moves it by at least `t / n`, until it stands at the last word. So no reading goes back within a
start, and a deadline within that span is reached (`catalogue_monotonicClock_moves`); a clock that shows one number for
ever does not meet the row. Nothing relates two starts, nor an isolated domain and another one (`ClockForward`, on A and
B). The time at which an outside party sees something is `Hw.wall` of all steps; no row bounds it, so the timed legs
hold for an outside clock of any precision. A reading has the label of its domain (`Hw.domLevel`) joined with the
control it is made under, so it reveals no more than that level and is public in a domain without a secret. The count a
forced exit returns is labelled likewise, with the memory shape, the victim and the cells of the handles passed on. S
has no clock: a program asks its host (`SysIO.times`, call `12` of the generic contract, only with row 28). Its first
argument names the common clock (`0`) or that of an isolated domain. The host promises that no reading of one clock in
one start is below an earlier one, and that it moves by one at least with every `m` readings until the last word
(`OsOk.timeForward`, `readings_forward`), and nothing else; `SRealises` ties every such run to a run of A whose clock
keeps row 28.

**Open:** `SRealises` explains every run of an image by a run of A, which is sequentially consistent. A text that is not
`ScOnly` is to be explained by an execution of B instead. Until then its image needs a locked instruction for every
atomic store, `release` and `relaxed` ones included. A window is written before it is shown, and the stores into it are
such stores: that an image with a window can be proved to realise its text is argued, not proved.

**Open:** that programs linked together keep a secret from each other's observers is not stated. The relational legs
speak of one program at a time. The probabilistic ones compare any two outsides that differ only in what is hidden from
the observer, with equally many hidden arrivals, so a composition step by step is expected to follow from them; it is
not proved.

**Probability.** The probabilistic legs draw an answer afresh at the declared weights only under `freshRandom`, once for
each ask (on S `OnceS`, the ask is the call). Without the row the payload is the adversary's, so they then speak of
every source whose picks are steps of the machine. The progress legs speak of fair runs themselves, the legs about
shares of runs fair with any positive bound.

**The OS row** (`os`, one for each hosted platform). The declared contract of the host: the meaning of its calls,
scheduling (`fairSched`), its random service (`OsOk.freshRandom`: answers to inputs independent of the history, the
memory and the mappings), and the fields of §7. Firmware calls (UEFI, SBI, PSCI, BIOS) are NOT OS rows.
- The answer relation takes the whole history of calls with their threads, so a stateful host is representable, and an
  equal later start of a thread may fail (it returns `-1`).
- A system may give the number of an ended thread to a later one. The proof that an image realises S owes that the word
  a join waits for belongs to one start and is written by the system once, when that thread has ended.
- A stop call signals its thread once in a start; the thread stands still at an instruction boundary once its store
  buffer has drained (`SStep.stopNow`), so none of its stores arrives later (`no_store_after_standstill`). Its handles
  pass at the call, its registers are cleared at the standstill. The call returns before that; who reuses its memory
  waits with a call that returns when the thread has ended (`Os.awaits`, call `11`).

**The other environment rows**: firmware services, software across a channel, foreign callers of an `entry`, guests,
network peers, devices confined by an IOMMU or by `dma` values. No leg names them as a premise, nor the correct
behaviour of a declared device. Each may answer anything at any time or never, change shared memory while it is read,
and call entries in any order, reentrantly, with any registers and stack. What used to follow from such a row (fresh,
zeroed or disjoint memory from a provider) is checked when it arrives, or the program is refused.

**Who needs what.** `gabbro_goal`, `gabbro_ni`, `gabbro_safety` and the theorems of §2.3, §2.5 and §2.6 quantify over
`HardwareCore`. Only progress (`¬ Hangs`, `ClassProgress`, `BudgetsMet`) needs the OS row beside the hardware rows, and
`Refines` names both as its premise. A scheduler in the image is no axiom: its fairness is a theorem about it, or the
program's logic. `NonEmpty` proves `Hardware → HardwareCore` and exhibits a run in which a party breaks its row.

**The border to foreign code.** An `entry` reachable from foreign code switches to its own stack, takes its arguments
only as declared, copies shared input once, and clears every register the declared result does not contain before it
returns or yields. Inside Gabbro nothing changes, so internal code pays nothing.

### 2.5 Hardware faults: optional protection

The theorems above are over hardware without silent faults (§7). A program may protect chosen parts of itself against
bit flips; nothing is protected unless the program says so, and the rest is compiled as without this section. The forms
are those of SYNTAX.md 13.5: `declare rules: policy(faults:, most_faults:)` selects the envelope, `protected[T,
.detect]`, `.correct` and `.authenticated` protect a stored value, `@protected(.detect)` or `@protected(.correct)` a
function or block (X29).

- **Levels.** `detect`: every corruption within the envelope is detected. `correct`: what the code can correct is
  corrected silently, a larger one is detected. `authenticated`: a keyed code detects ANY corruption, also beyond the
  envelope, except with a probability of at most `2^-k` for the declared `k`, over the probability of `ProbGuarantees`.
- **Reach.** Protected data keeps its code in memory, caches and when spilled; protected functions and blocks also
  protect their frames, return addresses and the code they run. They run twice (`detect`) or three times with voting
  (`correct`), each time with inputs reloaded from protected storage, on different cores when the envelope names faults
  per core.
- **A failed check** is a check of something unknown that the program asked for: it has an `else` path with the error
  `Fault`, at the read or in the enclosing function, and `Local` refuses a protected access without one.
- **Hardware first.** Where a selected row guarantees the same detection with delivery before the value is used (ECC
  memory with its address), the compiler uses it and emits no code. Registers and units have no such rows today.
- **Cost** only where it is written: a code update per protected write and a check per read (a few cycles per word;
  `authenticated` a keyed hash per block), two or three times the time of protected code, and the space of the codes.

```lean
theorem gabbro_faults :
    FaultNonEmpty                                 -- a detected and a corrected fault in runs of accepted programs
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H, HardwareCore (catalogue E) H →
      ∀ φ, WithinEnvelope (catalogue E) (protectedPart E) φ → ∀ ρ, FaultyRuns E H φ ρ →
        ∃ ι, I.Runs E ι ∧ Refines E H ρ ι
```

- `φ` is a schedule of bit flips in storage and wrong results of steps. `WithinEnvelope K P φ`: every fault hits only
  the protected part `P` and stays within the fault model of the row. `FaultyRuns E H φ` are the runs with them.
- In `I` every protected read and redundant comparison has the outcome `Fault`, enabled only when `φ` hits that part. So
  a faulty run refines an ideal run in which the program sees the written value or takes its `Fault` path, with every
  leg. A fault outside the protected part is not covered; a program protected as a whole has the whole promise under
  every fault of the envelope.
- `FaultNonEmpty`: an accepted program whose run takes the `Fault` path, and one whose fault is corrected and whose run
  has the effects of the fault-free run.

### 2.6 Composition, determinism, attestation, privacy, confinement

Each is stated over the same definitions, with its non-emptiness conjunct and the `_satisfiable` lemma of its premises:

```lean
theorem gabbro_compose :                        -- programs connected by checked protocols
    ComposeNonEmpty
  ∧ ∀ E₁ E₂ w, Accepted E₁ → Accepted E₂ → Dual E₁ E₂ w → Accepted (E₁ ∥[w] E₂)
    -- composition holds under `faults = false ∧ cpuFaults = false` for every composed program's
    -- hardware, over A, B and S alike: a fault step may flip the word that selects which message
    -- is sent, so linked traces need not walk the session protocol on faulting hardware

theorem gabbro_deterministic :                  -- parallel blocks; same answers, same allocation outcomes, same keys
    DeterministicNonEmpty
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H₁ H₂ ρ₁ ρ₂, HardwareCore (catalogue E) H₁ → HardwareCore (catalogue E) H₂ →
      SameHashes H₁ H₂ → Runs E H₁ ρ₁ → Runs E H₂ ρ₂ → SameAnswers ρ₁ ρ₂ → SameKeys ρ₁ ρ₂ →
        ∀ b : ParallelBlock E, StateAtEnd ρ₁ b = StateAtEnd ρ₂ b

theorem gabbro_attested :                       -- remote attestation
    AttestNonEmpty
  ∧ ∀ a E q, Denotes a E → Accepted E → Verifies q (imageHash (compile a)) →
      AttestationRow (catalogue E) → RunsImage (quoted q) (compile a)

theorem gabbro_dp :                             -- differential privacy
    DPNonEmpty
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ s : PrivateSource E,
      DifferentiallyPrivate (budget s) (LowOutputLaw E) s

theorem gabbro_confined :                       -- dependencies act only with granted authority
    ConfinedNonEmpty
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H ρ, HardwareCore (catalogue E) H → Runs E H ρ →
      ∀ m : Component E, ∀ e ∈ EffectsOf m ρ, UsesOnly e (Granted m ρ e)
```

- **Composition.** `E₁ ∥[w] E₂` connects the endpoints of the wiring `w`; `Dual` says that connected endpoints carry
  dual protocols. The composite checker also refuses an unranked wiring (`a → b → a` deadlocks), so the deadlock clauses
  carry no premise about ranks. The composite is an accepted program and has every guarantee, deadlock freedom across
  both included. Between two machines the channel is a row whose answers are checked like every outside answer; messages
  travel through a buffer in flight, which the environment may delay, reorder, copy, lose and corrupt without
  `authenticLink`. A peer that is no checked Gabbro program is an outside party.
- **Determinism.** `ParallelBlock E` ranges over the `parallel for`, `parallel … and …` and `reduce` blocks; the checker
  decides that their branches write disjoint places, use no atomics and ask nothing outside, so their end state is the
  same on every schedule and target. The course of a context ends with `endCtx`; an answer after it has no effect on it.
  `SameHashes` says that both machines compute the same `hash` and `mac`: no row names the function, and a program that
  sends a digest shows it. `SameKeys` says that each key the program makes in one run is the key of its counterpart in the
  other: a key store generates its keys, so they are input, like an answer. How else the two machines differ is no input.
  The policy binds what the program writes exact and the orders it states; an approximate operation with an `@error`
  bound keeps its bound under the policy and may differ between targets, so speed wins over sameness where the program
  wrote no exact form (SYNTAX.md 6.3). An answer without a bound (`@outside`) no deterministic text takes.
- **Attestation.** `compile a` is the image the verified compiler makes, `Verifies q h` checks a quote against a hash,
  `RunsImage m i` says that machine `m` runs image `i` from its measured boot on. A digest in a register is cut to a
  word, so no injectivity is assumed: a collision is a possible event, against an unbounded opponent, and an equal
  digest or tag is no authenticity (`Genuine`). After step E4 the attested machine has the whole promise.
- **Privacy.** `DifferentiallyPrivate ε law s`: for two values of the source `s` that differ in one record the law of
  the low outputs differs at most by the factor `e^ε` on every event; the checker decides that the releases of `s` stay
  within its declared `budget s`.
- **Confinement.** `Component E` ranges over modules, libraries and functions; `EffectsOf m ρ` are the effects their
  code executes (questions, device accesses, outputs, writes outside their own storage, transfers of authority);
  `Granted m ρ e` is what `m` holds when it commits `e`: arguments, what it created, what its declared imports give.
  Authority is held and never looked up, so a hostile dependency reaches no network, file, device or foreign memory it
  was not given. `ConfinedNonEmpty`: a refused program whose component acts without authority, and an accepted one that
  uses its own.
- Accelerator code needs no theorem of its own: kernels and the driver are forms and ordinary code of the program.

### 2.7 The trusted vocabulary, and how the statements bind

**`Ref` is the trusted vocabulary:** the state and the steps of machine A, memory as a map from locations to values with
owner, generation and label, contexts, questions and answers, and the authority each context holds. B states the same
guarantees over event graphs of its own. Every property of §2.2, `LowObservation`, `Erasure`, `TimeIsolation`, the
confinement of §2.6 and `BudgetsMet` are defined over these two machines ONLY, and the program runs on nothing else, so
no translation stands between a run and a guarantee.

**The declarations** (durations, budgets, limits, the recovery invariant, outside parties with their clearance,
channels, starting domains, selected rows) are read from the text itself by the trusted reader `Decl.ofText`; the model
supplies only the code a text elaborates to and the checker. An accepted program declares only in the listed forms
(`DeclsWellFormed`).

**Textbook implications**, each a proved theorem: `MemorySafe` implies spatial and temporal memory safety as usually
stated, `RaceFree` data-race freedom in the C11 sense, `NI` termination-insensitive noninterference in its two-run form,
`ToctouFree` that no effect depends on an answer older than its commit.

**Every conjunct is used.** For every conjunct of every safety property, every leg a program can break and every part of
`NI`, `Erasure` and `TimeIsolation` some program violates exactly it and is refused; replacing it by `True` makes a
theorem false. In the built goal these refuters are conjuncts of `CodeModel.NonVacuous`. For the legs of A and B
theorems in `Proofs/` exhibit them. **Open:** for the structural legs (entry bound, boundedness, closedness, closure of
an S image, where running past the end would trap though a processor decodes the bytes that follow, device tail, text)
the refuters are only asserted, and the clause kinds have none (G2). The unconditional pins of elaboration and site map,
the start leg of the model's own empty start and `Splits` of the program rules are definitions and need none.

**Starts.** All legs over A, all over B and the relational, probabilistic, progress, shares, determinism, composition,
effect, flow, answer and fault legs hold from every admissible start: any durable contents of the declared region
(`State.at`), any entry registers at the top label (`AdmissibleCtl`; no form hands a register over at a public label)
and any state of the timing cells (on B the start image `img`/`ua0`). The probabilistic ones and secrecy bind where §2
and §2.6 say (`faults = false`, `cpuFaults = false`; composition under both, since a fault may flip the word that
selects which message is sent). A crash restarts every context from an admissible or canonical control, free for each;
the timing cells carry over it. `NonVacuous` refutes the free-start legs alone: refused texts that keep every guarantee
from the empty start and read an entry register they never wrote. The loader of the model is judged apart
(`LoaderOkFreeCtl M.loadFree`). **Open:** these legs still speak of the empty start: the coupling of B to A for
`ScOnly`, the transport of determinism, site reachability; and that a run of A from another start is
an execution of B is stated and not proved.

**What earlier programs left.** Registers at a start or after a crash may hold anything, at the top label, with a bit of
its own (64) that no label of a text has. The relational legs compare runs with the same leftovers (`SameLeft`), so the
flow legs let no executed instruction read one:
- on A and B by a rule of the text (`Code.WritesFirst`): on every way from every entry, and straight on past every
  instruction, no register is read before it was written. A register the text never reads need not be written;
- on S by `SImage.ClearsFirst`: each register and the flags are clean, or only constants and comparisons of clean
  registers follow until they are (at most fifteen moves and one comparison at a start, before an exit call too). A
  thread that a call starts has the label of that call as its control and is clean as its parent is.

A transient run shows no leftover under rows 12 and 15 (`Code.WritesFirst.transient`, `transientB`,
`ClearsFirst.transient`), which every text with a label or key selects. In another text it may show one in a time or a
trace; this breaks no guarantee, since what the text itself holds is public and a result never depends on it. A
transient run does not end with its thread: past a stop or a change of domain it goes on in the code that follows with
the registers it has (`Instr.passable`).

**Faults** change a value and not its label; a hit word keeps the answers it came from on S, and A and B mark it
(`Ans.phantom`), so the currency legs bind on faulting runs on S and on fault-free hardware on A and B. Within the
declared envelope `FaultsMasked` says that a context sends, writes, creates, ends, passes, starts, compares and locks
exactly as without faults until it detects one. Every safety leg binds on the faulting run itself.

**Durable contents.** The first creation of exactly the declared region keeps what it finds, as a recreation does
(`State.keeps`, `KeepsAt`); any other creation zeroes. What is found has the label of the region the text creates, on S
too (`Taint.found`). Every creation that overlaps the region must keep it: same base, size, domain and kind, a label
never below the one before, over every crash (`CrashScoped`, on S `MemSafe`). Such a text selects row 11 and not row 8.
The recovery invariant is owed from every start whose contents satisfy it (`Decl.recoverFrom`, on S `CrashConsistent`),
and every other guarantee also from contents that violate it. No real start is lost: a later one stands on a crash
image, and from zero contents the invariant is demanded without a premise.

**What outside parties pass.** A cell an outside party creates belongs to its starting domain and has its clearance as
label. Its handles are placed after those the receiver holds (`State.given`), so it moves no handle that the program
picks by its place. A forced exit passes the handles of the victim before those of the forcing context, an outside
`preempt` exactly those the victim holds. A context forced out runs nothing more in its start until X6 brings contexts
that go on.

**Writes of devices.** Without row 13 a device write waits in a queue at its word (`devPending`): `drainDev` lands the
newest one and drops the others at the word, `drainDevTo` one named write, torn without row 11. Before that only an
outside read sees it, afterwards everybody. A stale value read after the drain, or a dirty line that overwrites a
neighbour, is not modelled: row 13 is coherence *and* visibility after completion. In B every drain names its write, a
write synchronises with its drain, and a landed drain ends an interval of `FreshIn`. An access and a landed drain at its
word race (`StepRace`), and against an erasure only accesses of contexts of the program count. After the program ended a
cell or a device lost its handle, the device may still write through one stale translation for each holder until its
flush (`StaleAllowed`, `StaleBefore`); under row 21 only where another party freed or quarantined the cell while the
device holds a handle. Every accepted text with a device or outside party selects rows 9, 13, 21, 22 and 56, so on it
none of this is taken: it stands in the legs so that hardware without the rows shows the violation. S has no step of
DMA: devices act there through the host, whose writes are coherent and immediate.

An outside write reaches every word of the pages its handle covers, whatever the layout of the cell; at the start of a
slot its record names the type and width of the slot, at a hole it is free and the leg marks it. **Open:** a host that
stops one thread without row 22, yet without giving its handles away, is not carried by the legs.

**What an image owns beside the program.** An image of S may need memory and calls the core text does not name. They
stand under every leg of S like the rest:

| Subject | Rule | Names |
|---|---|---|
| private memory (values without a register) | a region of a kind no cell of the language has, held by its thread alone: never granted, shared, made read-only, revoked or durable; ended by an operation of its own. Without rows 3 and `32c` no value of the program is kept there | `privateKind`, `finishPrivate`, `PrivateKept` |
| words of the locks | declared for each lock, zero at every start, in no region. A thread touches them only as the work on that lock: a locked instruction that writes nothing secret, after which it takes or releases the lock before any call or other operation | `CodeModel.lockMemory`, `SDecl.locks`, `OnLock` |
| memory of the file | whole pages that the file asks for; the loader maps them, zero, before the first instruction of every start, or the program does not start; private regions are placed there without a call. A part of it may serve every `alloc` of the program (`Pool`): it succeeds exactly when it fits, counted in powers of two, and no party's cell lies there; so its status depends on the program's own creations and releases alone and carries their label, not that of the parties. Each power has a zone as large as the room, so no gap is ever too small, and the memory kept is `top + 1` times the room. That the pool of A and B is that of the image is a premise of their legs and no assumption: `SRealises` discharges it for the first compiler, since it explains every run of the image under a hardware choice with this pool, and the end compiler owes the same. Whole pages (`allocP`) are mapped by the host, which has seen the requests of the parties; their status keeps the label of the whole shape, so a public `allocP` after a creation by a higher party stays refused, and so does every public allocation of a program without a pool | `CodeModel.ownMemory`, `CodeModel.pool`, `Hw.pool`, `Hw.Refuses`, `State.room`, `Os.loaded`, `OsOk.loads` |
| looking for an answer | one call tells whether there is an answer and gives it, and never waits; the outside chooses anew at every look and may never answer. Call `9` of the generic contract; the contract of a real kernel states its own registers | `SysIO.looks`, `SStep.miss`, `OsOk.looksAgree` |
| that an answer came | is public, for a question of any label, on A, B and S (`envIn`): a login that asks for a secret must be able to go on. What it said stays secret, and when a program asks or sends tells no secret either | `login_flowsKept`, `login_flowsKeptB`, `arrival_tells_no_secret` |
| waiting (call `0`) | only where the program itself may stand still: where a thread of S goes on for ever without showing anything, A has a fair run that shows the same and hangs in the same context. A look counts as waiting only while a question is open | `StallsAsA`, `AsksAsA`, `WaitsOutside` |
| open questions | asked more often in this start than answered; early and second answers count for the next question; a crash begins anew. An effect needs an answer that came after its ask. An image realises the runs of A in which answers come after their question, where the context reads them | `openAsk`, `Execution.OpenAsk`, `AnswersAsked`, `SRealises` |
| start of the two runs | both hold the same words in the durable region, whatever a former use of the disk left | `CodeModel.initOn`, `OsOk.persists` |
| memory limit | counts what the host gives away: the pages of the image and of every range mapped by a call, from the call until one asks the host to take it back. Whole pages of the size the contract states | `MemoryWithin`, `HeldMap`, `SysIO.pageBytes` |
| giving memory back (call `10`) | names one whole mapped range, never the durable one, after every region in it was freed or ended in happens-before; quarantined and revoked memory is not given back. Zero as answer: the stores of the thread have landed, the range is gone (an access traps) and happens before every later mapping there. The host may refuse, or keep the range and then maps nothing else there | `SysIO.unmaps`, `SysIO.drains`, `Os.leavesMapped`, `OsOk.disjointMaps`, `FreesFrom`, `STrace.Sync` |
| asking for the memory behind a range (call `13`) | maps nothing, gives nothing back and stores nothing. The host may refuse with any word but zero. Zero as answer: the memory is there (§7, field `backs`). An image asks for the place of a lock before its first use and does not use it after a refusal; that is a rule of its translation, not of the contract | `SysIO.commits`, `placeI` |
| a store and its arrival | are two accesses; the arrival is atomic where the store was, and comes before every later one of the buffer and every later step of the thread that leaves the buffer empty. A new mapping is a write of zeros. Accesses of no common byte do not conflict | `STrace.WritesMem` |
| erasure | at every end of a region, private memory too, each secret word was overwritten with zero after its store, in happens-before; later zeros make up for nothing. A store that itself writes zero under secret control is its own overwrite. A word only a fault touched is owed nothing. A thread that exits holds no secret in registers or flags; one forced out is cleared at its standstill, and the copy the host saved is the host's | `Erasure` on S |
| determinism | an address is compared by the mapping it lies in, and private memory is not compared | `placed` |

A call of S is judged by its number, its control and all argument registers (`Taint.args`).

## 3. The definitions

### 3.1 Text and meaning, and the base of every form

There is one way from a source text to its meaning:

```
source text --Parse--> forms (Lang/) --lower--> core text --A, B--> runs
```

`Parse` is the source-spanned parse relation of §2.1 over the grammar of SYNTAX.md; it is unambiguous. A form is a
constructor of one inductive family in `core/Core/Lang/` and has no machine of its own: what it does is what its core
text does. The base calculus of all forms is the core text: the instructions of `Trusted/Instr` with the declarations
and clauses of `Trusted/Decl`, executed by A and by B. Where a form of SYNTAX.md and the model disagree, the model is
changed first or the checker refuses the form by name.

### 3.2 Acceptance

`Accepted E` says that the checker of the model accepts the core text `E` in every declared configuration, decided over
the configuration space, so no configuration that is never built hides an error. It is a computed function of the text.

- `Local`: the rules of the language as a predicate on the text: types, ownership, lock ranks and wait ranks, units,
  provenance of outside answers, waits only on conditions, a stack bound, rows selected by name, the flow of labels,
  every partial operation guarded by a decided fact or an `else`, and every written clause valid through its
  verification conditions (§2.1). Data shared with a handler is accessed by the interrupted context only under the mask,
  and a lock shared between them is refused. `Local` is a predicate, not an algorithm, and is not claimed to be
  decidable.
- **What is proved of a checker `C`**, with `answer E` one of `accepted`, `refuted w` and `undecided c`:

  ```lean
  theorem checker_correct  : C.answer E = .accepted     → Local E
  theorem checker_explains : C.answer E = .refuted w    → Falsifies E w
  theorem checker_open     : C.answer E = .undecided c  → c ∈ conditions E
  ```

  `Falsifies E w` is a concrete witness of the violated rule: an assignment that falsifies a verification condition, an
  index out of range, a cycle of ranks, a flow from a high source to a low sink, an unhandled `else` channel with the
  answer that reaches it, a configuration that fails. `undecided c` names the condition and claims nothing about it.
  There is no `accepts ↔ Local`: with quantifiers and products no checker has it, and no guarantee needs it.
- **What a checker must at least decide** is a promise of use, stated and proved apart (`checker_minimum`): formulas of
  the class that SYNTAX.md 22.7 names, up to the sizes it names, are never answered `undecided`. Two checkers may differ
  above it, and a program that both accept means the same. How a checker searches is no part of the language or of any
  statement ([CLAUSE-SEARCH.md](CLAUSE-SEARCH.md)).
- **Every leg follows from `Local`**, not from the way it was decided. So the goal holds for the acceptance of the model
  and for every checker with `checker_correct`, the deployed one included (§8.4).
- A program whose clauses are true but whose invariants or measures are too weak for its conditions is refused with the
  failing condition.
- The checker reads only the text and the catalogue; never A, B or S, an image or a run.

### 3.3 The catalogue

Pinned, reviewed Lean objects in the repository: target tables, processors, translation, interrupts, devices, firmware,
interfaces of operating systems, float hardware, the loader. A program SELECTS rows by name and never writes one. A row
speaks of hardware and environment only, never of the program's functions, except through regions granted to it. The
rows of hardware and their selection are §2.4. Satisfiability is proved jointly for the rows a platform uses. Hardware
events in a run come only from rows. Foreign code in the same address space (`extern fn`) does not exist; in-image
bindings are ordinary Gabbro functions.

### 3.4 The ideal meaning `I`

Defined for every `E`, independent of the compiler and the image.

**No second machine.** `I` is the set of runs whose units are whole. A step of `I` is one whole unit of one context,
executed indivisibly at its linearisation point, or one event of the hardware or the environment (interrupt, fill or
drop of a translation, a reply, a crash, a delay). So the ideal meaning and the machines cannot disagree about what a
form does; they differ exactly in atomicity. A step carries the summed cost and time of its steps.

**Units.** A unit is a stretch of one context with at most one point visible to other contexts or the outside; `I` takes
the whole unit there. The order of source effects is pinned by the core text; where taking a unit at one point would
reverse a recorded effect against another context's effect, the others may take steps between any two steps of it. As
built (`WholeUnits`, `Trusted/Ideal.lean`), without a second run: if a hidden step of a context `c` and a step of
anybody else, before or after it, touch one word, then between the two lies a visible step of `c` or the end of `c`.
`RefinesIdeal` demands it of every run, wherever it stops. Every such run is, up to exchanging neighbours of different
contexts that touch no common word, one in which every unit stands in one piece and each context keeps its order
(`whole_contiguous`, for A, B and S). A stretch with several visible points, or without mover obligations (§3.6), is
several units.

**What the rearranged run is.**

| | Again a run | Differs in | Theorem and its premises |
|---|---|---|---|
| A | from the same start, with the same visible steps in the same order, the same steps of each context, the same state | time alone: durations, timing cells, what a transient run did. A clock reading shows the same number, so it is a run under some clock of the hardware | `implOf_contiguous`: steps inside their cells and starts of contexts not yet started (`stays_of_safe` gives them), no memory fault, units whole against write-backs too (`ImagesWhole`) |
| B | the same events with the same reads and citations, as an execution but for time | the clauses about time: a hidden tick exchanged with a reading would change what it shows | `ExecutionOfFrom.rearranged`: no memory fault, row 13 or 11 |
| S | from the same start, the same visible steps and the same steps of each thread, the same state for all a program can read | stale words of store buffers and the last quotient, seen only transiently | `SRun.rearranged`: rows 7, 29, 30, no memory fault; the outside keeps what it was given (`OutsideKeeps`) |

That units are whole is no demand of its own: the memory legs give it, since a hidden step touches only cells its
context alone holds (rows 24, 27, 30; on S also `SharedMarked` and `RegionsWhole`: a step that makes or ends a region
touches its words).

**Visible** is every step another context or the outside can observe: an atomic access, an access to a shared cell, a
write of the durable region, an effect that cites an answer, a wait, a question, a device access, and every step that
changes or reads the shape of the memory (allocation, release, grant, share, quarantine, revocation, protection, a start
and its refusal). On S a plain store into durable memory is hidden, and its drain and flush are visible
(`plain_durable`, `drain_shown`); a plain access stays hidden only while nobody else accesses the word, flushes its
line, or allocates or ends its region, and no window onto it is open. A step on a whole cell touches its extent, a
queued device write its word. The hardware's own steps (faults, transient runs, samples, noise, write-backs, evictions,
observations) touch none; other legs judge them. A crash and a restore end every context, a forced exit its victim, a
reset the context it restarts. An answer, noise, a write-back, a drain or an eviction may arrive anywhere inside a unit.

**An instruction over B** is an effect, a tick and a touch of one unit. It reads its domain's timing cell once, when it
runs: at its event, or without one at its context's next event. One that reads what arrived runs at its tick, with no
answer between the two; otherwise two executions with the same events could differ in whether it took the answer. The
tick charges that duration, the touch changes the state it finds. No execution is stuck on a pending part
(`CodeModel.execsB_pays`, `execsBFrom_pays`). Sequential consistency over B compares, for every context that is no
outside party, the threads of two executions without the ticks of instructions that read no answer; the threads of
outside parties are hardware that may buffer its stores towards itself, and what a context of the program reads of them
is compared in that context.

**Operations with several effects** have one transition for each: a question under a lock is acquisition, request,
arrival, continuation and release, with the lock held across them. The ARRIVAL of a reply is a visible event in global
order; only its consumption may wait. Handlers and interrupts that cannot be masked are cut by the same rule, and that
they are kept out of a context is proved from mask and ownership, never assumed. Every rule of `lower` names its units
and their mover proofs.

**Translation caches** are state: hardware fills a cell from a present entry and drops any cell at any time. The frames
of a revoked mapping are released only when no core caches a translation of the range; the shootdown over every existing
core (send, handler, acknowledgement) makes that true, never the release. No step clears another core's cache. `protect`
first narrows the table and records a pending token; the completion is enabled when no cell of the range is wider than
the table, and a cached cell grants more than the table only inside a pending narrowing. `map` takes only pages without
an entry and without a pending token, so no cached cell of the range exists and it needs no flush. Today the translation
engine of libAB proves its protocol (`translation_region_guarded`); the entries of X24 come with M₀.0c.

**Locks and atomics.** States carry owners, the ticket queue and the hand-over; acquisition is strongly fair. `seq_cst`
is truly sequentially consistent; `acquire`, `release` and `relaxed` have exactly their RC11 outcomes, with `po ∪ rf`
acyclic (no load buffering). On AArch64 and RISC-V the compiler puts a branch on the loaded register after every relaxed
load, failed relaxed exchange or relaxed read-modify-write that no ordering instruction follows before the next store;
both architectures order it before every later store, and no later pass folds it. It may be left out only where a lemma
over the target's order shows that `po ∪ rf` stays acyclic: where only stores to memory that is not atomic follow, or
where a branch or an address already depends on the value. On x86-64 it is free. A reads-from edge into a non-atomic
read of another thread is covered by a happens-before path, a lemma for race-free runs. An ideal run carries ONE witness
of reads-from, coherence and the order of `seq_cst`, neither one current value per place nor a plausible value per read.

**Authority and blocking** are part of the state: a stale handle or a revoked capability has no step, and an intended
wait names its false condition. An INTERNAL deadlock (a closed set of joins, locks or waits that only its members can
enable, a lone `await` that nobody can enable included) is distinguished from an outside party that does not answer.
Ranks exclude the first in every accepted program (§2.1).

**Scheduling.** Contexts the runtime schedules are dispatched by it, with a generic proof. Contexts that a program's own
scheduler dispatches are scheduled inside `I` by that code: `I` starves one exactly when that code does, and then it is
the program's logic. Once the code dispatches a context, executing the dispatch is an obligation of the language.
Obligations are defined at the current cut, before a choice can hide an eligible context.

**Outcomes** are a written value or reason, or a catalogue event. A failed run-time check is none: it goes on at its
`else`. No stop by logic, budget, check or visibility exists in `I`.
- `I.Determined E`: deterministic up to named choice points (order at synchronisation, answers, explicit choice forms,
  the witness above); every value comes from inputs.
- `I.Progress E`: every non-final state has a step or is blocked at a lock, an `await`, a join or an outstanding
  question whose condition is false, or by a HARDWARE DELAY, where `I` waits exactly as long.
- Units are split at every durability event; the crash state of `I` is that of the last boundary with a choice, within
  the persistence envelope, over the pending writes.

### 3.5 The implementation runs

The rules are those of A (`Trusted/Machine`, `Trusted/Code`) and, written independently, those of B
(`Trusted/Axiomatic`), over the core text. No rule is guarded: an access without a live handle, a race, a release of a
foreign object, an effect authorised by an earlier answer, a broken lock discipline is executed as the machine would and
shows as a broken leg. From `Local` it is proved that no run of an accepted program breaks one. Answers may still arrive
after every context of the program has ended; they change no control and are forgotten at a crash.

That two rules are wrong in the same way in two styles is the risk that remains; it is why A and B are written apart,
why every leg stands over both, and why `execsA → execsB` is a conjunct of the goal.

### 3.6 Refinement

`RefinesIdeal` is proved by reduction. The steps of a unit before its linearisation point are right movers and those
after it left movers against every step of every other context and handler, except on a timing cell, where the two keep
their order. A run that ends inside a unit maps to the ideal run with that unit taken when its linearisation point has
passed, and without it otherwise. For every run there is ONE ideal run, not one for each prefix. It keeps the contexts,
the choices and the memory; arrived answers are equal at every cut, and their consumption is tracked apart; visible
events have the same global order; no end, answer or effect is invented or swallowed. Authority is checked at the step
that uses it, before anything private is erased. For an image the theorem of the compiler (§8.4) reconstructs every
erased source effect in the ordered trace, with its value and legality; only machine steps without a source effect may
disappear. A crash is possible at every cut.

### 3.7 Progress and bounds

State and effect safety hold on EVERY run. On an unfair hardware history a delay caused by the hardware is the same
outside delay in `I`. `Hangs E ρ ι x`: on a run whose hardware history is fair, an open step of context `x` whose `I`
step stays enabled (weak), or is enabled infinitely often (strong, for lock acquisition), is never taken, nor ended by a
specified exit or cancellation. The promise is `¬ Hangs` for EVERY context. `ClassProgress` is proved in addition for
each progress class (`lock_free` also gives system-wide progress) and never replaces it.

What *advances* means as built: on every fair infinite run of A a started context that has not ended makes a
synchronising step (lock, join, spawn, end, send, question, passing a handle; a refused start is none) or waits for the
outside, directly for an answer or through a chain of locks and joins that ends there, unless the outside crashes.
Spinning on memory, or an exchange tried again until it is made, is no progress by itself, and a cycle or a join on a
context whose start was refused is a deadlock. That a context ends (`ends`, `terminates`) is owed for each, but one that
was never started because the environment refused it. In B progress is extension without a crash (`Axiomatic/Liveness`).
Fair runs exist from every state (`fairRun_exists`), and progress as a possibility follows (`goal_progress_possible`).
A context that looks at an open question again and again counts as waiting at each look; a livelock among contexts that
contains such a look is not reported by the progress legs. It breaks the legs about ends: in a fair run without a fault
or a crash from some step on, every started context ends that its text does not declare endless (`declare endless c`),
or from some step on it waits for the outside at each step, by itself or for one that does (`Finishes`, `FinishesB`,
`S.Finishes`). The translation writes the line for an entry whose head says that it may run for ever, and for no other.

Fairness is assumed of hardware and host only (row 19, `fairSched`): a context enabled at infinitely many steps acts at
infinitely many, a queued device write is drained, and every store reaches every context: the updates of a word have one
order for all contexts, that in which they reach memory, and no context passes over one for ever, so a word that is
written no more settles, for every context at the same value. On S this is the drain of the buffers, on A it holds at
once; B has no such order of its own, and the fair chains of B are those that have one (`Settles`). Where a bound `b` is
assumed, a store arrives within it: on B each one within `b` steps, on S one drain of the thread within `b`, so with at
most `D` stores waiting within `D * b`; S puts no limit on `D`. Over linked programs the delivery of each message on A
belongs to it as well, while B and S have it in their clauses about waiting. A kernel's scheduler is code and never
assumed.

`WithinBounds` compares cost, memory and stack of the run with the bounds of `E`. A bound of time holds only under a row
with a guaranteed duration; a `timed` block whose deadline the rows allow to be missed is bounded by its declared `late`
path.

### 3.8 Noninterference

`NI` is defined in §2.1. As built it is a leg at every observer level `ℓ`, over the runs of A and the executions of B
(`Axiomatic/Secrecy`): every one has a counterpart in the same set with every secret at `ℓ` zero, the same inputs and
the same timed observations. The observer is every outside party of clearance at most `ℓ`.

- *It sees*, each with the wall time at which it happens: the sends on channels whose level flows to `ℓ`, but declared
  releases (`declare release C CH`; a send marked as one elsewhere breaks the release leg and is seen); the questions;
  every change the program makes to a cell one of its parties holds, any cell if one of them is unconfined (writes,
  creations, erasures, ends, narrowed rights); every handle passed to one of its parties. Reads and clocks of the
  contexts of its own domains are timed in that domain.
- *Its inputs* are the answers up to `ℓ`, the writes of outside parties into cells up to `ℓ`, the crashes, and what a
  declared release or comparison tells it.
- *The host* on S keeps what it knows: in the second run it goes on from the answers it gave in the first, the secret
  ones included (`holding`). What it does later with its own answer is its own act, and nothing is assumed about it; a
  host that lets nothing depend on such an answer is the same host in both runs. What the program tells it is observed.
- *Allocation* is a function of the history of requests (context, size, kind, purpose, executability, owner, layout; the
  label is an immediate of the instruction and left out by decision). Two runs with the same history up to a request get
  the same answer there; an inserted request changes the history and decouples later answers.
- *Which answer is current.* An effect rests on a current answer when it is its context's last `take` for the question
  before the effect; for an outside context its newest received one, without a crash between. So an equal message last
  taken by another context never makes a stale one current.

**A login** tells one bit of a secret. With `declare reveal C N` the constant-time comparisons of context `C` reveal
their results, at most `N` between two crashes; the program may branch on them, answer and store, with a speculation
barrier (row 10) between comparison and branch. The result is an input every observer has, and the counterpart with zero
secrets takes the same results (`Hw.simulated`). So an observer learns of the secrets only the results of declared
comparisons; one made only transiently is a leak. The possibilistic and the timed legs say so of every login. The
probabilistic leg speaks of adversaries that pick a revealed result from what the observer sees, which covers the
hardware where the result is the same on all histories that look alike, as with a stored secret. **Open:** the
distribution of what a login against a drawn secret (row 17) shows. To compare distributions given the told results is
no answer: a drawn number the observer sees, compared with a stored secret, then has the secret as its only value.

## 4. Inside and outside — how TOCTOU is excluded without being named

- **Inside Gabbro** every state and every interference is known. Every condition an effect relies on is decided under
  the rely of the whole program (§2.1). A clause over current outside state cannot be written; only the data of answers
  appear in clauses. A stale decision that violates no clause, guard, effect rule or authority rule is logic.
- **Outside Gabbro** (operating system, files, devices, firmware, guests, memory the hardware changes) knowledge is
  valid only at the moment of the answer; the rely is arbitrary change, except a stability that a row states.
- Every answer carries the outside object and its generation, and this provenance flows through data, control, aliases
  and derived handles. An old answer is historical data: it never proves current authority, identity or a precondition,
  also not after being stored. As data it may be kept beside later answers only where the text says that it stays true:
  a random draw, and an answer to a question whose answers are items (`declare items q`: requests, lines, stored rows).
  An effect computed from any other replaced answer is refused (`AnswersCurrent`). Every identity, right, generation and
  precondition an effect uses holds at its COMMIT, across every object it touches: established in the same event through
  its own handle, or by a row's stability. For an asynchronous operation what was checked at the request is established
  again at the commit or proved stable through it. An effect whose authorisation rests on an earlier answer is refused;
  one that is revalidated atomically stays writable even when its choice depended on an earlier answer.
- An interface enters the catalogue only if every query goes through a handle the program owns and every precondition is
  checked in the same question; names are resolved only by operations that return a handle. `access` then `open`, a
  double fetch of guest memory, "check, act later" are not writable.
- Every property of an answer (type, range, layout, generation, what its row declares) is checked when it arrives, with
  an `else` channel that the checker demands. A row constrains only when and whether the outside answers.
- Stability of devices holds only under a typestate the language tracks (linear device authority, `lend` and `take
  back`); DMA addresses and lengths are capabilities of lent regions, never integers. Copies of inside state that
  hardware holds are invalidated by the language's own protocols before reuse.

## 5. What the model never contains

No assumption written by a program; no budget or hardware state that stops a run; no visibility stop (a wait has a named
condition); no foreign code in the same address space; no premise about a call, a provider or a register that is neither
a row nor a theorem. Unbounded recursion without a computed stack bound and allocation without a failure channel are
refused.

## 6. Build guards

Lean modules in `core/Core/Waechter/`, part of the package root, that fail the build of `core/`, with NO allow-list and
no ratchet:
1. `core/` depends only on Mathlib and its own modules; every module is reached from `Core.lean`; every file has fewer
   than 500 lines.
2. The checker is a computed function of the text: no definition the model of a goal theorem uses is noncomputable or
   replaced by other code, so acceptance cannot speak about the runs of a program.
3. Hash pins of the goal with everything it depends on, of the non-vacuity statements, of the clause statements and of
   the configuration of the guards; the safety properties of §2.2 depend on nothing of acceptance or refinement. A
   pinned statement of tier 1 has a satisfiability lemma. A pin moves only after its statement change was reviewed.
4. The guard of the goal, found by the shape of the type whatever the name: a theorem that ends in `GabbroGoal` has no
   premise and a closed model; `GabbroLegs` (every leg without `NonVacuous`, for a stage of the language too small for
   it) may be proved for every model with some property, and for a closed model without premise.
5. A form enters only with its case in one pinned theorem over the whole inductive family: that `lower` keeps its
   meaning (§8.7 item 2). `lower`, the checker and that theorem are total functions of the family, so a constructor
   without its rule, its check and its proof does not build.
6. No hardware or stop kind outside the catalogue.
7. No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `_zeuge`, `decide +kernel`, no witness modules.
8. Fast builds. `maxHeartbeats` 100 000, set in the lakefile, whose arguments the acceptance compares exactly; a scan of
   the sources refuses every `set_option` outside `Core.Waechter`, `decide` over anything but small finite goals,
   `simp`, `simp_all`, `simpa` or `simp?` without `only`, and `aesop` without explicit limits. Budget: every declaration
   under 2 s, every module under 30 s, a full build under 15 min with 12 threads; the acceptance reads the times, above
   30 s is a finding, above 120 s red. Proofs go by structure, never by evaluating programs, strings or large terms. The
   scan is lexical; what macros of imported libraries expand to is caught for soundness by the axiom audit and the
   tier-1 audit, for speed it is open work.
9. Trusted size: tier 1 is exactly the modules under `core/Core/Trusted/` outside `Proofs/`, minus tier 3
   (`trustedBaseModules`, `trustedHardwareModules` in `Core/Waechter/Package.lean`). The guard counts their lines and
   fails above `trustedBaseLimit` and `trustedHardwareLimit`; these two constants are the only place where the sizes are
   stated, and they equal the measured value. They rise only when a core instruction, a declaration or a leg of §8 needs
   trusted text, or a verified finding does. For the audit of dependencies theorems are leaves, but their lines in a
   listed file count, so proofs live in `Core/Trusted/Proofs/`.

**A new constructor keeps the build red until its complete rules, its jointly satisfiable premises, the preservation of
the pinned guarantees and the approved diff of the semantics exist.** No guarantee rests on a translation rule (§8.7
item 3). For the functional meaning a wrong `lower` must be wrong in the same way as the meaning beside it to survive.

## 7. Trusted base and honest limits

The promise assumes exactly four things: the user's program logic, the Lean kernel, the selected hardware rows, and the
declared contract of the host operating system of a hosted program. There is no fifth. No limit of the language is
restated as one of the four; every other limit named anywhere is open work of the model.

**The duties of platform and host.** What a run needs beyond the program is a row the text selects, a field of the
contract of the host, or an obligation the start code proves; the goal quantifies over all hardware and hosts that meet
them, so none is said only in prose. The table names those that `core/` still leaves to its comments; step D puts them
in their place. The fields that exist stand in §2.4 and §2.7.

| Duty | Place |
|---|---|
| memory that is not shared, registers and flags are written and read by nobody and nothing outside the program, by whatever way (another program, a debugger, the system, a file such as `/proc/self/mem`, also one the program itself opens), and no counter of the execution is shown | bare metal, row `noUndeclaredAccess`; hosted, the field `noPeek` of the contract, a plain assumption: nothing tests it, at the start or later |
| no foreign handler runs in a thread, none is stopped alone | row `noSignals` |
| the image is mapped where its file says, with nothing of the host there, and zero where it asks for memory; for the place of a lock this gives the address, and call `13` the memory | field `loads` (`OsOk.loads`) |
| a call keeps the registers and flags the contract names; a signal may end a blocking call with `-EINTR` unless `noSignals` | fields `keeps`, `signals` |
| a stop has happened and a window is closed before the call that asks for it returns zero | field `closes` |
| the host reads and writes only the ranges a call names, answers `-EFAULT` or a short count outside mapped memory, and stores an answer word by word | field `touches` |
| no access to memory that the host gave fails for want of memory, until this start ends or the program gives the range back. Given is a range that a mapping call returned, one for which call `13` was answered with zero, and what the file asks for beside the places of locks. That the host ends the whole program is no failing access | field `backs`; S has no image of such a failure yet, which is open work |
| what a party did before it hands memory over is ordered before the hand-over | hosted, field `ordered`; bare metal, rows `dmaCoherent` and `messageOrdered` |
| the only bus masters are the declared ones | hosted, field `masters`; bare metal, the start code proves that it denied every requester it does not own (LOW-LEVEL-SYNTAX-PLAN §4.12) |
| durable memory is changed only by the program, also between two starts; a write-back is durable at once | field `persists`, row `persistAtomic` for eight bytes at once |
| what a call shows: the number and the ranges, the arguments, never the payload of an output | field `shows` |
| the host guards its own entries against speculation it was led into by the program | field `entrySafe`; bare metal, row 12 |
| x86-64 runs the instructions an image uses as its model says (order of memory, free bits after `div` or a hash round, traps of non-canonical or unmapped addresses, what a transient run may show) | tier 3: machine S for the bootstrap, the table `HardwareX86` for the end compiler, one of them after step E2 (§8.4) |
| a declared device stays within its window | row `confined`; that it works as its program says is no assumption |
| an attestation key certifies only fresh keys, the store of the unit is its own | the row of the attestation unit |

What an accepted program can never do is nobody's duty: a division by zero (`#DE` ends every thread on S), a window onto
the durable region and instruction addresses that do not increase are excluded by the checker or by the theorem of
`translate`. How declarations are read (a repeated scalar line takes the last, lists accumulate, every `recover` line
must hold, a first word that only looks like `declare` is refused, printable ASCII, no open comment) is the definition
of `Decl.ofText` and `Decl.TextWords`.

**What is trusted**, in two tiers that a guard counts (§6 item 9):

| Tier | What one trusts it for | Text |
|---|---|---|
| 1 | every guarantee, and what a core text means | the Lean kernel; A and B, the shared `Event` and `Instr`, `Goal`, the declaration reader `Decl` and the reading of a core line: the modules under `core/Core/Trusted/` outside `Proofs/`, exactly the import closure of the goal minus tier 3. Modules a later step brings into the goal wait in `core/Core/Staged/` and are trusted only once moved |
| 3 | that the hardware behaves as described | the HARDWARE rows (`Platform/Hardware`), the device rows and S (`Platform/S`), later the tables `Hardware T`. No processor is verified. For a declared device only its confinement is assumed (row `32c`), never that it behaves like the program of its class (§8.6 item 2) |

Not trusted in any tier: the forms, the parser, `lower`, the checker, the compiler, whatever computed the bytes, and
every proof, since each is proved against the texts above. Until step E4 the deployed bytes are not covered, and no
document says they are.

**Physical limits.** The promise covers every effect the semantics records. What is physical is excluded only by rows 24
to 27 (§2.4); a copy of a word that has left memory no erasure reaches. What these rows are worth is a theorem
(`guarantees_until_row_break`): without rows 18 and 24 to 27 the guarantees of A hold for every part of a run up to the
first undeclared write, foreign mapping, changed image, restore or fork, and a step that only looks costs none of them,
so only secrets depend on nobody looking. A fault the hardware reports is an event of its row and is handled; one that
it neither corrects nor reports is outside the promise, except in the part a program protects (§2.5).

### 7.1 Architecture of tier 1

`core/Core/Trusted/` holds everything a reader must trust for the guarantees (proofs only in `Trusted/Proofs/`), imports
nothing but itself and Mathlib/Init, uses only Lean's three standard axioms and contains no runnable code (no `main`,
`IO`, `#eval`, `partial`, `unsafe`, `extern`, compiled table).

- **Base machine A**, operational (`Machine`, `Properties`, `Properties2`, `Reach`, `RunGuarantees`, `Code`).
- **Base machine B**, axiomatic (`Axiomatic/`): a run is a finite event graph with program order and synchronisation,
  and every guarantee is a statement over it.
- **Shared texts**: `Event`, `Instr` and `Platform/Hardware`.

The core of B (`Vocabulary`, `Execution`, `Memory`, `Control`, `Flow`, `Consistent`, `Thread` and its parts) imports no
module of A, and A none of B. B's comparison modules (`Behaviour`, `FlowB`, `Sites`, `ComposeB`, `ProbB`, `Liveness`,
`Secrecy`, `Reach`, `IdealB`) read definitions of A or of `Runs`, so a mistake in `Machine` or `Properties` can reach
those legs: the claim of independence covers the cores.

A and B are small, safe abstractions, at most an abstract processor (contexts, cells with handles, accesses and fences,
locks, questions and answers, domains, a clock, durations, keys), with nothing low-level and no program logic. A
definition of them changes only for a core instruction, a declaration or a leg that a step of §8 names, and every change
is red until a deliberate new pin. The legs and their modules are listed in
[PLAN-TRUSTED-BASE.md](PLAN-TRUSTED-BASE.md).

### 7.2 What machines the model covers

**A and B are neutral.** They name no architecture, vendor, instruction or register, and fix no size that differs
between machines: the width of an address, the sizes of pages, the number and kinds of processors, the memory nodes
and what the clocks promise are parameters of the hardware (`Hw`), bounded or named by rows. A concept enters A and B
only when it has the same meaning on every architecture that has it; the way one architecture does it is a row or an
entry of its platform table (tier 3), never a rule of A or B. A program that selects no row naming a target is
`TargetNeutral` (§2) and means the same on all of them.

**S serves the bootstrap.** S describes x86-64 as far as the translation of §8.7 and the safety of what the bootstrap
runs need it. A feature of servers, accelerators or other architectures enters A and B as a neutral concept and the
platform tables as a row; it enters S only when a translation rule uses its instruction.

**Every feature has a class.** What a program, a driver or an attacker can notice of a supported platform is exactly
one of: a **form** (the language has a form for it, with rules in A and B and in the target), a **row** (a named
ability or promise), **compiler** (only the compiler uses it, and no program can tell), or **refused**, with the
reason. Adding a platform compares its table with the vendor's feature list. A feature without a class is open work of
the model, never a silent assumption. A row of the table that `core/` has no rule for yet is refused by the checker by
name.

| | Concept in A and B | Class |
|---|---|---|
| Address width | a parameter; the checker's limit on memory follows it; room for every accepted size is found, a theorem, up to the bound the row states; above it a refused allocation is a typed failure | row |
| Page sizes | a parameter with one or several sizes | row |
| Memory nodes (NUMA) | a node is a name on a memory domain with its own limit; the node changes no result, a theorem, only time | form |
| Memory that fails | an uncorrectable error is an event of the holder: no word of the page is read, the holder ends or handles it; the loss of a node is the same for all its domains | form |
| Memory added or removed | a node appears; it leaves only after its domains gave it back | form |
| Attached and pooled memory (CXL) | for one host a node; durable, a durable domain; shared between hosts, outside memory | row |
| Clocks | whether clocks of different processors agree; without the row a value is compared only on the processor it was read on | row |
| Kinds of processors | abilities belong to a set of processors, and a context that uses one runs only there | form |
| Processors that leave and return | their contexts end or move first | form |
| Shared units (siblings, links, controllers, caches) | part of `partitioned`; else a channel the time legs count | row |
| Frequency and power states | row 37 `fixedFrequency`; a text with a secret that does not select it names the channel open (§1) | row |
| Data-independent timing mode | row 5 `dataIndependent`; a text with a secret that does not select it names the channel open (§1) | row |
| Machine checks, interrupts that cannot be masked | an event with an owner, or the end of the run | form |
| Interrupt levels and priorities | handlers of a higher level interrupt lower ones, locks lend priority, a bound on every response | form |
| Devices that vanish | reads give any value, open work never ends; waits end with a failure, and lent memory returns after the translation unit has cut the device off | form |
| Virtual functions and queues | each a device of its own with its own translation | form |
| Shared address spaces, devices that reach each other | loans, with the rules of DMA | form |
| Remote memory access (RDMA) | the remote host is an outside party that holds a loan | form |
| Several accelerators | each a holder; collectives are library code over loans | form |
| Confidential guests | the host is hostile: its memory and answers are outside; private and shared pages, attestation | form |
| Update and move of a running program | the state is handed over by a protocol; a snapshot that runs twice is excluded by `noRestore` or is a declared fork | form |
| Several hosts | hosts are parties; agreement is library code with its own invariants | form |
| 32-bit targets, protection without translation | the address width is a parameter, and a protected range takes the place of a page | row |
| Memory types | two kinds from the creation of a cell, normal and device; only the fences `before device` and `after device` order between them; write-combining memory is device memory whose stores may merge and wait until a fence | form |
| Streaming stores | no program sees them: the compiler uses them inside one whole copy that ends with their fence, and proves the copy equal to plain stores; one store of 16 to 64 bytes to a device queue is a form | compiler |
| Accesses of different widths to one place, unaligned accesses | two unordered accesses that overlap in different ranges race, atomic or not; unaligned data is accessed in parts and never atomic | form |
| Spurious, lost and merged interrupts | a handler starts whenever it is not masked, early, twice or without a cause; only progress uses `lineDelivered`, at least one delivery after the last raise | form |
| Order of device writes and their interrupt | the interrupt orders nothing; order comes from a flag the device releases, from a register read and `after device`, or from the row `messageOrdered` | form |
| Page faults of devices, memory that migrates between processor and accelerator | the move changes no value, only time | form |
| Reset of a hung accelerator | its work ends with a failure, its loans come back | form |
| Time taken by the layers below (firmware, hypervisor) | a bound of the row; without it time bounds do not hold | row |
| Watchdog | resets the machine unless it is served in time | form |
| Observation of the memory bus, encrypted memory | with the row the bus shows addresses only, without freshness unless the row says so | row |
| Caches written by devices (DDIO) | a channel between tenants, part of `partitioned` | row |
| Interrupts delivered to user programs | the interrupt form without the kernel | form |
| Storage by zones, flush and forced writes | writes append in a zone; durable only after a flush | form |
| Known errors of a processor | a table per model; the compiler avoids them or refuses the model | compiler |
| Memory tagging, shadow stacks, pointer authentication | defence in depth, never a premise | compiler |
| Programmable logic (FPGA) | a device with a declared program; loading one is a loan | form |

Refused: transactional memory (its fall-back is a lock), new microcode in a running processor, memory before its
controller works, exact cycle counts, protection keys (a type holds the right), machine code a program writes itself.

No entry costs run time in a program that does not use it. The step in which each comes is that of its extension (§8.1);
the 32-bit targets come after x86-64.

## 8. Building it — the one plan of steps

This is the only plan of steps; other documents name its steps and add none. Rules:
- `core/` is the only Lean package and is proved from its own definitions alone. Older work enters as a copy rewritten
  onto them, with its statement reviewed.
- `core/` is green at every commit, so a constructor enters only with its rule, its check and its proof.
- A step is done when its gate is met on `dev`: the theorems build on the standard axioms, the guards are green, and a
  step that adds a conjunct to `GabbroGoal` has it in the goal. A part that no goal leg reads does not count as done.
- No size or date is given for a step before the step it rests on is measured; what is built is measured by its gate.

**The model.**

| Step | Builds | Rests on | Gate |
|---|---|---|---|
| **H Hygiene** | tier 1 holds definitions and statements only; every trusted module stands in exactly one list and in the import closure of `Goal.Statement`; no hardware definition known to be false | — | the guards of §6 |
| **M₀.0a Minimal language** | constants, arithmetic, branch, bounded loop, allocation, typed load and store, free, send, receive, end: forms, meaning, `lower`, `accepts`, an invariant over A and one over B | H | every leg of A, B and S for every accepted text, except `NonVacuous` |
| **M₀.0b Every step kind** | one thin form for every step kind the minimal language lacks: grant, share, spawn, join, locks, clock, persistence, devices | M₀.0a | `goal_satisfiable : ∃ M, GabbroGoal M` with the programs of `NonVacuous` in this syntax |
| **P Probe** | a first `translate` and a first `confirm` for the instructions of M₀.0a, without proofs, and one function of about 200 lines | M₀.0a | the Lean kernel checks `translate f = bytes` and `confirm f c = true` each within the limits of §6 item 8; time and memory per line are recorded. If it fails, the representation of code, bytes and certificate is changed before T1 to T3 are designed |
| **D Duties** | the fields of the host contract, the rows and the obligations of the start code of the table in §7 | M₀.0b | no duty of §7 stands only in a comment of `core/`; the legs over S take the contract as a hypothesis |
| **M₀.0c State** | the extensions that change the state of the machine, each in a thin form (§8.10), and the crypto leg in its general form (§8.9), in five parts (below) | M₀.0b | after each part every leg proved again for the whole family, and `goal_satisfiable` with one program for each new step kind; after the last no instruction adds a component to the state or changes the shape of an event |
| **M₀.3a Clause core** | terms and clauses, numbers without width and recursive functions (X35), `same` (X19), their meaning, `confirm` for certificates with one step for identities of products and of `^` (SYNTAX.md 22.7), a computed search within a stated number of steps | M₀.0a | `checker_correct`, `checker_explains`, `checker_open` for clauses (§3.2); a certificate that `confirm` takes makes the clause true |
| **M₀.1 Forms** | the forms of SYNTAX.md as one family read by its grammar, in six groups (§8.1): values and functions, memory, concurrency, system, accelerators, secrets and protection | M₀.0c, M₀.3a | `lower_correct` for the whole family, group by group; `parse` round-trips |
| **M₀.1L-a Function views** | items 1 to 10 of §8.8 | M₀.1, groups 1 and 2 | probes: a sorting function, a parser, a tree changed through a returned borrow |
| **M₀.1L-c Views beyond functions** | item 11 of §8.8 | M₀.1L-a, M₀.4 | probes: a counter under a lock, then durable with a crash; a driver with a ring of descriptors; a reduction on lanes; a small kernel in which a process gains a right it did not hold at the start only after its own input came out equal to the secret stored for that right, and learns nothing of that secret but the outcome |
| **M₀.2 Fragments** | every form lowers into a fragment with its interface: registers, handles before and after, steps it may emit, points it marks | M₀.1 | no form inserts a check the program did not write |
| **M₀.3 Checker of the model** | `accepts` as a computed function of the text: types, ownership, labels, ranks, clauses, static bounds, reach, sessions | M₀.2 | the three theorems of §3.2 and `checker_minimum`; the cost theorems of §8.5 |
| **M₀.4 Preservation** | one invariant of the state of A kept by every instruction, outside step, crash, fault, transient run and noise; one over the executions of B themselves, since B admits executions that are no reading of a run of A | M₀.3 | every leg about one run, over A and over B, from `Local` |
| **M₀.5 Relational and liveness legs** | noninterference by unwinding, refinement, progress from ranks and fairness, sequential consistency, portability, determinism, probability, composition (X23), the rows and settings for time (X21, X25) | M₀.4 | every other leg from `Local` |
| **G2 Clause kinds** | every clause kind is refused in some program | M₀.3 | a conjunct of `NonVacuous` |
| **G3 Two runs** | `Erasure` and `TimeIsolation` over pairs of runs | M₀.5 | conjuncts over A and over B |
| **G4 Bounds** | stack depth from the return stack, cost, and memory of a domain: no entry of a domain begins unless its memory is there (`memory:`, `ready:`), and an allocation of at most what is left in the pool succeeds | M₀.4 | legs of A and B |
| **G5 Ideal run** | `I.Determined`, `I.Progress` | M₀.5 | conjuncts |
| **G6 Modules and attestation** | modules, parts of a program with their interfaces (X34), measurement; the linking theorem (§8.2 item 5) | M₀.5 | `gabbro_attested`, `gabbro_confined`; parts accepted against interfaces make an accepted whole |
| **M12 Closing** | every row of the table of §2 but the last is stated and proved | all above | `GabbroGoal M₀` for the whole language is among the theorems the acceptance measures |

**From the model to the deployed bytes** (§8.4 has the theorems).

| Step | Builds | Rests on | Gate |
|---|---|---|---|
| **T1 `translate`** | one rule for every core instruction into instructions of S, calls and frames included | P, D, M₀.0c part 1 | the simulation of line 6 for every text whose runs of A keep the legs about one run; `translate_whole`: the equations of the functions, with the table of their addresses, give the equation of the image; a form without a rule is refused by name |
| **T2 `confirm`** | the whole certificate: types, ranges, loop invariants, loans, clauses | P, M₀.3a, `Local` of M₀.3 | `confirm_correct`; `confirm_whole`: `true` for each function and for the parts that belong to the whole program (depth of the stack, order of locks, rows) gives `true` for the program |
| **T3 C1** | the first compiler in Gabbro: parser, `lower`, exporter, `confirm`, `translate`; x86-64, no GIR, no optimisation; written in groups 1 and 2 of M₀.1 and the calls of the host (X22) | T1, T2, M₀.1L-a | `c1_computes`; the kernel has checked `translate C1 = bytes` and `confirm C1 c = true`, each once, function by function; C1 writes its own core text and bytes again |
| **K Checker** | the end checker in Gabbro: free search, then `confirm` or a counterexample; no GIR | T3, M₀.3 | the three theorems of §3.2 for the program and for its bytes (`checker_deployed`) |
| **E1 GIR** | GIR, its meaning over A and over B, lowering from core text and the facts of the checker, every rewriting pass ([MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md)) | M₀.2, `Local` of M₀.3 | the theorem of every pass, once and for every target |
| **E2 Table of x86-64** | `HardwareX86`, encoding, emission, and its link to S | E1, T1 | `emit_ok` for the table; `hardwareX86_in_S` |
| **E3 End compiler** | the end compiler in Gabbro, the language server and the build with it | K, E1, E2 | `gkomp_computes`, `gkomp_correct`; the speed of its code is measured against the programs of `tests/` |
| **E4 Deployment** | the end compiler, compiled by C1 and then by itself | E3, M12 | `compiler_deployed`, `gabbro_promise`; the acceptance ties the files on the disk to the bytes of the statements |
| **E5 Further targets** | the tables AArch64, RISC-V, accelerators, one at a time | E2 | `emit_ok` for each; no other proof changes |

**Critical path.** H → M₀.0a → M₀.0b → M₀.0c → M₀.1 → M₀.2 → M₀.3, from there two arms of which the longer decides:
M₀.4 → M₀.5 → M12 → E4 and T2 → T3 → K → E3 → E4, with E1 → E2 beside the second. The clause core M₀.3a rests on M₀.0a
only and must be done before M₀.1; P runs beside M₀.0b, D and T1 beside M₀.0c and M₀.1. The state comes before the forms
because every later proof goes by cases over the state and its steps; what enters the state late is proved twice.

**Parts of M₀.0c.** Each is green by itself: (1) calls, X5, and `choose`; (2) keys, §8.9 with X20; (3) contexts, X6 with
X26, X7, X8, X9, X14, X21; (4) memory, X4 with X18, X13, X15, X16, X24, X27, X28, X30; (5) scopes, X12. After part 1
step P measures once more, with calls and frames. The checker of part 2 decides that a revealed cell holds the value of
its function by comparing terms along a body without loops; M₀.3a brings the general case. T1 begins after part 1 and
gets a rule for an instruction of another part only when a program of the bootstrap uses it.

**Groups.** M₀.1, M₀.2, M₀.3 and T2 are done group by group (§8.1); a group needs the parts of M₀.0c its forms use. C1
and K need groups 1 and 2 and of group 4 the calls of a host, so T3 and K begin before the other groups end, and the
gates of M₀.1 to M₀.3 are met with the last group.

**Where the two arms meet.** T1 and E1 are proved for texts whose runs keep the legs about one run. That a text with
`Local` is one is line 3 of §8.4, so lines 9 and 11 are complete with M₀.4, and the legs over an image with M₀.5.

"Gabbro is verified" may be said after E4. After K the checker is known to accept only what is `Local`; that `Local`
gives the guarantees is known after M12.

### 8.1 Extensions of the core and devices, each with its step

Every extension of SYNTAX.md 23.2 has its place here. *State* means that it adds a component to the state of A and of B
or widens one, *event* that it changes the shape of an event.

| Extension | Step | | Extension | Step |
|---|---|---|---|---|
| X1 layouts | M₀.1 group 2 | | X19 cells compared | M₀.3a |
| X3 bits, signs, products, rounds of ciphers and hashes | M₀.1 group 1 | | X20 released loan | M₀.0c: `reveal` lowers the label of the cell itself (§8.9), so an ordinary grant carries it |
| X4 access of 16 bytes | M₀.0c (event) | | X21 settings for a part of a run | state in M₀.0c, its legs in M₀.5 |
| X5 call and return | M₀.0c (state) | | X22 arguments of the outside | M₀.1 group 4 |
| X6 interruption | M₀.0c (state) | | X23 ends of a key | M₀.5, with composition |
| X7 sleep on a word | M₀.0c (state) | | X24 entries of a translation | M₀.0c (state) |
| X8 richer locks | M₀.0c (state) | | X25 what a load may see | M₀.5 (a row) |
| X9 grace period | M₀.0c (state) | | X26 levels of interrupts | M₀.0c (state): the mask of X6 is a level from the start |
| X10 floats | M₀.1 group 1, over `choose` of M₀.0c | | X27 parts that come, go or fail | M₀.0c (state) |
| X11 vectors | M₀.1 group 1 | | X28 lists that are handed over | M₀.0c (state) |
| X12 scopes and groups | M₀.0c (state), forms in group 5 | | X29 faults of a run | M₀.1 group 6 |
| X13 kinds of memory | M₀.0c (state) | | X30 rights without bytes | M₀.0c (state) |
| X14 modes | M₀.0c (state) | | X31 contexts a run chooses | M₀.1 group 3: its parts are in the core |
| X15 durable ranges | M₀.0c (state) | | X32 copies by a driver | M₀.1 group 5 (a row) |
| X16 cells in cells | M₀.0c (state) | | X33 start of a program | M₀.1 group 4 |
| X17 bounded results | M₀.1 group 1, over `choose` of M₀.0c | | X34 parts of a program | G6 |
| X18 special stores | M₀.0c (event), forms in group 4 | | X35 meanings | M₀.3a |
| | | | X36 a device in memory | M₀.1 group 4 |

The devices are programs of libAB (§8.6 item 2) and enter with group 4, those of accelerators with group 5: DMA engine,
serial, network and block device, the translation engine for the IOMMU and for the MMU, interrupt controller, timer,
power controller, random source, measurement unit, persistence unit, performance counter, watchpoint unit, scrubber,
flush unit, vCPU, microcode unit of a boot, secure monitor; command processor, group barrier, ray tracing, texture,
matrix, video and unpacking unit. All their accesses and those of the processors are events of the one memory graph,
each through a handle.

### 8.2 Contracts on function values and module interfaces

A call whose callee is a value (a function stored in data, a callback, the entry of a loaded module) is checked against
the contract of the value's TYPE, and the checker decides that every function that becomes such a value fulfils it.

1. **Type.** It carries the signature, `effects`, `costs` and a contract: `requires` over the parameters, `ensures` over
   parameters and result, in the clause language. A missing clause is `true`; nothing is derived.
2. **Conformance, decided.** `&f`, and every export of a module against an interface, is accepted exactly when the
   signatures fit, `effects(f) ⊆ effects(T)`, `costs(f) ≤ costs(T)`, `requires(T) ⇒ requires(f)` and `requires(T) ∧
   ensures(f) ⇒ ensures(T)`; the implications are decided as clauses, one left undecided is refused as that. The same
   relation decides `spec`/`impl` and `dyn`; there is one in `core/`.
3. **Call.** An indirect call takes the obligation `requires(T)` at the arguments and the assumption `ensures(T)` at the
   result from the type of the callee expression, never from the contract of the enclosing function. The rule of `callr`
   (§8.10) proves that the callee starts in a state with its own `requires` and the caller goes on in one with
   `ensures(T)`.
4. **What does not cross.** A function whose contract needs a held lock or an interrupt context is no value; lock ranks
   cross only a module interface. Everything else of the callee (memory, races, effects, costs, isolation, flows) holds
   as for a direct call.
5. **Module interfaces** (LOW-LEVEL-SYNTAX-PLAN §4.9) list for every export a function-value type and its lock rank, and
   the invariants, regions and device values that cross. A module is accepted if every export conforms, the loading
   program against the types alone. The linking theorem of G6 says for every order of loads, updates and unloads of
   genuine modules that every call into an export satisfies the contract, whichever conforming module is loaded.
6. **Not empty.** For each: an accepted unit that calls a stored function value with a contract that is not `true`, a
   host and a module over such an interface, and a unit refused because an implication of `&f` fails.

`callr` comes with M₀.0c, the type with M₀.1, the decision with M₀.3, item 5 with G6.

### 8.3 No memory error escapes the goal

`MemorySafe` speaks of allocations and accesses of the core text. What the language could release, reinterpret or reach
below that granularity would be invisible to it. Therefore every class of memory error is a violation of a `Ref`
property, and `lower` allocates at the granularity the language offers:

1. **Slots are cells.** Every slot that can be released is its own allocation: `alloc` and a generated `insert` create
   it with a fresh generation; `free A[i]`, a generated `remove` and `reset` free it; every access through an index or
   pointer into it goes through its handle. A busy mark that steers no step is no release.
2. **Indices and pointers carry their generation**, a ghost without a word at run time. The checker decides that none
   outlives its slot, across functions and aliases, and refuses a use it cannot place; `lower` maps the value to the
   handle, so a stale use the checker missed breaks `MemorySafe`.
3. **Frames and scope regions are cells.** A place of a frame whose address is taken and a scope region are allocations,
   freed at every exit. No handle, index or pointer into them survives. The stack depth is decided and fits the declared
   stack, so an overflow is no run of an accepted program.
4. **Carriers without releases** keep every slot live for their lifetime; new contents are an ordinary write. Memory is
   released only by items 1 to 3, the release of a region and quarantine.
5. **Typed memory.** A cell carries the layout it was made for, an access the type and width it uses at its offset, and
   both must match (`memorySafeAt`). A layout is well formed (`LayoutOk`): defined at slot starts alone, interior words,
   padding and untyped fields are holes, every slot has a positive width and ends inside the cell. A part of a slot is
   written without touching its other bytes (`Bytes.Ok`). Reading a variant under another case or a slot under a foreign
   type or width breaks `MemorySafe`; a layout with `wire` is the only way to read bytes as a type.
6. **No undefined contents.** An allocation starts zero.
7. **Code is not data.** While a region is executable no context holds a write handle to it (`make executable` revokes
   them first), and a write through any handle breaks `MemorySafe`.
8. **Every accessor is seen.** Accesses of processors, devices, DMA and accelerator lanes are events of the one memory
   graph, each through a handle of its actor; memory from outside enters as a region with its extent, never from a
   number.
9. **No assumption that pointers are distinct.** A function that needs it states it as `requires`, decided at every
   call, across a link too; without it a writable pair that may share a root is refused. `noalias` comes only from
   decided facts.
10. **Not empty.** For each item an accepted unit that uses the form, and a run that makes the error and breaks
    `MemorySafe`, which only the checker excludes.

Items 1, 3, 5 and 7 come with the memory group of M₀.1 and M₀.0c, 2 and 9 with M₀.3.

### 8.4 The chain from source text to deployed bytes

Each line rests only on lines above it, so there is no circle, and the output of each is the input of the next, so there
is no gap. None of them is checked per output. `F` are the forms of a source, `F'` is a full text of them (§8.11 item
1), `p` is `lower F'`, and a certificate `c` names `F'`.

| | Theorem | What it says | Rests on | Step | If it were false |
|---|---|---|---|---|---|
| 1 | `parse_correct` | the parser returns `F` exactly when the text stands for `F` (`Parse a F`); otherwise it reports an error with its place | grammar | M₀.1; for the programs T3, K, E3 | a program is checked and compiled that is not the one that was written |
| 2 | `lower_correct` | the core text of a form does what the form says; labels, contracts and bounds pass unchanged; full texts of one `F` have one core text up to clauses | 1 | M₀.1, M₀.2 | a program computes something else than its forms say; no leg breaks |
| 3 | `legs_of_local` | every leg over A and every leg over B holds for each text with `Local` | A, B, the rows | M₀.4, M₀.5 | a guarantee is wrong |
| 4 | `checker_correct`, `checker_explains`, `checker_open` | §3.2, for the acceptance of the model; with line 3 this is `GabbroGoal M₀` | 3 | M₀.3, M12 | a program without a guarantee is accepted, or a right one is called false |
| 5 | `confirm_correct` | `confirm p c = true → Local p` for every certificate `c`, whoever found it | clause core | T2 | as line 4, for C1 and for what K accepts |
| 6 | `translate_correct` | for `Local p` every run of S over `translate p` shows the exchanges, marks, starts and ends of a run of A over `p`, and every leg over S holds | 3, S, the host contract | T1 | the bytes do something the program does not |
| 7 | `c1_computes` | what a run of A over C1 with the source `a` and a certificate `c` as input writes is `translate p`, where `Parse a F`, `c` names a full text of `F` and `confirm p c = true`, or a named refusal; it refuses such a source only where the outside refused memory or a file | 1, 2, 5, function views | T3 | the first compiler writes wrong bytes |
| 8 | `c1_bytes`, `c1_confirmed` | `translate C1 = bytes` and `confirm C1 c = true`, evaluated by the Lean kernel | 5, 6 | T3 | the file is not C1, or C1 is not accepted |
| 9 | `c1_deployed` | the bytes of line 8 on S do what line 7 says | 6, 7, 8 | T3 | as line 7 |
| 10 | `gpruef_correct` | the end checker as a Gabbro program has the three theorems of §3.2 for every source text, and with `accepted` it writes a `c` with `confirm p c = true` | 1, 2, 5, function views | K | as line 4 |
| 11 | `checker_deployed` | if the deployed C1 wrote bytes for the checker and a certificate `c`, they are `translate K` and answer as line 10 says | 5, 6, 9, 10 | K | as line 4 |
| 12 | `gir_sem`, `lower_ok`, one theorem per pass, `emit_ok` | for `confirm p c = true` every run of `gkomp T p c` on hardware that meets the table `Hardware T` shows what an execution of B over `p` shows, and what a run of A shows where `p` is `ScOnly` and reads no clock or has one thread; every leg holds for the image, also those that compare runs or ask that one exists: noninterference with the same revealed words, constant time, erasure, probability, progress, a run from every start | 3, 5, `Hardware T` | E1, E2 | the end compiler changes what a program does |
| 13 | `hardwareX86_in_S` | whatever `HardwareX86` lets a processor do with an image of `translate` is a run of S; so what holds of every single run passes from S to the table | the table, S | E2 | the bytes of C1 and the bytes of the end compiler rest on two different assumptions about one processor |
| 14 | `gkomp_computes` | the end compiler as a Gabbro program contains the text of K; for a source that K accepts with `c` it writes `gkomp T p c`, or refuses because the outside refused memory or a file; for every other source it writes a named refusal | 1, 2, 10, 12 | E3 | as line 12 |
| 15 | `compiler_deployed` | if the deployed K accepted the text `E` of the end compiler with `e` and C1 wrote bytes for both, these write on `HardwareX86` the bytes `gkomp x86 E e`, and those write `gkomp T p c` for every accepted source | 6, 9, 11, 12, 13, 14 | E4 | as line 12 |
| 16 | `gabbro_promise` | for every source text that the deployed checker accepts, the bytes that the deployed compiler writes (it refuses only as in line 14) are such that their runs, on every hardware and host that meet the selected rows, are runs of the program, and every guarantee of §2 holds of them, each over one run or over all of them as §2 states it | 1, 2, 3, 5, 10, 11, 12, 14, 15 | E4 | the promise of §1 is not kept |

- **Weak orders.** A is sequentially consistent, B is not: two threads that each store with `.release` and then load
  what the other stores may both read the old value on x86-64 and on AArch64, which B allows and A never shows. So
  `translate` makes every atomic store an exchange or puts a fence behind it, and line 6 speaks of A; the end compiler
  uses the cheap store, and line 12 speaks of B. Nothing is lost, since every leg stands over both.
- **What line 13 leaves out.** That every single run is one of S says nothing about two runs. C1, K and the end compiler
  as C1 wrote it hold no secret and answer as functions of what they read, so lines 9, 11 and 15 need no more.
- **Who accepts whom.** C1 is accepted by the Lean kernel (line 8), once. The checker is accepted by the `confirm`
  inside the deployed C1. The compiler is accepted by the deployed checker. Nothing accepts itself.
- **What an equality of two outputs is worth.** That the end compiler reproduces itself is a consequence of lines 14 and
  15 and no argument for them.
- **What the acceptance does** besides reading theorems: it compares the files on the disk with the bytes of the
  statements, and the core text the programs wrote with the one Lean imported (§8.8 item 5). No program can promise that
  the outside gives it memory or takes its file, so lines 11 and 15 begin with *if C1 wrote bytes*; the acceptance runs
  C1 and compares.
- **From line 13 on S is no assumption** of its own: what is assumed of a processor is its table.
- **For S and for the tables an image keeps the whole promise**, not only the reachable states: a run for every start
  the rows allow, every fair history of the hardware, noninterference with its second run, erasure (no pass drops an
  overwrite), the code at the border to foreign code (§2.4), the redundant runs of §2.5, and this for every diversity
  seed, so that images of one source differ in where things lie and not in what they do.

### 8.5 Checker cost: the checker is fast by theorem

A checker that may run for hours on a hostile source is a defect that no goal theorem catches. So its cost is proved,
with the degree named:

1. **The language rules in near-linear time.** Types, ownership, ranks, flows, effects, layouts, generations and races
   of kernels are directed by the syntax. Each pass has a version that counts its steps and the theorem that it ends
   within `c * size E ^ k` steps, with `c` and `k` in the statement; the target is `k = 1`, up to a logarithm for
   tables.
2. **Clauses are local.** Every function is checked against the contracts of what it calls, so a verification condition
   is linear in the size of its body, never in the program.
3. **The search always ends** within the step limit the program states, or answers `undecided` there. Checking a
   certificate (`confirm`) is near-linear in it.

A pass without its cost theorem is not merged (M₀.3).

### 8.6 Legs only: the language runs on A and B

Every form is elaborated into code of one small instruction set (`Trusted/Instr`). Machine A executes the code
(`Trusted/Code`), machine B executes the same code as a set of event graphs without A (`Trusted/Axiomatic/Thread`). What
lies around them (`lower`, rows, declarations, checker) chooses no step.

1. **One state.** A run of A has the state `Sys Ctl`: the reference state `Ref.State` and the control of every context
   (address and registers). Everything shared (memory, cells, handles, locks, clocks, durations, the history of the
   outside, durability, domains, which contexts run) exists only in `Ref.State`. An instruction changes only the control
   of its own context, so nothing passes between contexts or outside except by reference steps.
2. **Devices are code in libAB.** The IOMMU, DMA engines, accelerator cores, interrupt controllers and timers are no
   part of A or B. Each is a program of `Instr` in `Core/Katalog/Rows/LibAB` that runs as a context of its own: its
   tables, descriptors and registers are cells, a mapping is a `grant`, its removal a `revoke`. libAB is not trusted. It
   links device code with program code (`LibAB/Link`), proves the profile and the protocol of each device from its code
   (`Profile`, `Protocols`), and holds every device of §8.1 with its plan row. A device creates, frees, grants, revokes,
   widens or quarantines no handle (`Device.authority`), but the power controller, the vCPU unit and the command
   processor start contexts, and the monitor changes its domain. A start that fails is reported to the driver, not
   retried for ever. **Open:** the monitor loses its handles at each change of domain and cannot yet be driven by an
   accepted text.
   - *A declared device may be compromised.* Each has a bus side (`busSide c`), an outside party with the clearance of
     its domain. At any time after its start the bus side may force it out and take every handle (no signal of the host,
     so row 22 does not exclude it). From then on it reads and writes any value on the pages of those cells and through
     stale translations, and answers with anything or never. It creates no cell and passes no handle on, so it cannot
     extend the window another party has, and counts against no limit. What it reads is judged at its clearance, what it
     writes is an outside value. Key cells are not on the bus. **Open:** that a compromised unit gives out the keys it
     holds.
   - *What may reach a device or outside party* (`MayReach`), by grant, share or forced exit: a cell at a label it may
     receive, never a key, in whole pages, without gaps in its layout, outside the durable region.
   - *Interrupts.* A line is raised and taken by relaxed accesses, so a handler knows nothing of what the device wrote,
     but under `messageOrdered`. For safety a line may come at any time, twice, without a cause or never. Only progress
     and shares use `lineDelivered`, and only on fair runs does this row keep the controller from being taken over.
   - *Drivers.* Shared words are accessed atomically, a value of a device is checked before it is used, and progress
     rests on no action of a device: a driver asks a question, whose missing answer progress excuses, or stops waiting
     at a deadline; a new attempt is a question of its own (`AskOnce`). A device without a program in libAB is an
     outside party with a clearance and a row for its confinement; an unconfined one is refused. `Drivers/Generic` is a
     driver for any of them. Freeing or quarantining a buffer ends every holder's use at once.
   - *Channels.* `declare channel N P L`: a send on `N` is meant for party `P`, a question numbered `N` is one to it,
     `L` is the level of what travels, and `P` may read `L`. A send carries only what flows to `L`. A context sends only
     on declared channels and asks only declared channels or declared random questions; an undeclared one has level 0.
     An answer has the declared label of its question joined with `L` (`labelOfText`). That it is `P` who answers is the
     meaning of the declaration and no guarantee: an answer names no sender, any party may give it, with any word,
     several times or never. Only between linked programs says row 20 more (§2.6).
3. **Every instruction has one fixed meaning in each machine.** In A it performs at most one reference step with the
   values in its registers; nothing is guarded. In B the choices the code leaves open are read off the graph (a load
   returns the value of the write it reads from, coherently), so B admits weak behaviours A does not have. `Faithful`
   and `FaithfulB` bind every read to its write; they need row 13, which every text with a device selects.
   - *Runtime.* An allocation takes a fresh range or is refused; a lock is taken only when free; a clause is evaluated
     by the base in the state at the `clause` instruction.
   - *Read-modify-write* (`rmw`) is one access. An exchange leaves its new word only where it finds the expected one and
     says so in a register; one that fails is a load with the reading half of the order. A weak one may also fail by a
     choice of the environment. The outcome is public, since hardware shows it in time, so the cell and all the exchange
     works with have label zero (`Instr.ExchangeOpen`, on S the flags). Every exchange needs the right to write.
   - *Starts.* `spawn st c d` may be refused like an allocation (`spawnFail`), and the status says so. An entry line may
     stand for the contexts from `C` up to `C + N`; what the text says of the first holds for each, and each starts at
     most once in a start of the program.
   - *The adversary of the probabilistic legs* decides all that the environment decides, and it is public to the
     observer (which context acts, base and outcome of an allocation, registers after a crash, faults, transient
     scripts, how stale a read is), except the payload of an answer and what an outside party writes where their label
     does not flow to it. What an event of B does not show of such a choice the execution records (`Execution.free`).
   - *Undefined bits on S* (flags after `div`, `imul`, logic, a hash round) are such a choice only where the text has no
     secret above the observer (`AllPublicS`). In every other text they may carry a secret, so a program that branches
     on them, reaches an address through them or shows them is refused: one comparison before such a jump or call.
4. **The outside may do anything.** Answers arrive at any point with any payload, outside parties write any word of any
   cell they hold, a crash comes at any point. An outside read returns the value of the update it names, coherently. An
   access to a part of a word is recorded as one of the whole word with a free value; that untouched bytes survive is
   never assumed.
5. **Only accepted programs, and every one of them** (`accepts : String → Bool`).
6. **The only premises are hardware and OS** (§2.4): `rows` for every guarantee, fairness of the run for progress alone.
   A declared fault envelope covers faults of memory only.
7. **The goal is `GabbroGoal M₀`** for the one model `M₀`: every leg from every admissible start (§2.7), every run of A
   an execution of B (`aRunsAreBExecutions`, by `Trusted/Reading`), every release declared, `M₀` not degenerate.
8. **Nothing else changes state.** `core/` has no state and no step of the language outside `Core/Trusted` and libAB;
   the guard refuses one anywhere else, and an import of `Core/Lang/` from outside it. The relations in `Core/Lang/`
   that say what a form does are no machine.

**Labels** follow the data into sends and stores (nothing is stored above the label of its cell) and into the handles a
program passes to outside parties and devices. What such a party passes on is its own act; noninterference counts every
handle or window a party of the observer holds, whoever gave it, and on S closing a window closes what was handed on.

**A crash** may come at any point, ordered with every event: every context of the program starts again from its entry in
the domain it started in, every lock is free, questions and answers are forgotten, every word falls back to its durable
contents. An erasure, or a creation that keeps nothing, zeroes a word and its durable contents at once; a persist makes
the contents of its cell durable. A read of B returns the latest update that every crash since may have kept.

**Sessions of linked programs.** A session is walked from its state 0 from every clean cut to the next crash of an end.
A *clean cut* is a pair of points, one of each end, at which both stand at the start of a session and which no arriving
message crosses: each end is at its start or at a crash of its own, or, after an earlier clean cut, one is at a crash
and the other lives on and has seen every session since complete. So a client that restarts beside a running server
makes one each time. A survivor that still owes or awaits a message makes none, since what was sent to it and lost it
did not receive, whereas a last message it sent itself and lost leaves it done. No message of an earlier incarnation
counts for a new session. Without crashes the start is the only cut. After a crash in the middle of a session only the
flow of labels and deadlock freedom remain, and authenticity under row 20. An end that ends for ever where its peer
still expects a message is refused.

*A wait between linked programs is excused only by* a crash that broke the session of a link the awaited message comes
over (since its last clean cut); a crash of a waiting member; a crash of the sender of an expected message from its
sending on; the loss of an expected message; or a sender that has ended for ever while the session on that link is
complete as the waiting end sees it. A wait that no crash touched, within one program or caused elsewhere, stays
forbidden, and so does one after a crash that a clean cut followed. The clause for finite runs (a waiting group can be
extended until a member advances) is excused by the first alone. A signal that ends a wait on S is no message, and a
peer whose start the environment refused counts as a lost message. Losses are counted by `BufferFair`; on S an input
takes from every link that feeds its channel.

**Domains declared `isolated n`** never share their timing cell (rows `32n + 2` and 14), and `cstep_time_isolated`
proves for every program that no step of another domain or of the outside touches their clock and timing state. Where a
row shares a cell the model shows the channel instead of claiming isolation. The IOMMU engine keeps one translation for
each page until that page is invalidated, so unmapping needs an invalidation, and a stale translation to a freed region
breaks memory safety. A freed or quarantined handle leaves its context in A as in B; a protection changes only the
copies the acting context holds; equal answers authorise alike.

### 8.7 The text of the goal is the core text; the forms lie outside the trusted base

`GabbroGoal` quantifies over program texts and fixes their meaning: `M.elaborate p = elaborateText p`. The text it
speaks about is the **core text**: one instruction, declaration or clause per line, with the meaning tier 1 gives it. A
model can neither decode witnesses from a text nor give a core line another meaning. The forms of the language live in
`core/Core/Lang/` and grow with it, while the trusted base stays the size of A, B and the goal.

1. **Forms and their translation.** `Form` is the inductive family of the surface forms, nested. `lower : List Form →
   core text` is one rule per form, with jump targets placed by address. Neither is trusted.
2. **Proofs per form.** Beside `lower` stands a small meaning of every form in the words of the language, and the
   theorem that the core text does what it says (its effects, interface, reference steps, sites). It is never a premise
   of the goal.
3. **What a wrong translation can do.** Every leg holds for the core text the checker decides and the compiler compiles,
   whatever `lower` produced: a wrong rule can make a program compute something other than its forms say, which item 2
   excludes, and never break a leg. Declarations and clauses pass line for line, a proved theorem, so no label, contract
   or bound is dropped.
4. **Calls.** `call`, `ret` and `callr` are instructions of the core with a return stack that no data reaches (§8.10),
   before the forms. A function of the source is one block of the core text with its entry, its clauses and its frame.
   So `translate`, `confirm`, bounds of the stack, recursion and proofs about programs go function by function.
5. **Order.** The blocks and assignments that `elaborateText` reads today move to `Lang/` with M₀.1, leaving one core
   line per instruction in tier 1.
6. **From core text to x86-64.** `translate` in `core/Core/Lang/` is one rule per core instruction into instructions of
   S, each with a proved theorem; the theorem over whole programs is composed from these. The rules are not trusted; S,
   the encoding of its instructions and the image format are. A form without a rule is refused by name. S grows with the
   rules and with nothing else.
7. **The bootstrap.** x86-64 is its only target, without an intermediate representation or optimisation.
   - *C1* is a small compiler in Gabbro, proved in Lean to compute `translate` for every input whose certificate its own
     `confirm` takes, within a bound of core instructions.
   - *Its image* is the byte string for which the Lean kernel has checked `translate C1 = bytes`, function by function.
     What computed the bytes is not trusted, so neither a C compiler nor the Lean runtime is.
   - *That C1 is accepted* the kernel shows in the same way. A certificate states what a checker had to find (types,
     ranges, invariants, sets of loans, arithmetic steps); any program may have found it; `confirm` in `core/Core/Lang/`
     decides whether it fits, with the theorem `confirm p c = true → Local p`.
   - *These two evaluations happen once.* No other output of a compiler or checker is given to the kernel. The end
     checker searches freely; its parser, its rules, the `confirm` it contains, the evaluation of counterexamples and
     its end within the limit are proved, so a fault of the search can only end in `undecided`.
   - *The program that runs the kernel* is itself the output of a C compiler. So the acceptance of the image checks the
     equation and its proofs with the kernel built twice from one source, by GCC and by Clang, and with the second
     checker. All must accept, and the file on the disk must equal the checked bytes. A disagreement stops the bootstrap
     and is never settled by a vote. This lowers the risk in the assumption "the Lean kernel" and adds none.

The user never writes core text: it is what the checker and the compiler read.

### 8.8 Proofs about programs

The full text is [MODEL-PROGRAM-PROOFS.md](MODEL-PROGRAM-PROOFS.md), binding like this file.

What is more than a clause (a kernel gives no right without a login, a compiler computes `translate`) is stated and
proved in Lean about the exported core text `p` of the program itself, on the same three axioms. No user program needs
such a proof to be accepted, and `GabbroGoal` never has one as a premise; the bootstrap needs those of steps T3, K and
E3. Its premises are the gates of a leg of the goal and `Genuine`, nothing else. Beside it stand a proof that it is not
empty and a refuted variant of the program. Trusted are its statement, tier 1 and the Lean kernel; `Denote`, the views
of functions, the translation of clauses and the exporter are proved or cannot make a false theorem true. The
acceptance exports the shipped sources again and is red unless it gets the imported file byte for byte.

### 8.9 The crypto leg in its general form

The full text is [MODEL-CRYPTO.md](MODEL-CRYPTO.md), binding like this file: the declarations, the five instructions,
the leg over A and over B in Lean, what each condition stops, the changes in `core/`, the refuted programs and the
limits.

The core knows no cipher, hash, tag or signature. It knows keys, draws, uses and releases. What is computed with a key
carries a label bit that nobody is cleared for (`keyBit`), and one step takes it off: `reveal`, the end of a use under a
declared release, when the cell holds the value of the function that the release names. The leg says:

- **a number at most once with a key**, over all cells and derivations that hold this key and over crashes, and only
  under a key that is new in this run: drawn as full words, or derived from such a key or with a drawn salt;
- **a key keeps to its purpose**, one for each origin, with its length, at most `limit` uses and `size` bytes in one
  use; its words are read only inside a use of the key;
- **what a use shows** is the value of the named function, or zeros. Data go under a key only where they may flow to
  every party that knows it, and the number, the places and the sizes of a use follow no secret above the level of the
  release;
- no context goes with an open use, and no restore or fork happens.

So *of every secret the observer learns only the values of the declared releases*, each under such a key; time,
addresses, lengths and every other output depend on no secret and no key. That these values tell nothing is what the
selected row of the release says of its function (`hard.indistinguishable(F)`, `hard.unforgeable(F)`), named in the
build report. The goal proves nothing about ciphers.

### 8.10 Thin forms of the extensions that change the state

Step M₀.0c brings each of these with the smallest form that makes its step happen, its rules in A and in B, and its case
in both invariants. A names what is added to `Ref.State` or to the control of a context, B what is added to the events
and to their order. No entry names an architecture.

| | State of A | Events and order of B | Instructions | Legs that see it |
|---|---|---|---|---|
| **X5** call | control: a list of frames (return address, saved registers from number `w` on, their labels and handles) | the same list in the thread; no event, since no other context can notice a call; the saved values are no reads | `call t w`: registers below `w` are shared with the callee, those from `w` on come back at `ret`; `ret`; `callr r T` jumps only to an entry of the declared table `T`; `tail t` ends the frame as `ret` does and goes to `t` (`@tail`) | memory safety and leaks (saved handles stay held), flow (the return follows the label of the call), bounds (`declare depth`), written before read, progress by the measure of a recursion; transient runs may return wrongly without row 12 |
| **X10, X17** what the hardware picks | none | `choose` names the word; in program order, ordering nothing | `choose r q rs`: any word of the set that `q` of the text gives for `rs`, with the labels of `rs`; an empty set is refused | written before read, flow, determinism (a text with `choose` has it where the policy leaves one word; an approximate form rests on `choose` within its `@error` bound and keeps the bound under the policy, §2.6); a form that rounds or estimates rests on it |
| **X6, X26** interruption | the processor of each context, a mask level for each processor, `standing`: contexts that were interrupted, each held through a handle of kind *thread* that owns registers, frames and handles | `interrupt h c` and `switch c c'`; both order everything before of the context that stops before everything later of the one that goes on, on this processor; what stands keeps its open uses of keys (§8.9) | `mask n`, `unmask n`, `switch k`, `drop k`; the delivery is a step of the environment between two instructions whose level is above the mask, early, twice or without a cause | races and atomicity of invariants (a handler may stand between any two unmasked steps), lock discipline (a lock of a level raises the mask), leaks (a standing thread is owed), budgets, erasure of saved registers, progress only with the row `lineDelivered`. An exception that cannot be masked gives its entry neither the fact that interrupts are off nor the data of the processor |
| **X7** sleep | `asleep : Ctx → Option Loc` | `sleep` reads the word, `wake`; only the word orders, a wake promises nothing | `sleep k off v` stands still while the word is `v`; `wake k off n`; the environment may wake anybody | memory safety (the handle of the word), deadlock and progress: a sleeper excuses waiting only while some context that can write the word goes on |
| **X8** locks | `locks` by class and number, with a mode and a set of holders | the acquire carries its mode; only a pair with a writer is ordered | `lock` with a register and a mode, `tryLock st` with a status | lock discipline with ranks of the class, races, deadlock, hold limits |
| **X9** grace period | the open sections of readers, with their begin | `enter`, `leave`, `grace`; every `leave` of a section begun before a `grace` comes before its end | the same three | memory safety after the wait, progress of the wait |
| **X12** scopes | the groups of a context, for each barrier who has arrived; cells of a group | `barrier s` orders all of the set before with all of the set after; an atomic carries its scope | `barrier s`, a scope on accesses, `group` starts and ends | races (two scopes that do not contain each other race), progress, erasure of the cells of a group |
| **X13** kinds of memory | for each context the stores to device memory that wait or merge, the lines not yet cleaned | the edges *before reading* and *after clean*; a store that waits is no store for a device | the fence `before reading`, `clean k` | order with devices, races with a device |
| **X14** modes | a mode for each context, with its domain and the space it stands in | `enterMode` in program order | `enterMode m t`: goes on at `t` in the named mode and space | confinement, flow, erasure at the change |
| **X4, X15, X18** width and durable ranges | the durable region becomes a list of ranges | one access names up to eight words that share one store, and a store may carry an answer; `persist` names its part | `load`, `store`, `rmw` of 16 bytes, `store` of 16 to 64 bytes to a device, with an answer or without; `persist k off n` | races and typed memory (all words at once), recovery and erasure for each range |
| **X16, X30** cells in cells, rights without bytes | a cell names the cell that holds it; the range is taken out of it; a cell of no bytes has a name and no address | the creation names the outer cell; the outer one is not live on the range while the inner one is | `carve k off size`, `uncarve k`; `allocS` with size 0 | memory safety, leaks, erasure (an inner secret is overwritten before its range goes back), layouts, whole units |
| **X21** settings for a part | `steady : Ctx → Bool` | the event `steady c b` in program order | `steady b` | only the legs about time (M₀.5): the row `dataIndependent` binds while it is on |
| **X24** translation | for each space and page: *empty*, *present*, *lent* or *leaving*, and what each processor still keeps | `map`, `unmap`, `settle` (the wait until no processor keeps the entry); an access by an old entry is an event of its own | the same three, `narrow`; the hardware fills and drops kept entries at any time | memory safety, W^X, leaks (frames go back only after the last confirmation), confinement. A *lent* or *leaving* entry is never overwritten or freed: `map` over it is refused |
| **X27** parts that fail or come | a cell may be *lost*; a domain on a node has the limit of the node; the abilities of each processor | `lost l` in no program order; a read after it gives no word but the event | none; the environment acts | memory safety (no word of a lost page is read), leaks (its holder is told and gives it back), progress |
| **X28** lists | a cell may hold handles: `kept : Loc → List Cap`, and what it holds reaches | `swapOwner` orders like an atomic exchange, and what the cell kept passes to the context | `swapOwner k off h` | memory safety and leaks (what a cell keeps is owed by its holder), races, no cycles |

`ready:` and `memory:` of a domain need no state of their own beside the limit of a domain and the cells of its pool:
the memory is allocated before the first entry of the domain begins, an allocation takes from this pool first, and
`free` gives back to it. The rule is part of the form (group 2) and its promise is a leg of G4. What a domain holds is
counted by the model alone, never by an instruction: no leg asks an image for one shared count, an atomic, a lock or a
scan where an allocation is served from the pool. A context may take from the pool in batches, as long as an allocation
of at most what is left succeeds; before one is refused, what other contexts have in unused batches is called back.

What a program holds when it calls a function that never returns is owed as at an end: the leg about leaks and the one
about erasure treat a call of such a function as `endCtx` of what the caller still holds in frames.

### 8.11 Rules of design for the Lean work

1. **Two texts, one meaning.** What the author writes may leave out types, invariants, measures and loans. The *full
   text* has them all, is a text of the language, and is what `Local` speaks of. A checker accepts a source when it
   found one full text of it that is `Local`; it prints the full text on demand, and the certificate of `confirm` names
   it. Everything that was filled in is ghost: `lower` erases it, with the theorem that all full texts of one source
   have the same core text up to its clauses. So two checkers that fill in differently still compile the same program.
2. **One table of rights.** The text knows many linear things: owners, loans, tickets, guards, windows, entries, handles
   of threads. In `Lang/` they are one notion: a *right* has a finite set of states, one holder, and a table that says
   for each operation from which state it goes to which, on success and on every failure. One theorem says of every
   well-formed table that no right is used in a wrong state, used twice or forgotten. A new form adds a table and the
   translation of its operations, not a proof. The table is no part of A or B: there a right is a held handle and
   nothing else, and a form whose steps are not steps of A and B is not saved by its table.
3. **What was true only now.** A value read from memory that others may change, from the outside or from a clock is
   marked as *seen then* in the terms of the clauses. The value itself may be used for ever; about the place it came
   from it says nothing. No rule about such a read adds a fact about the state. This is the rule of §4 for the clause
   core, one constructor instead of a condition repeated in every rule. The word is not written in programs.
4. **Meaning apart from deciding.** `holds : Clause → State → Prop` is total for every clause of the grammar of
   SYNTAX.md 7.2, with quantifiers and functions. No definition of meaning mentions a class, a size or a limit. Which
   clauses a checker must decide is `checker_minimum` (§3.2). So the class can grow without a change of the language,
   and a proof in Lean (§8.8) may use every clause.
