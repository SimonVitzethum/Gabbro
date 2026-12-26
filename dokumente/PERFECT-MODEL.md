# PERFECT-MODEL — the one definition of Gabbro's goal theorem, its model and the way there

Status: **binding**. This file is the only place where the goal theorem, the model it speaks about and the steps to it
are defined. Every other document points here and holds no version of its own. It changes only by an explicit decision,
shown as a concrete diff of this file before merge; nothing else restates, extends or softens it.
## 1. The promise

> For every text `a` that denotes a program `E` which the checker accepts, and for every hardware, host OS and
> environment described by the catalogue rows `E` selects: **every run of the implementation is a run of the ideal
> meaning `I` of `E` with the same environment answers and the same effects in the same order, under the hardware
> and OS fairness of the selected rows no thread hangs whose next `I` step is enabled, and no secret leaks within
> the modelled effects (§7 names what they exclude).**

Everything `I` allows is the program's logic. Every violation of the properties of §2.2 and of the legs of `GoalLegs`,
is an error and is excluded; the properties of §2.2 are defined over machine primitives, so an error class nobody
thought of still violates them. "Effects" are all effects the pinned semantics records: outside questions and answers,
device accesses, outputs, stops, internal state changes and authority effects — an unauthorised internal write that is
undone before any output is an error too. The promise is over the machines of `core/`. The user is not a premise.
Hardware enters only as catalogue rows. Every guarantee in this promise is a leg of two small, independent base
machines, stated directly over their runs (§7.1).

**Every error is a defect of the language.** A violation that a run of an accepted program can show — of a
property of §2.2, of a leg, of a declared contract, invariant or bound — is a defect of the model, the checker or
the compiler. It is never intended behaviour and never the program's logic, and it is never recorded as an
accepted gap: the checker refuses such programs, and the model makes every such violation visible to the goal, so
that a defect leaves the goal unprovable instead of hidden (§8.3). The program's logic is what `I`
allows and what the program declares beyond the language; a result the language defines (the `else` of a full
region, a refused outside answer) is not an error.

**The checker decides every clause, and it is exact.** What it accepts is right. What it refuses with a counterexample
is wrong, and the counterexample shows it. Everything else it refuses as *not decided*, by that name, never as false.
The step limit within which it searches is stated by the program. No complete decision procedure is claimed; what every
checker must at least decide is a promise of use (§3.2), no part of a guarantee. There are no proofs of clauses and no
user premise, and no clause is checked at run time unless the program writes that check itself, with the path taken when
it fails. Every guarantee — memory safety, authority, isolation, race freedom, lock discipline, deadlock freedom, TOCTOU
freedom, the contracts and invariants as written, bounds, the budgets of isolation domains, freedom from resource leaks,
information flow and the erasure of secrets — holds for EVERY accepted program.

**No guarantee is bought with run-time cost on code that does not need it.** What the checker decides costs
nothing at run time (types, authority, ownership, ranks, clauses, bounds, flows, leak freedom). The remaining
run-time work is proportional to the use of what it protects, and the compiler may fuse it: the check of an
outside answer where it arrives, the overwrite of storage that held a secret, speculation barriers only in code
that handles high data, budget enforcement only for declared budgets, and the branch after a relaxed atomic load on
AArch64 and RISC-V. A program that uses none of these runs as a plain compiled program.

Some hardware rows a secret needs are settings of the machine, not of the code that handles it. A text selects rows 12
and 15, and they hold for every context of its machine, as soon as it has one of these: a key cell (its allocation or an
instruction on one; it selects rows 10 and 23 too); a label above zero on a question, on the clearance of an outside
party, on a domain (with a device or without: a clock read there has that label), on a channel, on an allocation
(durable contents keep the label of theirs) or on a send; a question declared random, with a privacy budget or with a
guessing bound; a constant-time comparison, whatever it compares. No label comes from anywhere else, so a text that has
none of these holds no label above zero but the one of leftovers. Each but the keyed operations also selects the host
contract that hides what a call shows the host. The list is wider than the secrets a text really holds: a public random
number costs these rows too.

Time that follows no value has two rows. Row 5 (`dataIndependent`) says that at one clock frequency no duration
follows one, and row 37 (`fixedFrequency`) that the frequency follows none either; constant time holds over cycles
with the first and over seconds with both. Neither can be had everywhere: the cores of a package share its power
budget, so what one of them computes moves the frequency of all, and on some processors only the operating system may
switch the data-independent timing mode on. A text of the list above therefore says for each how it stands
(`TimingStated`, `FrequencyStated`): it selects the row, or it names the channel open. With neither it is refused, and
with both. `declare openfrequency` opens the frequency alone. `declare opentiming` opens the time operands take, and
the frequency with it, for what shows in cycles shows in seconds.

What stays for every text of the list, whatever it names open: no branch, address, loop count or instruction of
operand-dependent work on a labelled value; no transient run off the text (row 12); no transient load past an older
store of its own to the same word, which would show old contents and not only a time (`Hw.storeBypass`, row 12); nothing
left in the buffers or registers of a core, neither as a value nor by the time or the trace of an instruction that does
not name the register (row 15).

One claim is absent for a text that names a channel open: that an observer learns nothing of the operands of
arithmetic and comparisons and of the words memory accesses move, by the frequency, or, with `opentiming`, by any time
those instructions take, a prefetcher that follows values included. The timed and the probabilistic legs over S leave
out exactly these operands (`S.observe`), and nothing else: the order of the steps, the addresses, the branches, every
output and every byte the host reads stay in the comparison, on hardware of every kind the other rows admit.

Over A and B a duration is part of the run, so for a text with `opentiming` the legs that compare two runs (`SecureA`,
`Secure`, `ProbNoninterferent(B)`, and privacy and guessing in `ProbGuarantees(B)`) hold on hardware where no operand
moves a duration (`timeKept`, the content of row 5), and say nothing on hardware where one does. In plain words: on
such a processor the program itself may read a secret off its clock. Two clock readings around an addition of secret
words may differ with the words, the program may store or send the difference, and everything after it may follow the
secret; the declared levels then do not bound what a reading tells, nor does a declared privacy budget or guessing
bound. Who names the channel open accepts this too. A text that reads no clock has no such way: on hardware whose
operands move durations each of its contexts does, but for the times, exactly what it does on the same hardware with
those times taken away, and there the legs hold (`untimed_noninterference`, from the portability legs). What remains
is the time itself, as an observer outside measures it, and the order among the contexts, which the scheduler may let
follow that time. Every leg about one run (memory, races, locks, budgets, effects, the clock of an isolated domain)
holds for such a text on all hardware its rows admit.

For a text with `openfrequency` alone the legs over A and B stand unchanged. They compare runs with the same noise,
and a change of the frequency is noise. The open channel also covers what a clock reading inside the program tells
through the frequency: a count of cycles against a counter of constant rate, or the time another context took. The
legs say nothing about it, for a reading there differs between two runs only as their steps and their noise do.

The data-independent timing mode, the store-bypass setting and the predictor mitigations exist per hardware thread. An
operating system that lets a process switch the store bypass and the mitigations but not the timing mode can host a
text with secrets that names the timing open. The rows still ask for the settings everywhere, and a form of the rows
by domain, under which only the domains with secrets pay for these, is open work. The goal forces them on no other
text.

Only hardware rows are premises of safety, information flow and erasure: every other environment party (outside
software, firmware services, guests, network peers, confined devices) may break its row (§2.4). Over A and B only
progress needs the contract of the host OS beside the hardware rows; an image, over S and over the tables of the
targets, runs under that host and needs the fields of its contract that §7 lists. A program may protect chosen types,
variables, buffers, heaps, functions and blocks against hardware bit flips; the protection is optional and costs only
where it is written (§2.5). Accelerator code (GPUs, NPUs, DSPs) written in Gabbro, and the program's own driver for it,
are covered like CPU code; programs connected by checked protocols, deterministic parallel blocks, attested machines and
private releases have their theorems in §2.6. **Run-time checks only for what comes from outside, and a failed check
never ends the program.** What the checker cannot know at compile time is checked where the program writes it, when it
arrives: outside and device answers, discovery data, computed addresses selecting in held authority, hardware
capabilities, anything a catalogue row leaves unknown. Every such check has an `else` channel that `Local` requires the
program to handle, and a failed check ALWAYS continues on that channel — never a stop, a crash, a trap or an end of the
program. An answer that violates its declared type or its catalogue row is a failed check like any other, so no
guarantee rests on the content of an outside answer.

## 2. The theorems

**The goal that is built is `GabbroGoal M₀`** (`core/Core/Trusted/Goal/Statement.lean`, §8.6 item 7): the
legs of A, B and S over every run of every accepted program text, with `M.NonVacuous`. Its text is pinned by
hash and not restated here.

**What a user is promised is `GabbroGoal M₀` together with the theorem of `lower`** (§8.7 item 2). `GabbroGoal` alone
speaks of core text: it says nothing about a form whose translation is wrong. `lower_correct` alone says nothing about
races or secrets. Step M12 joins them, with the parser and the compiler, into the one closing theorem `gabbro_promise`
(§8.4), and only then is the promise of §1 kept. The statements of this section are that promise, item by item: each is
a conjunct of `GabbroGoal` or an open step of §8 that adds one. A promise is kept only when the conjuncts say at least
as much.

The names `gabbro_goal`, `gabbro_ni`, `gabbro_safety`, `gabbro_faults`, `gabbro_compose`, `gabbro_deterministic`,
`gabbro_attested`, `gabbro_dp`, `gabbro_confined`, `gabbro_portable` and `gabbro_sc` below are names of promises, not of
further theorems: each is written out so that a reader can hold the goal against it. The coverage:

| Promise item | Conjunct of `GabbroGoal` | State |
|---|---|---|
| refinement of the ideal run, same effects in the same order | `RefinesIdeal (impl M p h)`, over B `implB`, over S `RefinesIdealS`: the units of every run within the declared fault envelope are whole (§3.4) | whole units stated over A, B and S; over A and B they follow from the memory legs and rows 7, 24, 27 and 30 (`refinesA_accepted`, `refinesB_accepted`). That a run with whole units, its units taken in one piece, is again a run is proved over A up to memory faults and the write-backs of §3.4, and over B up to memory faults as an execution but for time (`rearrangedB_accepted`); over S whole units follow from the guarantees over S and row 30 (`refinesS_accepted`), and the run is proved a run again up to memory faults (`rearrangedS_accepted`) |
| safety legs of §2.2 over A and over B | `AGuarantees`, `BGuarantees`, `execsA → execsB`; for a text with a fault envelope on faulting memory too, in every run that stays within it (`WithinEnvelope(B)`, on S `faultsIn tr ≤ k`) | stated; secrecy, effect sites, flows and answer currency under memory faults, and an envelope for faults of registers and execution units (row 7 is selected by every text), are open |
| noninterference at every observer level, timed, and in probability | `SecureA`, `Secure`, `ProbNoninterferent(B)`, over S `S.Secure`; for a text that names the timing of its operands open, over A and B on hardware where no operand moves a duration (`timeKept`), over S on all with the operands left out (§1) | stated |
| progress per context under hardware and host fairness | `Progresses`, `Continues`, `ProgressesB` | stated |
| determinism (per context: courses prefix-comparable; the other run's course is a prefix of the renamed course of a run in which the context ended, and equal when it ended in both), composition, portability (over S within the fault envelope: past it a fault may make private words shared, and what a load then sees depends on the depth of the store buffer; over A unconditional; over B conditional on the MCA direction, with sequential consistency stated for `ScOnly ∧ ClockFree` alongside and unconditional for accepted texts, whose outside or device writers select row 9), sequential consistency, masked faults, probabilistic bounds and privacy budgets | `DeterministicRuns`, `SystemKept(B)`, `SameThreads` legs, `FaultsMasked`, `ProbGuarantees(B)` | stated |
| effects only where the text names them | `EffectsFaithful(B)`; that a site is ever acted on is no promise (an error path no run takes is safe), only `NonVacuous` shows an accepted text that acts on every site, one behind a branch on an answer and one in a loop (`SiteReached(B)`) | stated |
| the meaning of the core text is fixed by the base | `M.elaborate p = elaborateText p` over core lines (instructions, declarations, clauses) | stated (the blocks read today move to `Lang/` with M₀.1, §8.7) |
| a form means what its core text does | per form a proved theorem in `Lang/` outside the trusted base; every leg holds for the core text whatever the translation did, declarations pass line for line | **open: §8.7, M₀.1** |
| `WellFormedText ↔ ∃ E, Denotes`, unique denotation, round trip of the text | `DeclsWellFormed`, `stripText?`, `WellFormedText` only | **open: §8.7** |
| every form of the inventory occurs in an accepted program whose run performs it | every step kind and transient choice only | **open: §8.7** |
| every clause kind can be refused | — | **open: G2** |
| `Erasure` over pairs of runs (no trace of an ended secret in the state) | cell erasure legs of A and B (at domain switches and at every free, quarantine and revoke), timed noninterference | stated; proved that the reading of a run of A keeps B's leg (`agree_erasure`), the converse is open and no separating run is known — a keeping re-creation preserves the owner on both machines (`Cell.keepsFor` on A, `KeepsAt` on B), so B's newest-creation owner is the switching domain whenever its keeping antecedent holds, and a device context's own switch already fires A's switch clause, one step before B's drained-access clause |
| `TimeIsolation` over pairs of runs | the clock prefix legs over A (`Ref.ClockPrefix`) and over B (`Axiomatic.ClockPrefix`) as conjuncts under the forced rows `32n + 1`, `32n + 2` and `14` of an `isolated n` declaration, under the fault gate (every clock reading is `Hw.clock` of the number of the start and the domain's own steps since it, strictly before the read); refuted at its deterministic domain `0` by a tick of `5` before a read of `7` | **prefix form stated; the strong form (the isolated domain's durations, hence readings, independent of every other domain) is open — a cell shared by grant between the isolated domain and another domain whose written value steers the isolated domain's control flow makes its durations differ (timed noninterference carries the observation equality meanwhile); the A leg is proved (`clockPrefixA`, `Proofs/Code/Time.lean`); the B leg (`Axiomatic.ClockPrefix`) is proved (`clockPrefixB`, `Proofs/Code/ClockPrefixB.lean`) and stands as a conjunct at the end of `GabbroGoal`, under the same fault gates: `Emits.clock` is pinned to `domainAtDet` (the domain of the read, and the domain at every tick/spec index before it), every clock read of a thread of B is such an `Emits.clock`, and on `Execution.ofList` readings `domainAtDet` equals every domain `DomainAt` names (`domainAtDet_readX_eq`, `Proofs/AB/Run/DomainDet.lean`, by uniqueness of `DomainAt` under the reading's spawn confinement), hence A's `s.dom` at the clock, tick and transient indices; the pin removes from the executions of B only clock values of executions that break `SpawnsConfined`. A restore rewinds the clock on neither machine ** |
| `WithinBounds`: stack, memory, cost, time | `budgetsMet`, `boundsMet` (live words, hold time), `MemoryWithin`, `HoldWithin` | **partial: G4 (stack, cost and memory of a domain)** |
| `I.Determined`, `I.Progress` | — | **open: G5** |
| `InvariantsPreserved`: every declared invariant holds wherever it must | a clause a core text carries is never false when it is reached, over A, B and S; the recovery invariant holds at every crash | **partial: that every written invariant stands at every point where it must hold is open with its forms (M₀.1–M₀.3)** |
| `gabbro_confined`: a component acts only with authority it was granted | — | **open: G6 (a component is a module)** |
| genuine modules loaded at run time, `gabbro_attested` | — | **open: G6 (with the module and measurement forms)** |
| the image of every target | machine S for x86-64 (§8.7 item 6), then the table of each target (§8.4) | **open: T1 to E5** |

The statements below keep the vocabulary of the promise. It is defined by the built names:

| Word of the promise | What it is |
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
`gabbro_ni` says, for the same programs and with the same definitions, that no secret leaks. Both hold for every
accepted program without exception. `a` ranges over RAW TEXT. The names are pinned definitions (§2.1):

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

**2.1 What the names mean.** `#print axioms` of the goal theorem is exactly `propext`, `Classical.choice`, `Quot.sound`.
`GabbroGoal` is ONE pinned concrete definition, and the pin covers every definition it depends on (a wrapper with an
unchanged hash over a changed helper fails). Bindings that are part of the definitions:
- Text: `a` is raw text. An independent, source-spanned parse relation accounts for EVERY semantic token of `a` (a
  parser that reads `print 1; print 2` as `print 1` violates it); the deployed parser is proved to agree with it.
  `WellFormedText` is grammar and typing as Lean predicates, defined without acceptance or any parser; printing and
  parsing round-trip modulo an explicitly defined trivia and canonicalisation relation. `Form` is the inductive family
  of the surface forms (§8.7). `Realises f a E` ties ONE occurrence of the constructor in `a` to its transitions in one
  admissible run (for a declaration form: its effect on the unit).
- Catalogue: `CatalogueWellFormed K` is an approved row selection whose composition is valid; `Accepted E →
  CatalogueWellFormed (catalogue E)` follows from `Local`. `Hardware K H` says the environment `H` behaves as the rows
  say on the OUTSIDE side of the interaction (when and whether it answers, mandatory answers included); permitted
  non-answers are explicit in the rows. `hw ρ` is the run's exogenous opportunity schedule (core steps, interrupt and
  delivery opportunities, and crash points with their recovery continuation under the persistence envelope) together
  with the total reactive outside policy; request-specific replies are separate events of the run, and an offered
  delivery is recorded even when the implementation fails to consume it, so a failure never makes a run inadmissible or
  unfair. `FairRuns K H` are the schedules and policies that are fair in the rows' sense — over hardware alone,
  independently of any program and of refinement success; the seventh conjunct proves that every such history lifts to a
  run from every admissible start of every accepted program denoted by raw text.
- Starts: `AdmissibleStart E H s` are the catalogue-conformant starts (every legal boot input, start assignment and
  initial outside state the rows allow), defined independently of loader success; every run starts at one. For
  EVERY admissible start a run exists and every admissible fair history lifts to a run from it, so a loader that
  drops a legal input is caught; a loader failure at an admissible start is in scope.
- Runs: `Runs E H` are exactly the maximal runs of the composition from the real loader and `start` under
  row-conformant outside behaviour, including finite stuck or failing runs, and are defined for every elaborated
  unit independently of acceptance; `Cut` covers every finite prefix, also one that issues an invalid request,
  violates authority, gets stuck or prevents a legal reply — an implementation failure stays in scope.
  `Cut ρ` contains every state of the run; `hw ρ` is its hardware projection.
- Loaded modules: a program may load modules at run time (LOW-LEVEL-SYNTAX-PLAN §4.9). `Genuine E ρ` holds when
  every module `ρ` loads is the image the verified compiler made from a unit accepted against the declared
  interface. The language does not check it; it is the program's logic (a hash from its own build, a signature,
  an attestation). `Runs E H` contains exactly the runs with `Genuine E ρ`, so every theorem holds for every run
  whose loaded modules are genuine; this is the one premise about program logic, and it is visible here. A
  program that loads no module satisfies it on every run, and `NonEmpty` exhibits a run with a genuine load.
- `GoalLegs` is the whole guarantee of every accepted program, not a list of leg names, with every leg for every
  accepted program: contracts, invariants, deadlock freedom, race freedom, ownership, authority, time and call logs. It
  is stated and proved over the machines of `core/` alone.
- Clauses: the written clauses (`requires`, `ensures`, type, module, lock and loop invariants, `decreases`) are
  formulas of the CLAUSE LANGUAGE (SYNTAX.md 7.2). Every formula of it has a meaning over the state, quantifiers and
  functions included; whether a checker can decide it is a second question and never part of the meaning (§8.11). For
  every clause the checker computes its verification conditions over the meaning of the body (weakest preconditions per
  function, the rely of the whole program from the declared invariants, lock invariants and unit boundaries, `old`
  snapshots, measures). A clause is accepted only when its verification conditions are valid; it is refused with a
  counterexample only when the counterexample makes one of them false; otherwise it is refused as not decided. A
  loop or a recursion whose clause needs an invariant or a measure carries it as a written clause or one the checker
  found, decided the same way. `ClauseKind` lists the kinds; the last conjunct of `NonEmpty` shows that each of them is
  really decided (it can be refused).
- Generated obligations: every partial operation without an `else` is guarded by a fact the checker decides (its
  guard is a verification condition like a clause), or it is refused; there are no run-time guards the program did not
  write. Internal deadlock freedom is decided by rank: locks by their lock ranks, and every `await` and join by the rank
  of the context or flag that can enable it, so no cycle of waits is accepted.
- `NI`: `SamePolicy` means the same total policies for the LOW outside choices (outside choice-givers,
  hardware scheduling, answers to low questions), defined on public history before either run; scheduler
  decisions made by program code and high choices stay inside the compared runs and are never equated by a
  premise. Both equality premises are pinned equalities of PUBLIC PROJECTIONS, never equalities of the whole
  object: `SameLowEnvironment E H₁ H₂` holds exactly when `H₁` and `H₂` satisfy the same catalogue rows and
  have equal low parts (public row parameters, the answers to low questions and the public answer metadata); their
  high parts (answers to high questions, secret device and outside contents) range freely, so two environments
  that differ only in a secret are always compared. `LowEqual E s₁ s₂` is the same equality of the public
  projection of two starts. The domain of comparison starts is defined independently of the existence claim; for
  every admitted run and every such start a comparison run exists from that same start (first part of `NI`):
  the two compared runs start at one and the same admissible start, as built in `SecureAFrom`/`Secure` over
  `execsBFrom` in `GabbroGoal` — no second, merely low-equal start is compared. `LowObservation` is the low
  trace: EVERY low event of §3.4 with its public metadata — outside questions, answer arrivals, committed device
  accesses with their addresses (a secret bit choosing between two public MMIO addresses is observed), public
  memory and outputs, low termination, the declared time of `timed` blocks, for declared
  constant-time code its control, address and cost observations, and speculative accesses under every predictor
  the speculation envelope allows. The two traces are related by `LowEquivalent`, a pinned relation:
  equal up to each declared release, differing only as that release authorises; the labelled-flow rule of `Local`
  that proves it is part of the checker (§3.2).
- `Erasure`: `StateWithoutLiveSecrets E ρ n` is the WHOLE architectural state at the `n`-th low event — every register
  of every core, every stack slot, all memory including released and quarantined regions, buffers lent to devices,
  outside-visible copies — with only the storage of high values whose lifetime has not ended removed. Its low equality
  says that an attacker who reads the entire machine at any low event learns nothing about secrets that are no longer
  live. The lifetime of a high value ends at its scope exit, its `consume`, the release of its region, its `take back`;
  the step that ends it overwrites its storage, so the program writes no erasure and the compiler may not remove it (the
  theorem of the compiler carries `Erasure`). In the base machines the erasure leg fires at every life-ending step — a
  free, a quarantine or a revoke of the cell, as at a domain switch: the cell's secret words are erased before that
  step. At a domain switch the leg asks for the secrets that would be left behind: a cell another running context of the
  domain still holds, live, stays in the domain and keeps its contents (`StaysInDomain`), and when the last running
  context of a domain leaves, the whole domain is erased. One cell needs no holder to stay: the durable cell of the
  domain, while it is live and no context holds a handle of it or after a crash until a start creates it again
  (`LeftDurable`). The end of its last holder may leave it in place, as a crash does, nobody can reach it, and only a
  creation for the same domain keeps its contents. Both exceptions speak of the cell at the address now, whichever start
  wrote the secret: what was stored before a crash lies in the durable cell created again since, whose holder keeps it.
  In the start that wrote it, the domain that wrote a secret answers for it, whoever owns the cell; after a crash the
  owner of the durable cell answers alone, whoever wrote (`State.ownedSecrets`, `AnswersFor` on B and S), since only the
  owner reaches the cell again: at every later switch out of the owner's domain the word was erased since, or the cell
  stays there or lies there as nobody's. A cell the program itself ended is no exception, since its end owed the
  erasure. A cell the leaving context itself holds or took over from a context it forced out, and one whose handle was
  passed to a context that has not started, is held, so it is then owed like any other. Every erasure of a secret of the
  domain happens before the switch, with one exception: a context that still runs in the domain has erased the secret
  itself; that erasure counts by its place in the run, since its context carries it when it leaves in turn. An eraser
  that has ended, was forced out or left the domain is waited for. The leaving context keeps nothing: its registers and
  handles are cleared at the switch. What the core still holds of the domain in its caches and predictors is not the
  erasure's subject: the timing cell the domain uses (`Hw.timingCell`) is apart from those of other domains under row 2
  or reset by `flushTiming` before the next one runs, and timed noninterference judges what it shows. Only storage that
  held a high value is overwritten, and the compiler may fuse the overwrite with a later write of the same storage or
  defer it up to the next low event, so a program without secrets pays nothing. The third part of `NINonEmpty` shows it
  is not vacuous: two compared runs store different secrets at event `m`, and those secrets have ended by event `n`.
- `BudgetsMet E ρ` (counted in architectural steps: speculative execution takes real time, which every clock, timeline
  and observation shows, but it is not charged to a budget or a hold limit, since the hardware may repeat speculation
  between two instructions without bound): every isolation domain with a declared budget — a share of cycles per period
  on its cores, a memory ceiling, a device bandwidth — receives at least that share in every period and its memory up to
  that ceiling, whatever every other domain does. It is stated on fair hardware histories, beside `¬ Hangs`, from the
  hold bounds and the dispatch obligations of §3.7; a budget set whose sum exceeds the platform's capacity is refused by
  `Local`.
- `TimeIsolation`: for two domains `A` and `B` declared `isolated in time`, everything `B` can observe —
  its outputs, its outside answers, and every clock it reads (cycle counter, per-core timer, the arrival times of
  its interrupts and replies) — is the same in two runs that differ only in `A` (its secrets, its inputs, its
  behaviour), given the same outside answers and start for `B` (`SameOutside`, `SameStart`). The time of every
  step comes from a TIMING semantics in which every piece of shared microarchitectural state the rows name
  (caches, TLBs, branch predictors, prefetchers, the memory interconnect) may change any step's duration
  arbitrarily, unless a row states that the state is partitioned (cache colours, way partitioning, bandwidth
  regulation) or reset by a named flush. `Local` admits an `isolated in time` pair only when each shared piece is
  either partitioned between them or flushed at every switch between them, when the switch takes a fixed time,
  when interrupts of one domain are not delivered while the other runs, when the SMT siblings of a core run
  contexts of only one domain at a time (core scheduling, LOW-LEVEL-SYNTAX-PLAN §4.21), and when two domains that
  share unpartitioned interconnect never run at the same time on different cores. A domain whose cores are
  not dedicated (`Hw.corePartitioned d = false`: an SMT sibling may run, the frequency may move) has no such
  guarantee from its timing cell alone: an outside noise step may touch the cell of a domain that is not
  core-partitioned even when the cell is partitioned, so the timing rows 1 and 2 demand
  `corePartitioned` for their domain beside the partitioning and flush duties above. So no timing channel remains
  between them on any hardware that meets its rows. The fourth part of `NINonEmpty` shows that `A` really
  differs in the compared runs.

**2.2 The safety theorem beside it.** The goal implies memory safety, invariant preservation, race freedom, TOCTOU
freedom and leak freedom through the refinement of `I`. As a safety net they are legs of their own, stated directly over
the runs of A and again over the executions of B:

```lean
theorem gabbro_safety :
    SafetyNonEmpty                                -- each of the six is violated by some run of some unit
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H, HardwareCore (catalogue E) H → ∀ ρ, Runs E H ρ →
      MemorySafe E H ρ ∧ InvariantsPreserved E H ρ ∧ RaceFree E H ρ ∧ ToctouFree E H ρ ∧ LeakFree E H ρ
      ∧ CryptoHygienic E H ρ
```

The six are defined over the machine primitives only, never over `I`, `Refines` or `Accepted` (a guard of §6 checks
their dependency closure), so an error in the ideal meaning, in the refinement or in the checker cannot hide a
violation. They hold on EVERY run, fair or not, and follow from `Local` alone:
- `MemorySafe`: every memory access is to an allocated, live (current generation), in-extent location through a handle
  the acting context holds with the needed right, with the type and width of the layout that generation was allocated
  for; no write to executable code; no release of a released or foreign object; a free one with the write right or by
  the cell's creator, an erase one with the write right; no integer becomes an address. Every releasable slot, frame and
  scope region is an allocation of its own (§8.3).
- `InvariantsPreserved`: every declared invariant (type, lock-protected, module, loop) holds at every cut at which
  no context is inside a writer of it, at every release and at every acquisition of its lock.
- `RaceFree`: in the run's happens-before over the base machines (`StepHb` in A, `Hb` in B) every two
  conflicting accesses (a common byte, one a write, one non-atomic) are ordered by happens-before; device
  registers only under linear device authority. An access covers 1, 2, 4 or 8 bytes of a word at a multiple of that
  number; two accesses of contexts of the program that share a byte but cover different ranges race even when both
  are atomic, since no vendor says what a read finds then (`Mixed` in A, `StartedAt` in `RaceFree` of B; an outside
  party writes any bytes and values at any time, so its width makes no access of the program race). Memory is normal
  or device memory from the creation of its cell. Between the two only the fences `before device` (what the context
  did before, then its write to the device) and `after device` (its read of the device, then what it does later)
  order anything (`deviceSync` in A, `ThroughDevice` in B); release and acquire order through normal memory, so a
  doorbell or a status read without its fence is a race with the device. The words over which a declared device talks to
  the program are device memory, and no context of the program does a read-modify-write on device memory, nor an
  exchange that fails there (`RegistersKept`, on A and on B): a register reached as normal memory would lend its order,
  and no vendor gives a read-modify-write of a register a meaning in general. A predicted load or a prefetch may read a
  register the program never reads, and such a read may clear a status or take the head of a queue: on hardware without
  row 56 a word of device memory changes at any time to any value (`undWrite`, on A and on B, for every cell of device
  memory), and a run with such a step is not memory safe. The row holds where the platform maps the region so that the
  processor makes no access of its own there: uncached on x86 (UC, not WC), Device memory on Arm, the attributes of the
  region on RISC-V. Write-combining memory (WC, on Arm Normal non-cacheable) admits predicted reads, so a platform that
  selects the row maps it only over regions where reading has no effect. A text that declares a device, declares an
  outside party or allocates device memory selects the row; the checker enforces it. An outside party counts, though it
  may write its cell itself: once it has granted the cell to the program, a confined party reaches it no more, and a
  stray read still does. Apart from these two fences this happens-before is **not** the RC11 graph: it has no fence
  edges and no release sequences (a releasing write synchronises only with an acquiring read that reads it directly, so
  it is narrower than RC11 there and race freedom over it is stronger, and the checker refuses programs that would
  synchronise only by a fence or a release sequence), and both machines have the language's own hand-over edge (a grant
  or share is ordered before every later step of its receiver), which RC11 does not have (a marked point and its
  requirement are ordered by neither machine: the program must synchronise them, `Required`), so their order and the
  RC11 graph are incomparable in general; on code runs they agree wherever the checker admits the synchronisation
  (locks, directly read release-acquire pairs, spawns and joins). One further edge is hardware order, not program
  synchronisation: an access or device write through a handle by an outside party happens-before a later revoke of the
  same handle (same generation, no crash between), in both machines alike. A revoke withdraws the mapping, and under row
  21 (`iommuFlushOnRevoke`, an invalidation that drains the translated requests, as VT-d and the SMMU provide it) the
  revoke is finished only once every earlier access of an outside party through that mapping has completed; row 21 is
  required of every text with an outside party or a device, so the edge is stated on the steps alone. It reaches only a
  revoke — a free or a quarantine of a shared handle stays unordered — only accesses before the revoke (an access after
  the revoke is refused by memory safety), and only outside parties: a context other than `0` that no step before the
  revoke spawns (a context of the program other than `0` is started only by a spawn, in both machines), so the access of
  a spawned context before a revoke stays unordered unless the program synchronises it. The bus side of a compromised
  device (§8.6) is such an outside party. What the program of the device did before the takeover happens-before the
  takeover, and the takeover happens-before every later revoke (no crash between), because the completed revoke has
  waited for the device whatever drove it: a driver that takes its buffer back with a revoke is race free against a
  compromised device as against a correct one. Against an erasure the accesses of a device count only while it is not
  compromised (`TakenOver`), as those of an outside party never do; the revoke orders them. Without row 21 a device
  keeps writing through its stale translation cache after the revoke, which the legs read otherwise. A completed revoke
  also gives the addresses back: a free through the writable handle of the revoked cell is memory safe once
  (`Reclaims`), and the next allocation there has the next generation. No clause asks for row 21: with the row no
  translation of the revoked generation remains, and without it an access that a stale translation lets through, like a
  queued write drained after the revoke, is outside memory safety whether or not the addresses were reused, so such a
  program stays refused. A free of a quarantined cell that was never revoked stays refused.
- `ToctouFree`: every committed outside effect is `ValidAtCommit` under every outside history the selected
  rows admit; no effect is authorised by an earlier answer.
- `LeakFree`: at every cut at which a context has ended, it holds no linear resource — region, handle, device
  value, lent region, module handle, lock, outside object — that it did not hand over, return to its provider or
  put into quarantine; at the end of a run every resource is back with its provider or in quarantine, and the
  quarantined ones are exactly those whose device did not give them back. A context that never ends owes it at
  every cut for the resources of its ended callees and scopes. A handle counts for a context only when the program
  gave it (`Owes`): the context created the cell, a context of the program granted or shared it, or the context forced
  out one that owed it; or the context used a cell a context of the program created while it held the handle, whoever
  gave it: a cell granted to an outside party and granted back is the program's again once it is used. A handle an
  outside party pushes on a context that never uses it is its provider's: no program can refuse it or wait for its end,
  so neither the leak leg nor the clause of `RaceFree` that orders the ends of a cell before the end or the domain
  change of its holder counts it. Every use of such a handle stays bound by the memory and race legs. A context may end
  with the durable cell in place, secret contents included, as a crash leaves it: the cell stays live, labelled and
  held by nobody, and only a recreation by its key in a later start reads it (`State.keeps`, `KeepsAt`, `CrashScoped`,
  `MemSafe`); the same on S for an exit and for a trap. A domain change still owes the durable cell, and a free of it
  erases its secrets first.
- `CryptoHygienic`: a number is used at most once with a key; a key is used only for the purpose of its cell and is read
  only inside a declared release; a value computed with a key loses its label only by a declared release that rests on a
  selected row, and only when it is the value of the function that the release names; no algorithm is chosen by an
  outside answer. The definitions, over A and over B, stand in §8.9. Which cipher, hash or signature a release computes
  is a function of the library, never an instruction. That a tag or a signature is genuine is what its row says about
  the function, never a consequence of an equality.

**2.3 Corollaries.** Two consequences of the theorems above are stated for users and pinned like them; they are
proved from `gabbro_goal`, `I.Determined` and the memory model, add no premise, and each premise bundle has its
`_satisfiable` lemma:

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

- `TargetNeutral K`: the selected rows name no target-specific entity (no CPU model, ISA register or instruction
  row); `H₁` and `H₂` may then be machines of different architectures. `SameAnswers` equates the outside answers,
  `SameChoices` the resolutions of the named choice points of `I.Determined`; `Effects` is the ordered effect trace
  of §1. So a program that resolves no choice point differently produces byte-identical effects on x86-64,
  AArch64 and RISC-V 64.
- `OnlySeqCst E`: every atomic access of `E` is `seq_cst` (locks, channels and `await` allowed). `Interleaving ι`:
  the RC11 witness of `ι` is one total order of all accesses that extends program order, and every read reads the
  last write before it. The user of such a program reasons over interleavings only.

**2.4 Hardware rows, the OS row, and other environment rows.** The catalogue rows a program selects are of three
kinds, and only the first two kinds are premises of the promise at all:

- `HardwareCore K H`: `H` satisfies the HARDWARE rows of `K` — CPU cores, memory and its ordering, MMU and translation
  caches, IOMMU, interrupt controller and timers, the timing, flush and partitioning rows, fault envelopes, random
  sources, attestation hardware, every DMA-capable device that no IOMMU confines (it can write all memory, so no
  software can defend against it; such a device is enabled only with its checked identity, LOW-LEVEL-SYNTAX-PLAN §4.6) —
  and the privileged software below the program that it cannot exclude (firmware in system management mode, a secure
  monitor, a hypervisor it runs under), unless a confidential-computing row isolates it. Four further hardware rows are
  selected by every accepted text, because legs rested on them silently as prose and each has an attacker step on A, B
  and S that only the row excludes: `noUndeclaredAccess` (kind 24: no party outside the declarations — no hypervisor
  without confidential computing, no system-management or secure-monitor firmware, no management engine, no tracer,
  debugger, profiler or core dump — takes an `undeclared` step: it reads or writes any word of the program's memory,
  reads any register (a stopped or preempted context's saved control included; a context that ends hands over its
  cleared control) and the flags on S, sets any register, the instruction pointer included, or S's flags alone; without
  the row those steps occur), `residentPrivate` (kind 25: the mapping stays resident and private, no copy of its pages
  leaves memory — no swap, hibernation or snapshot image — and no physical range is mapped again at a second virtual
  address; without the row a `copyOut` step places a copy where an observer reads it and an `aliasPage` step records a
  foreign mapping through which the legs refuse any access), `noPhysicalObservation` (kind 26: no physical measurement —
  power, electromagnetic or bus — and no remanence after a power loss observes a word or a control flow; without the row
  a `physObs` step observes any word and a `physObsCF` step a context's address and next address, no word, at observer
  level zero) and `noRestore` (kind 27: no snapshot restore, rollback, fork or duplicate of the running state; without
  the row a `restore` step rewinds the whole state, the uses of keys included, and a `fork` step clones the snapshot
  onto a second branch that runs on with the same keys and counters, so each branch may take one number again; the
  hygiene legs refuse both steps). Row 28 (`monotonicClock`), selected by every text that reads the clock, says that a
  reading goes forward. What a clock instruction reads is `Hw.clock` of the number of the start (the crashes before it)
  and of the steps its context's clock goes by, each with its context and duration: the steps since the last crash, and
  in a time-partitioned domain only the steps of that domain. So the clock of an isolated domain is a function of the
  start and of that domain's own steps. A clock may run on over a crash or begin anywhere: nothing relates the readings
  of two starts, and a program that keeps a reading in durable memory learns nothing from comparing it. The row asks
  three things of every start, with one resolution for all. The first reading is below `2 ^ 63`; it need not be zero,
  and hosts whose clock is a signed 64-bit count meet it. Every reading is below `2 ^ 64`. And there is a resolution `n
  > 0` with `min (clock s tl + t / n) (2 ^ 64 - 1) ≤ clock s (tl ++ ext)` for every later stretch `ext` of total
  duration `t`. A reading so never goes back within a start, need not move with every instruction, and moves by `t / n`
  at least until it stands at the last word. This is the most that readings below `2 ^ 64` and runs without end allow:
  every such clock stands still from some reading on, and the row leaves it no other place to do so than the last word,
  at least `2 ^ 63` above the first reading. A clock that shows one number for ever does not meet the row
  (`catalogue_monotonicClock_moves`), so a deadline within that span is reached. `ClockForward`, over A and over B,
  states what a program gets: every reading is below `2 ^ 64`, and of two readings of one start the later is no smaller,
  when neither domain keeps a time of its own or both are the same domain. Nothing orders a reading of an isolated
  domain and one of another domain. Without the row a reading is an arbitrary function of the start and the same steps,
  so it may go back, and a `clockJump` step may occur, which says that the hardware is of that kind and adds an entry to
  the outside's time. The time at which a party outside sees something is not a reading: it is `Hw.wall` of all steps,
  over crashes too, and no row bounds it, so the timed legs hold for an outside clock of any precision. S has no clock
  of its own: a program reads the time there with a call of its host contract (`SysIO.times`, call `12` of the generic
  contract), which is a call of the contract only where the text selects row 28 (`OsContract.clock`,
  `S.EffectsFaithful`). Its first argument names the clock: `0` the common one, any other number that of one isolated
  domain. The host promises of the readings of one clock in one start, whichever threads make them, that none is below
  an earlier one, and that the clock has moved by one at least with every `m` readings, for one `m` of the host, until
  it stands at the last word (`OsOk.timeForward`, `readings_forward`); so a program on S that polls the clock for a
  deadline comes to it, as on A. A crash is marked in the history of the host, and a start begins every clock anew.
  Nothing relates two clocks, and nothing else is promised, not even that a program first reads a number below `2 ^ 63`:
  on A too the clock may have passed it before the program looks. `SRealises` states that what a program does with a
  reading on S is what A allows: every run of S exchanges with the outside what a run of A does whose clock keeps row
  28, and every such run of A has a host that keeps the contract. The `clockJump` step of S is occurrence-only. A clock
  reading is labelled with the declared level of the domain it is made in (`Hw.domLevel`, which `rowsHold` ties to the
  text), joined with the control it is made under: timed non-interference allows the time a domain sees to depend on
  nothing above that level, whatever delays it, so the reading reveals no more; it is `0` where the domain holds no
  secret. The count a forced exit returns is labelled likewise, with the memory shape, the victim and the cells of the
  handles passed on. So a timer, a scheduler and a request with a timeout may branch on the time and then store, ask and
  send. `NonVacuous` states the accepted occurrence on A and on B: an accepted text that reads the clock, branches on
  the reading and stores after it (row 28 selected), with a run whose clock read observes the timeline sum up to that
  step. Row 29 (`stableHw`), selected by every accepted text (`rowsOfText` itself appends it), holds every row field
  over the whole run; the clock frequency may move under it, since durations follow the timing cell and a noise step
  sets the cell of every domain that is not core-partitioned (a fixed frequency is part of rows 1, 2 and 37 only).
  Without row 29 the modelled effects are a fault or register glitch where their own fields forbid them, a crash, warm
  restart or write-back where crashes are excluded, a noise step on a partitioned timing cell or on the cell of a domain
  that is not core-partitioned, a patched transient run (no speculation barrier, no code-following speculation, buffer
  sampling and store bypass on) and buffer sampling past the speculation settings. Without row 29 a firmware or
  privileged-software flip of any other row field is a visible `hwFlip` step on A, B and S (the flipped semantics is not
  modelled in every guard; the legs refuse the step itself, and every accepted text selects the row, so no accepted run
  takes it). Row 30 (`noPartialReset`), selected by every accepted text (`rowsOfText` itself appends it), forbids a
  partial reset of any started context: without it a `resetDev` step on A/B resets one started context, program or
  device (the cells it created lose their contents, its handles dropped, all queued device writes forgotten and its
  cached translations kept, its control back at its entry while the rest runs on, memory and locks of the rest
  untouched) and on S restarts one thread (its buffer lost, memory and mappings untouched); a warm restart is the row's
  other attacker step on all three machines. A register glitch may also set the address (a `glitchPc` step on A and B,
  rip and flags on S), under the same gate as the plain glitch; rows 7 and 29 together exclude it on every accepted
  text, and on B it is fixed environment choice for fault masking like the plain glitch. Row 31 (`zeroesFresh`),
  selected by every accepted text, zeroes a fresh allocation's words in memory and durable contents; without it an
  `allocFresh` step creates the cell with the earlier owner's free contents labelled top where read unwritten (never for
  a keeping allocation, which recreates the durable cell with its kept contents either way). On S row 31 is the host
  duty `Os.zeroesMaps` (the host zeroes a fresh range only under that field), and `SHw.memPartitioned` and
  `SHw.corePartitioned` likewise have no S step (as `imageIntact`, they name deployment duties). Rows 4 (`bounded`), 9
  (`multiCopyAtomic`) and 14 (`timingFlush`) have no S counterpart in `hwOkS`: row 9 always holds on x86 TSO; rows 4 and
  14 hold only on A/B, because S has no duration or flush step for them to bind (like rows 13/21). Row `32n + 4` bounds
  an instruction by `n` per unit of its work (`workWords`): one unit, and one more for each word an allocation, an
  erasure or a persist goes through, each page a cell is mapped, unmapped or protected by, and each handle a forced exit
  passes on, so a budget over them counts the cell's size. On S, row 37 binds `SHw.fixedFreq`, row 5 binds `SHw.doit`
  and `SHw.valPrefetch = false`, and row 12 binds `SHw.storeBypass = false`: the deployment duty is `SSBD` on, a control
  apart from the timing mode. A transient run does not end with its thread: past a stop or a domain switch it goes on in
  the following code with the registers it has (`Instr.passable`), on A and B as on S; a switch may also be taken with
  its registers cleared. Three speculation rows name the rest of the transient envelope, each field defaulting to the
  vulnerable case: row 12 (`speculationFollowsCode`) holds only with `Hw.rsbSafe` and `Hw.bhiSafe` — a return-stack
  (Retbleed/SRSO class) or branch-history (BHI class, BTB trained by a sibling) redirect reaches any address past the
  code's successors without them, on A, B and S alike, so the deployment duty is IBRS/eIBRS plus return thunks, the SRSO
  mitigations, an IBPB on entry and the BHI mitigations; row 15 (`bufferSamplingOff`) holds only with `Hw.divStaleSafe`
  — without it a transient division or remainder forwards a stale quotient of an earlier division, possibly another
  context's (AMD Zen 1's class), modelled on A and B as a `divStale` choice taking a shared-register-file value or any
  value at the top label (`1 <<< 64` joined with the operand and control labels), as a forwarded quotient of unknown
  provenance — labelled never lower than the join of the sampled, operand and control labels, and at top in the second
  case so no leg can rely on it (on S the core's last quotient answers only under the same gate, and its values are
  among A/B's, since the top-label case covers any value); and row 10 (`speculationBarrier`) is the switch a timing
  flush shares with a fence — a flush without a serialising fence does not stop younger µops, so flush serialisation is
  a deployment duty of the row. Three attacker classes have a step on every machine and are excluded only by the row
  that names them: host remapping, merging or aliasing of pages (kind 25's `aliasPage` step, beside its copy out),
  reading a register or setting S flags without setting a register (kind 24's `undRegRead`/`undFlagsRead`/`undFlagsSet`
  steps, beside its word and register writes), and a physical trace that decodes control flow without observing a word
  (kind 26's `physObsCF` step, beside its word observation). A frequency change is a noise step: `Hw.dur` reads the
  timing cell the step sets (`Hw.corePartitioned`, above); row 37 (`Hw.fixedFreq`) says that no operand causes one. A
  per-device reset of queued writes (only device `d`'s pending writes forgotten) has no step yet; today every queued
  write is forgotten on a `resetDev`. On B a restore is the hardware event `.restore`, which `CryptoHygiene` forbids in
  every execution; its effect on the contexts is not modelled, since every execution containing it already breaks that
  leg. On S the undeclared steps are excluded by kind 24 through `hwOkS` together with the step guard; `OutsideKeeps`
  removes the runs in which an undeclared party accesses memory or a confined party does through no open window, which
  kinds 24 and 0 justify. A link row (`authenticLink`) states whether the wire into the program is authentic: without it
  the environment may delay, reorder, duplicate, discard and corrupt linked messages in flight (payload only, the label
  fixed), a sender's crash retracting nothing already sent; with it no message is forged on a fed question at the
  context the wire names (`Wire.dst` on A and B, `SLink.dstOf` on S; a forged receipt by a thread of another context of
  the receiving program stays allowed, as on A and B outside the wire's context), and linked messages arrive in the
  order sent, exactly once and uncorrupted. A memory row states that memory holds what was written only together with a
  hammering defence — in hardware, or guard rows between domains that the checker decides for the program's frame
  allocator (LOW-LEVEL-SYNTAX-PLAN §4.22); DRAM without one has no selectable row. Three further hardware facts are
  named fields with rows of their own, because legs rested on them silently: freshness of the random source (row
  `freshRandom`, kind 17: each ask answered at most once, independently of every earlier draw and of everything the
  outside chooses; the declared weights are the semantics of the `random` question, not of the device or the host; a
  uniform word is declared by its size, `uniform`), the platform keeping the image and the runtime's bookkeeping intact
  (row `imageIntact`, kind 18), fairness of hardware and host (row `fair`, kind 19), and the hardness of the function a
  declared release computes (kind 23, with the release as its argument, §8.9). Row 18 is a deployment duty: all three
  machines hold image and bookkeeping apart from the data memory, and without the row a change of either is the step
  `hwFlip` at field `18`, which the legs refuse (what a changed image then does is not modelled); the row names what the
  deployment owes (RX/W^X pages, IOMMU protection of the image region, ECC over code and metadata, the loader delivering
  exactly the elaborated image), and every accepted text selects it so that no leg claims the duty for hardware without
  it. No leg assumes any of them without its row, and the probabilistic legs name the field in their premises: they bind
  once-per-ask (on S: the structural `OnceS` clause (always, and implied by `ValidSF`), the ask is the call) and draw a
  random answer's payload afresh at the declared weights only under `freshRandom`, with premises and probabilities over
  the same field-dependent histories; without the row the payload is the adversary's (on S, the host's answer as
  picked), so they quantify over every source whose picks are machine steps, replaying and correlated ones included, on
  A, B and S alike; the progress legs quantify over fair runs themselves, the shares legs over runs fair with every
  positive bound (no leg takes row 19's named bound as its bound -- the legs are stronger); row 19 is the named
  assumption that real runs are fair -- no step reads the field. Rows come only from the text, and none is added for a
  program beyond what `rowsOfText` itself appends (rows 29 and 30 always; the text's own selection syntax counts as its
  selection: `declare constTime n` selects row `32n + 6`, and no `declare os` selects host contract `0`; a `declare row`
  of kind 6 is well-formed only with a declared `constTime` line (`DeclsWellFormed`), so the constant-time legs are
  never vacuous for such a text): the goal requires every accepted text to select rows `7`, `18`, `19`, rows 24–27 and
  row 31 (always; see above), row 29 always (selected by `rowsOfText` itself), row 28 with a clock read, a `bounded` row
  `32m + 4` with a declared budget or hold limit (without it the declared bound itself need not hold), row 30 always
  (also selected by `rowsOfText` itself), row `3` without a fault envelope, row `17` with a declared random question or
  guessing bound, rows `10`, `12`, `15` and `23` with a keyed operation or a key allocation, rows `12` and `15` with a
  secret, and with either rows `5` and `37` or the named channel in place of each (a label above zero anywhere: a
  declared question label, the clearance of an outside party whose provided memory carries that label, or the domain
  level of a declared device whose writes carry it; a declared random, privacy or guessing bound, a labelled allocation
  or send, or a constant-time comparison), row `32c` for every declared outside party and every declared device `c`, and
  rows `9`, `13`, `21`, `22` with a declared device or outside party (row `9`, `multiCopyAtomic`, makes the
  sequential-consistency coupling of every context that is no outside party unconditional for accepted texts), row `32n
  + 2` (`partitioned`) with every `isolated n` declaration, and row `14` (`timingFlush`) always with an `isolated n`
  declaration, and row `20` with a declared session, so the `cpuFaults = false` premise of the legs follows from the
  visible rows through `rowsHold`, and `faults = false` only without a fault envelope.
- The OS row (`os`, named per hosted platform): the declared contract of the host operating system of a hosted program —
  syscall semantics and scheduling fairness for the program's threads. On the hosted target the contract carries the
  same two named fields as the hardware rows above: `fairSched` for scheduler fairness and `freshRandom` for the host's
  random service, the latter tied by the contract field `OsOk.freshRandom` (answers to inputs independent of the host
  history, the memory and the mappings seen; the tie is one-sided — selection forces the field, the field may be set
  without selection — and on S the draw replacement of the probabilistic semantics applies under the actual field
  `Os.freshRandom`). Firmware calls (UEFI, SBI, PSCI, BIOS) are NOT OS rows. A system may give the number of a thread
  that has ended to a later one, while a handle of a start on S names that start for ever. The row therefore says only
  what the system does with its numbers and the words it is given, and the translation owes, as part of the proof that
  an image realises S, that the word a join waits for belongs to one start and is written by the system once, when the
  thread of that start has ended. The host's answer relation takes the host history (every earlier call and answer, with
  the thread that made it) as an argument, so a stateful host (file offsets, sequence numbers, time, thread-local state)
  is representable; the start of a thread takes the history as well, so one start call may start its thread and an equal
  later one fail (it then returns `-1` and starts none; under a blind output path the choice is alike on blindly alike
  histories); a stop call signals its thread (once in a start: a repeated stop of an already signalled thread signals
  nothing new), which stands still at an instruction boundary once its store buffer has drained (`SStep.stopNow`): an
  interrupt drains the store buffer of the processor that takes it, and only at one does a host take a thread off its
  processor. So no store of a stopped thread reaches memory after its standstill (`no_store_after_standstill`). The
  exchange and the passing of its handles to the stopper happen at the call, the clearing of its registers at the
  standstill, so tgkill-like hosts satisfy the row. The call returns before the standstill; who reuses the memory of the
  thread waits for it with a call that returns only when that thread has ended (`Os.awaits`, call `11` of the generic
  contract).
- The OTHER ENVIRONMENT rows: firmware services, outside software across a channel, foreign callers of an `entry`,
  guests and VMs, network peers, devices confined by an IOMMU or by `dma` values. No leg of the promise names them as a
  premise (nor the correct behaviour of a declared device, §8.6): every answer of such software is an unbounded outside
  event (every value of the declared type is possible), and every safety, flow and erasure leg holds for all of them.
  Where a guarantee used to follow from such a row (freshness of provider memory, zeroed or disjoint handover), it is
  checked at the boundary when it arrives, or the checker refuses the program.
- `gabbro_goal`, `gabbro_ni`, `gabbro_safety` and every theorem of §2.3, §2.5 and §2.6 quantify over
  `HardwareCore`: refinement of `I`, every leg, the six safety properties, NI, `Erasure` and `TimeIsolation` hold
  while every environment party behaves ARBITRARILY within the authority the hardware grants it — it may answer
  anything at any time, never answer, change shared memory while it is read, call entries in any order and
  reentrantly with any register and stack contents. Only progress (`¬ Hangs`, `ClassProgress`, `BudgetsMet`) needs
  the OS row together with the hardware rows (fairness from the OS row for hosted programs, from the hardware
  rows for cores on bare metal), and its leg in `Refines` names exactly those as its premise. A scheduler in
  the image (written in Gabbro) is no axiom: its fairness is a theorem about it, or user logic.
- `NonEmpty` proves `Hardware → HardwareCore` and exhibits an accepted program with a run in which an environment
  party breaks its row, so the weaker premise is really used.
- The compiler carries it at every boundary to foreign code, and only there: an `entry` reachable from foreign
  code switches to its own stack, takes its arguments only as declared, copies shared input once, and clears every
  register that the declared result does not contain before it returns or yields to foreign code. Inside Gabbro
  nothing changes, so internal code pays nothing.

**2.5 Hardware faults — optional protection.** The theorems above are over hardware without silent faults (§7). A
program may additionally protect chosen parts of itself against bit flips; nothing is protected unless the program says
so, and an unprotected program is compiled exactly as without this section. The forms are those of SYNTAX.md 13.5:
`declare rules: policy(faults:, most_faults:)` selects the fault envelope, `protected[T, .detect]`, `.correct` and
`.authenticated` protect a stored value, and `@protected(.detect)` or `@protected(.correct)` before a function or a
block lets it run more than once (X29).

- Levels: `detect` — every corruption within the envelope is detected (a code with the envelope's distance);
  `correct` — a corruption the code can correct is corrected silently, a larger one is detected; `authenticated`
  — a keyed code detects ANY corruption, also beyond the envelope (Rowhammer patterns, multi-bit bursts), except
  with a probability of at most `2^-k` for the declared `k`, stated over the probability semantics of `ProbGuarantees`.
- Storage: protected data keeps its code in memory, in caches, and when spilled to the stack; protected functions
  and blocks also protect their stack frames, return addresses and the code they run. Execution: a protected
  function or block runs twice (`detect`, results compared) or three times with voting (`correct`), with its
  inputs reloaded from protected storage each time; the copies may run on different cores when the envelope
  names per-core faults.
- Every read of protected storage and every comparison of a redundant execution is a check of something unknown — the
  hardware's integrity — that the program asked for by writing the protection. It has an `else` path with the error
  `Fault`: written at the read, or taken by the enclosing function, whose error type holds `Fault`, and `Local` refuses
  a protected access without one. A failed check never ends the program.
- Where a selected row guarantees the same detection in hardware with synchronous delivery to the reading context
  (ECC memory whose uncorrectable error is reported with its address before the value is used), the compiler
  implements the protection of that storage by the hardware and emits no software code; registers and execution
  units have no such rows on today's hardware and use the software forms. A glitch of a register or
  execution unit may also set the address (`glitchPc` on A and B, rip and flags on S; the next address
  is any word below 2^64), under the same gate as the plain register glitch; rows 7 and 29 together
  exclude it on every accepted text, and on B it is a fixed environment choice for fault masking.
- Cost: only where the program writes it — a code update per protected write and a check per protected read
  (`detect`, `correct`: a few cycles per word; `authenticated`: a keyed hash per block), two or three times the
  time of protected functions and blocks, and the space of the codes.

```lean
theorem gabbro_faults :
    FaultNonEmpty                                 -- a detected and a corrected fault in runs of accepted programs
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H, HardwareCore (catalogue E) H →
      ∀ φ, WithinEnvelope (catalogue E) (protectedPart E) φ → ∀ ρ, FaultyRuns E H φ ρ →
        ∃ ι, I.Runs E ι ∧ Refines E H ρ ι
```

- `φ` is a fault schedule: bit flips in storage and wrong results of execution steps at chosen points of the run.
  `WithinEnvelope K P φ` holds when every fault of `φ` hits only the protected part `P` of the program (protected
  storage, protected frames and code, protected executions) and stays within the fault model of the selected
  envelope row. `FaultyRuns E H φ` are the runs with those faults injected.
- In `I`, every protected read and every redundant comparison has the `Fault` outcome as a catalogue event,
  enabled only when `φ` hits that part; so a faulty run refines an ideal run in which the program either sees the
  written value or takes its `Fault` path. The whole promise — `Refines` with every leg — holds for such
  runs; a fault outside the protected part is not covered (§7). A program whose whole state and execution is
  protected therefore gets the full promise under every fault of the envelope.
- `FaultNonEmpty`: an accepted program with a fault schedule within the envelope whose run takes the `Fault` path, and
  one whose fault is corrected and whose run has the same effects as the fault-free run.

**2.6 Composition, determinism, attestation and privacy.** Four more theorems, each stated over the same pinned
definitions, each with its non-emptiness conjunct and the `_satisfiable` lemma of its premise bundle:

```lean
theorem gabbro_compose :                        -- programs connected by checked protocols
    ComposeNonEmpty
  ∧ ∀ E₁ E₂ w, Accepted E₁ → Accepted E₂ → Dual E₁ E₂ w → Accepted (E₁ ∥[w] E₂)
    -- composition holds under `faults = false ∧ cpuFaults = false` for every composed program's
    -- hardware, over A, B and S alike: a fault step may flip the word that selects which message
    -- is sent, so linked traces need not walk the session protocol on faulting hardware

theorem gabbro_deterministic :                  -- parallel blocks; same answers, same allocation outcomes
    DeterministicNonEmpty
  ∧ ∀ a E, Denotes a E → Accepted E → ∀ H₁ H₂ ρ₁ ρ₂, HardwareCore (catalogue E) H₁ → HardwareCore (catalogue E) H₂ →
      Runs E H₁ ρ₁ → Runs E H₂ ρ₂ → SameAnswers ρ₁ ρ₂ →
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

- `E₁ ∥[w] E₂` connects the endpoints listed in the wiring `w`; `Dual` says each pair of connected endpoints carries
  dual protocols. A ranked wiring is part of composite acceptance, next to `Dual`: the composite checker refuses an
  unranked wiring (a cycle of waits `a → b → a` deadlocks), and the deadlock clauses carry no rank premise of their own.
  The composite is an accepted program, so `gabbro_goal`, `gabbro_ni` and `gabbro_safety` hold for it — deadlock freedom
  across both programs included, since the protocol ranks extend the wait ranks. The two programs may run on two
  machines; the channel between them is then a catalogue row (a network link) whose answers are checked like every
  outside answer. Linked messages travel through an in-flight buffer the environment may delay, reorder, duplicate,
  discard and corrupt unless the `authenticLink` row is selected, in which case the composition legs are stated over
  those buffer runs, with authenticity, order and exactly-once delivery from the row. A peer that is not a checked
  Gabbro program is an outside party under §2.4.
- `ParallelBlock E` ranges over the `parallel for`, `parallel … and …` and `reduce` blocks of `E`; the checker
  decides that their branches write disjoint places, use no atomics and make no outside choice, so their end state
  is the same on every schedule and every target.
- A context's course ends with its end (`endCtx`); an answer arriving afterwards is input to the run without
  course effect, since the ended context takes no further program step.
- `compile a` is the image the verified compiler makes from `a`; `Verifies q h` checks a quote against a hash,
  `RunsImage m i` says machine `m` runs image `i` from its measured boot on. A digest that passes through a register is
  truncated to a word there, so no injectivity of the hash over register outputs is assumed: a collision is a possible
  event that no leg excludes, against an unbounded opponent. Equality of a digest or a tag is therefore no authenticity:
  whether an image or a quote is genuine is program logic (`Genuine`), never a consequence of the equality. After step
  E4 the attested machine has the whole promise of `gabbro_goal` for `E`.
- `DifferentiallyPrivate ε law s`: for every two values of the source `s` that differ in one record, the law of the
  low outputs differs at most by the factor `e^ε` on every event; `budget s` is its declared budget, and the
  checker decides that the releases of `s` stay within it.
- `Component E` ranges over the modules, libraries and functions of `E`; `EffectsOf m ρ` are the effects of `ρ`
  executed by the code of `m` (outside questions, device accesses, outputs, memory writes outside `m`'s own
  storage, authority transfers); `Granted m ρ e` is the authority `m` holds when it commits `e` — what it was
  passed as arguments, what it created itself, and what its declared imports give it, nothing else. Since
  authority is held and never looked up, a compromised or hostile dependency can neither reach the network, the
  file system or a device nor read another component's memory unless it was given that authority. The statement
  is over the runs of A and B, like §2.2. `ConfinedNonEmpty`: a component that commits an effect without its authority
  exists in a refused program, and an accepted program whose component uses granted authority.
- Accelerator code needs no theorem of its own: kernels, their code and argument values and the special-unit
  cells are forms of the language, and the driver is ordinary program code, so `gabbro_goal`,
  `gabbro_ni` and `gabbro_safety` cover them.

**2.7 The trusted vocabulary and the checks of the statements.** Every guarantee is stated in one small vocabulary, the
reference machine `Ref`, and three proved checks keep the statements from saying less than their names:

- **`Ref` is the trusted vocabulary.** `Ref` is the state and the steps of machine A: memory as a map from locations to
  values with an owner, a generation and a label, contexts, questions and answers, and the authority each context holds.
  Machine B states the same guarantees again over event graphs of its own (§7.1). Every safety property of §2.2,
  `LowObservation`, `Erasure`, `TimeIsolation`, `LeakFree`, `CryptoHygienic`, the confinement of §2.6 and `BudgetsMet`
  are defined over these two machines ONLY. The program runs on them and on nothing else (§8.6), so no translation
  stands between a run and a guarantee, and no step of a program can stay unseen by them. The forms, `lower`, the
  grammar, the checker and the compiler are proved against them and trusted for no guarantee.
- **The declarations.** The inputs of the statements that come from the source text — the constant-time duration,
  budgets, memory and hold limits, the recovery invariant, the outside parties with their clearance, the channels with
  their party and level, the starting domains and the selected catalogue rows — are read from the program text itself by
  the small trusted reader `DeclText` (lines `declare …`); the model supplies only the code a text elaborates to and the
  checker, and every accepted program declares only in the listed forms (`DeclsWellFormed`).
- **Textbook implications.** `MemorySafe` implies spatial and temporal memory safety in their standard
  formulations (every access in bounds of a live allocation, no use after free or double free); `RaceFree` implies
  data-race freedom in the C11 sense; `NI` implies termination-insensitive noninterference in the standard
  two-run formulation; `ToctouFree` implies that no effect depends on an answer older than its commit. Each is a
  proved theorem over the pinned definitions.
- **Every conjunct is used.** For the legs with executed independence theorems below, for every conjunct of every safety
  property, every leg of `GoalLegs` that a program can break and every part of `NI`, `Erasure` and `TimeIsolation`,
  `ConjunctNonEmpty` exhibits a program whose run violates exactly that conjunct and which `Local` refuses; replacing
  any such conjunct by `True` makes one of these theorems false, so no part of a definition is decoration. In the built
  goal the refuters stand as conjuncts of `CodeModel.NonVacuous`, each over a well-formed text (the `DeclsWellFormed`
  refuter, the text-leg refuter and the closedness refuter excepted — the closedness refuter shows a text whose lines
  all parse to forms past its header but whose successor check refuses it, the successor check being part of
  well-formedness itself, so no well-formed text over the elaboration is unclosed): for the A/B legs executed
  independence theorems in `Proofs/` exhibit them, while for the structural legs (entry bound, boundedness, closedness,
  S image closure — every present S instruction and each successor (targets, fall-through, syscall return) holds an
  encodable word, where running past the end would trap on S though a CPU decodes the following bytes — the device tail,
  the text leg) the refuter conjuncts are asserted there and no executed independence theorem exists yet — that
  remainder is open work, like the clause kinds below, and `ConjunctNonEmpty` claims nothing about it beyond the
  asserted refuter. Two further classes have no program refuter: definitional conjuncts (the unconditional elaboration
  and site-map pinning, the start leg `AdmissibleStart (M.start p)` — definitional, since the start is by definition the
  empty start — and the unconditional `Splits` of the program rules, whose templates are pinned with their forms), and
  the clause kinds, whose refusers remain open (the G2 row above). The start leg being definitional for the model's own
  start does not make start contents vacuous: `AdmissibleStart` admits every durable contents the declared region holds
  (free at a start, `State.at`), free entry registers at the top label (`AdmissibleCtl` — no text form hands a register
  over at a declared public label, so there is no declarable public entry parameter), and a free timing-cell state.

**Starts.** The A safety legs, the B legs (`execsBFrom` at every `AdmissibleTCtl` and every start image `img`/`ua0`: the
durable contents and the timing-cell state the execution starts with, read by `ReadValue`/`ReadsAt` at a first read, by
`DurableImage` at a first crash, and by the `uarchAt` fold from `ua0`), and the relational, probabilistic (under the
same fault gates as the canonical legs: secrecy under `faults = false`, the probabilistic guarantees under `cpuFaults =
false` only; composition holds under `faults = false ∧ cpuFaults = false` for every composed program's hardware, over A,
B and S alike, because a fault step may flip the word that selects which message is sent), progress, shares,
determinism, composition, effects/flows/answers and fault legs quantify over every such start at the text's declared
domains and region on both machines; the A→B reading coupling is stated at the canonical start and from every free start
at its corresponding start image (`execsAFrom … → execsBFrom … s.durable ua` at the same execution, from an entry
control agreeing with A's (`CtlAgrees`: same address, registers, labels, handles, messages and release marks per
context)). Inside a run, a crash restarts every context from a `RestartCtlOk`/`RestartTCtlOk` control, free admissible
or canonical chosen per context independently on both machines; the timing-cell state is not reset by a crash but
carries over unchanged — a warm restart keeps its timing cells, caches and predictors (`CStep.env` keeps `u.uarch`;
`uarchAt` folds on over a crash) — so only the first start's timing state is free, on both machines alike.

**What earlier programs left.** What a start or a crash leaves in the registers may be anything the machine held before,
so the flow and answer legs follow every context from the labels of the control it starts with (`Shadow.start`,
`Shadow.keepDur`; on S `Taint.start`: every register but the stack pointer, which the operating system sets, and the
flags at the top label). The relational legs compare runs that hold the same leftovers (`SameLeft`), so they do not see
one shown by an address, a branch or a time. The flow legs therefore let no instruction the program executes read a
leftover, in every accepted text. On A and B this is one rule of the text (`Code.WritesFirst`, in `FlowsKept` and
`FlowsKeptB`): on every way through it from every entry, and straight on past every instruction, as a transient run may
go past a jump, a lock or a stop, no number and no handle register is read before it was written. It costs nothing at
run time and asks nothing of a register the text does not read; a text that only stops satisfies it. It is no demand to
write everything at the entry: a handle has no constant to be written from, and the devices of a text are contexts of
the same code with programs of their own. So everything an instruction reads was written by its own context since its
last start (`Code.WritesFirst.read_written`, `read_writtenB`). On S, where the registers of A are placed by a compiler
and an instruction has undefined bits, the text clears first (`SImage.ClearsFirst`, in `S.NoDownFlow` as
`S.ClearedFirst`): wherever a thread stands, each register and the flags are clean of leftovers, or the text goes on
with nothing but constants into registers and comparisons of clean registers until they are. A start costs at most
fifteen moves of constants and one comparison. An image that only exits does the same first: the exit call shows its
registers. A thread a call starts may hold what any register of its parent held; the parent is clean at the call, and so
is the child. A transient run shows no leftover either, on hardware whose speculation follows the code and which samples
no buffer (rows 12 `speculationFollowsCode` and 15 `bufferSamplingOff`): the same script runs as long, takes the same
time and shows the same whatever the registers not yet written hold (`Code.WritesFirst.transient`, `transientB`,
`ClearsFirst.transient`; on A and B row 15 says so of the time of an instruction and the trace it leaves: they follow no
register it neither reads nor writes, a division, an allocation, a hash and a send, whose time is free otherwise,
included). So no leftover reaches an instruction, transient ones included, exactly in the texts that select rows 12 and
15: every text with a label above zero or a key is forced to (§1), and every other text may. In a text that does not
select them a transient run may be sent past the writes from the entry on, and a stale buffer may be sampled, so a
leftover may show in a time or a trace; so may the time of an instruction that does not name the register. That breaks
no guarantee of such a text. What it holds itself is public, its leftovers of an earlier run of the same text too, and a
leftover changes no result, since only a transient run reads it. What another text or the loader left there is theirs: a
text with a secret erases it before its registers go to anyone else, and that text selects the rows. Forcing the rows on
every text would add an assumption about the hardware and its cost to programs that have nothing to hide. `NonVacuous`
refutes each of the two rules alone: a refused text all of whose effects flow well and which only reads a register
before it writes it, and one whose image shows nothing on any run and only does not clear first. The leftover has a bit
of its own (bit 64), which no label of a text has, so a branch on a declared secret stays with the relational legs. A
fault changes a value, not its label, on S as on A and B: a vote on copies of a public word is public after a fault, and
a secret stays one in a byte a fault hit. The answers a hit word came from stay with it on S, where the currency leg
binds on faulting runs too, so that a vote may act; A and B mark the word (`Ans.phantom`), and their currency legs bind
on fault-free hardware. What a corrupted value may do within the fault envelope `FaultsMasked` binds: on A and B a
context sends, writes, creates, ends, passes, starts, compares and locks exactly as in a run without faults until it
detects one, and a run of S has a run of A, with no more faults, that exchanges, marks and locks the same (`SRealises`).
A word an image stores wrongly and nobody ever sees breaks nothing, and every safety leg binds on the faulting run
itself. A system call of S is judged by its number, its control and all its argument registers (`Taint.args`). A thread
a call starts has the label of that call as its control.

**Durable contents.** The first creation of exactly the declared region (base and size) keeps the contents it finds, as
a recreation by its key does (`State.keeps`, `KeepsAt`), so recovery code reads what an earlier start persisted; any
other creation zeroes its words. What is found has the label of the region the text creates over it, on S as on A and B
(`Taint.found`), the contents of the first start included, which no step of the run stored. Three rules keep a found
content from being read below its label. Every creation overlapping the region must keep (`CrashScoped` on A and B,
`MemSafe` on S): same base, size, domain and kind, and a label never below that of the cell before, over every crash of
the run. An accepted text with a durable region does not select row 8, so its guarantees bind on the runs with crashes,
whose restarts are its later starts. It selects row 11 (`persistAtomic`), eight aligned bytes persisting as a whole: A
and B restart with whole words, so a torn word an S run shows after a crash has no run there (`SRealises`), and none on
a processor that tears no word (`S.Portable`). The recovery invariant is owed from every free start whose contents
satisfy it (`Decl.recoverFrom` on A and B, the premises of `CrashConsistent` on S); from contents that violate it only
the invariant is not owed, every other guarantee is. The premise loses no real start: every start but the first stands
on a crash image of an earlier run, which satisfies the invariant, and the first start has zero contents, from which the
canonical legs demand the invariant without a premise, so a text whose invariant fails on zero contents is refused where
its hardware may crash. The remaining restrictions, stated not hidden, are exactly these empty-start legs: the `ScOnly`
B-to-A coupling, the deterministic transport coupling, and the B ideal leg (`implB` over the canonical `execsB`; the A
ideal half is stated from free starts, the B half is not). The proof that every run of A is an execution of B
(`ARunsAreBExecutions`) stands from the canonical empty start; from an arbitrary catalogue-conformant start at its start
image it is stated in the goal and open in `Proofs/`. `ExecutionOf` is `ExecutionOfFrom` at `TCtl.init` with the zero
start image. Both take the outside clearances: an outside creation is owned by the party's starting domain and carries
its clearance label, an outside grant or share carries the clearance as its shape field and puts its handle after those
the receiver holds (`State.given`; a handle the program passes comes first), so no outside party moves a handle the
program picks by its place, and a program takes an outside party's handle at the places after its own; a forced exit
passes the victim's handles before the forcing context's own; and an outside preempt takes exactly the handles the
victim holds with their creation labels and the party's clearance as its shape field, as A's outside steps do. A context
forced out runs nothing more in its start. A context that stops and goes on later, as a time-sliced kernel needs, comes
with step M₀.0c (X6). Because `Thread` itself now allows a free crash restart, that alias now admits a strict superset
of the former `ExecutionOf` (a crash as first event with a free restart) — an intended co-widening with A's `CStep.env`,
which strengthens the universal legs over it and eases only the existential targets (`execsA→execsB`, transport, ideal),
synchronised on both machines. Separately, the model's loader field is judged in the goal (`LoaderOkFreeCtl
M.loadFree`): a loader that rewrites contents or labels a register below the top label fails that conjunct, while a
program that breaks its recovery invariant from contents satisfying it, or that reads an entry register, is caught by
the free-start quantification itself (no leg reads `M.loadFree`). The `NonVacuous` refuters of the free-start legs are
such texts: refused well-formed texts that keep the canonical single-run guarantees (`AGuarantees`, resp. `BGuarantees`)
from the empty start and break the free-start leg from an admissible free start by reading an entry register it never
wrote; each refuter isolates its free-start leg against that canonical single-run family only, not against every
canonical leg. Their witness hardware selects row 8 (`crashes = false`), so no canonical run of the refuter text reaches
a crash restart and the entry-register reading is reached only from the free start.

**Writes of devices.** Likewise DMA is not coherent or flushed by platform fiat: without the `dmaCoherent` row a device
write enters a posted-write queue at its word, and a drain makes a queued value the word's contents for every context —
`drainDev` lands the newest queued write at the word and drops every queued write there, `drainDevTo` lands the one
queued write it names (its value, or without the `persistAtomic8` row a torn value between the word and it) and drops
only that entry, so queued writes of different devices land in any order afterwards. Before its drain a queued value is
seen only by an outside read of the word without the row, which may return the word, its durable contents or a queued
device write at the word; with the row an outside read returns the word. A stale value read after the drain, or a dirty
cache line overwriting a neighbour word after it, is not modelled. Row 13 is therefore coherence *and* visibility after
completion: coherent at once, and visible to all once completed. The reading of a code run is faithful only under the
`dmaCoherent` row: without it an outside read may return a queued device write the reading's reads-from cannot name, so
`Faithful` of the reading carries the row as a premise; row 13 is forced for every accepted text with a device or an
outside party, so no goal leg changes. In B every drain names its pending write (the `Temporal` existence clauses for
both drains, over the segment since that write with no drain ending it — for `drainDevTo` no landed drain consuming that
entry (FIFO among identical queued writes) — crash or reset between), a queued write synchronises with the drain that
lands it, and a landed drain at a word is an interval end for `FreshIn` at that word exactly like a coalescing drain; on
A an access and a landed drain of another context's queued write at its word, and a landed drain and an erasure covering
its word, are races (`StepRace`). Against an erasure only the accesses and device writes of contexts of the program
count (a device until its bus side takes it over): what an outside party writes is no secret of the program, it was
cleared for what it reads, and only the revoke after the erasure orders it. A device may still write through a stale
cached translation of its own after the program ends the cell by a revocation, a free or a quarantine, or after it lost
its own handle by granting it away, ending or changing its domain — one stale entry per holding context, forgotten by
that context's own flush and cleared like the queue by a crash. The `iommuFlushOnRevoke` row guarantees the flush at a
revocation of the cell and at the party's own loss of its handles; under it an entry stays only where another party
freed or quarantined the cell while the device still holds a handle of it (`StaleAllowed` in A, `StaleBefore` in B), so
a program that revokes a device's handles before it ends a cell is reached by no stale access; and eight aligned bytes
persist atomically only under the `persistAtomic` row; an asynchronous stop of a single thread is an outside step, and
under the `noSignals` row (`22`) the host stops no single context of the program and lets no handler run in one, so no
outside `preempt` step occurs there (in A and in B alike: it needs `noSignals = false`). A text that declares a device
or an outside party selects rows 9 (`multiCopyAtomic`), 13 (`dmaCoherent`), 21 (`iommuFlushOnRevoke`), 22 (`noSignals`),
30 (`noPartialReset`, selected by `rowsOfText` itself) and 56 (`deviceReadsQuiet`, the only one of them the goal does
not ask for by itself: a text without it has a run that breaks memory safety, so the checker refuses it), visibly in its
catalogue selection (rows 29, 30 and 31 are selected on every accepted text, row 28 on every clock-reading one) — so on
every accepted text with a device the queued path is not taken at all: it stands in the legs to make a violation of them
visible on hardware without the rows, exactly as the coherent write is checked, and no accepted program may rest on the
queue's delay. On machine S there is no DMA step of either kind: devices act only through the host contract, whose
outside writes are immediate coherent byte writes behind that contract, and rows 13 and 21 have no S step (on S they
bind only the existential hardware choice of `hwOkS`, never a step of the machine).

**Memory an image has for itself.** An image of S may hold memory the program does not name: a compiler keeps there the
values it has no register for. It is a region like any other to every leg of S (mapped, live, disjoint, race-free,
within its label and the memory limit, its secrets overwritten and the region ended before its thread exits or switches
its domain), allocated with a kind no cell of the language has (`privateKind`) and ended by an operation of its own
(`finishPrivate`); neither leaves a mark, so the runs of A stay the ones the image realises. `PrivateKept` lets no other
context and no party have it: it is never granted, shared, made read-only, revoked or durable. A memory fault or an
unconfined party reaches it as it reaches any memory, while a register of A is out of their reach, so an image of a text
without the rows `reliable` and `confined` keeps no value of the program there.

**Locks of an image.** The words in which an image keeps its locks belong to no thread: every thread that takes a lock
changes them, and no order between threads exists before. The image declares them for each lock (`CodeModel.lockMemory`,
`SDecl.locks`), as part of the memory its file asks for, which is zero at every start; no region covers them, and
nothing ends them before the program does. `MemSafe` lets an instruction touch them only as the work on that very lock
(`OnLock`): a locked instruction that writes nothing secret, after which the thread takes or releases that lock before
it makes a system call or does any other operation of the language. What a lock guards stays in regions, held, given and
ended like every other, so an access to it without the lock, or after its end, breaks the same legs as before.

**Memory of the file.** A host may refuse every mapping call, and the program has no refusal to show for memory it never
asked for; so the file of the image asks for this memory, and the loader maps it, zero, before the first instruction of
every start (`CodeModel.ownMemory`, `Os.loaded`, `OsOk.loads`), or the program does not start. The image allocates its
private regions there without a call.

**Looking for an answer.** A `take` of A never waits, and a program that takes a bounded number of times goes on without
an answer. S has a call for it (`SysIO.looks`): one call returns the answer and whether there was one. With an answer it
is an input like every other (`SStep.call`), without one it exchanges nothing and says so in a register (`SStep.miss`);
it never waits, and at every look the outside chooses anew which of the two happens (`OsOk.looksAgree`), so the host may
never answer, answer late, or answer after the program stopped looking. In the generic contract it is call `9` with
`rdx` not zero, which returns the answer in `rax` and zero in both registers without one. That is no call of a given
kernel: `recvfrom` of Linux answers in memory and leaves `rdx`, so the contract of a kernel has to state its own
registers for a look. Whether an answer came is public, on A, on B and on S, for a question of any label: an empty
`take`, a look that finds nothing (`miss`) and a wait a signal ends (`intr`) carry only the labels of the question's
number and of the control, and every observer knows them (`envIn`). The network and the host see that a message comes,
and a login that asks for a secret password must be able to go on and to answer in public (such a login is within the
flow legs on A and B, `login_flowsKept`, `login_flowsKeptB`, and an image of it shows no secret at a system call,
`LoginSteps.shows`). Nothing else follows from it: what the answer said stays secret, and `Secure` with time shows every
system call of a program, on a channel of any level, at the same time in a run whose secret answers are zero, so when a
program asks or sends tells no secret either (`arrival_tells_no_secret`). An image may still wait for an answer (call
`0`), but only where the program itself may stand still: when on a fair run of S a thread neither ends nor shows
anything more, A has a run, fair to every context but the devices, that explains the whole run of S and nothing beyond
it (`Matches`: the same exchanges in both directions, no more faults, the same marks, the same contexts ended), in which
its context runs on for ever and shows nothing more either (`StallsAsA`, a clause of `SRealises`). So no image turns a
bounded number of takes into a call that waits, and none looks for ever where the program gives up, not even where A
would hang on another answer or on a fault that S did not have. And a thread of S asks only what its context asked: at
every answered call, look and wait of a run of S, its context has on A, in the same start, asked the question more often
than it was answered (`AsksAsA`). So a look that finds nothing hides no question from the comparison, and a thread
stands at a look, and is excused as one that waits, only while a question is open. A question of a context is open while
the context asked it in this start more often than answers to it reached the context in this start (`openAsk` on A,
`Execution.OpenAsk` on B, each counted on its own machine). A `take` shows nothing while its question is open, and the
newest answer otherwise. Every answer counts: one that comes before it was asked for, or a second one, counts for the
next question, and a question never asked shows what arrived, as a linked message does. A crash begins both counts anew.
An effect that cites an answer as its authority needs one that came after the ask. A thread at a look waits for the
outside as a context at a `take` does (`WaitsOutside`), so a program that looks without a bound keeps the progress leg
on both. The runs of A an image has to realise include those that leave a question unanswered (`AnswersAsked`: an answer
comes after its question, where its context, not yet ended, stands at an instruction that reads it: a `take` of the
question or an effect that cites the answer as its authority. One that comes earlier is seen by nothing before that
place, and one to an ended context by nothing at all; a thread that has ended makes no call, so no image has that
exchange. This narrows only which runs of A an image has to realise: every leg over A holds in runs with such answers
too. So an image pays one system call for a question, at the `take`, and none at the `ask`). Both runs start with the
same words in the durable region, whatever a former use of the disk left there (`CodeModel.initOn`: eight bytes of
`Os.startDurable` to a word, and no other byte is persistent, `OsOk.persists`): from every such content each run of S
has its run of A, and each run of A its run of S on a host that hands the content over. So an image that looks once and
ignores what comes later realises no program that looks again. The memory a file asks for is whole pages, base and size
(`CodeModel.loaded`).

**Memory given and given back.** The memory limit of a domain holds on S for what the host gives away, not only for what
the image marks (`MemoryWithin`): the pages the image is loaded with and the pages of every range a call of its threads
mapped, from the moment of the call until a call asks the host to take the range back (`HeldMap`), add up to at most the
limit. So an image that maps memory and never marks it, ends a region and never gives it back, or takes memory and
reports it as refused stays within the limit like every other. The host maps whole pages; how large they are is part of
its contract (`SysIO.pageBytes`, 4096 in the generic contract), so the checker counts each array at whole pages of that
size, and the words of a cell on A and B are never more. A mapping the host was asked to take back and keeps is the
host's own. An image gives memory back to the host with a call of the contract (`SysIO.unmaps`, call `10` of the generic
contract, `munmap` on Linux), so a program that allocates and frees in a loop does not use up the address range: the
call names one whole mapping, and answered with zero it takes it out of the mapped ranges (`SState.mapped`), from which
alone the host keeps a new mapping apart (`OsOk.disjointMaps`). Its contents are gone for the program: an access traps
(`SStep.memTrap`), and a new mapping there reads zero under row 31, which every accepted text selects. The host may
refuse with any other word, and the range stays mapped; it may also answer zero and leave the range mapped
(`Os.leavesMapped`), and then maps nothing else there. Answered with zero, the call has brought the stores of its thread
to memory (`SysIO.drains`: the kernel makes the page unreachable for every processor before it returns), so none lands
in what the host maps there next, and it happens before every later mapping over the range, by whatever thread
(`STrace.Sync`: the host hands out no range it is still taking back). So two contexts that never synchronise may
allocate, free and unmap in a loop and race nowhere. A plain store is two accesses on S, the instruction and its arrival
in memory, and the arrival is atomic where the store was. The arrival happens before every later arrival from the same
buffer and every later step of its thread that leaves the buffer empty, as x86-TSO keeps them; so what a context wrote
under a lock is ordered before the next holder's accesses. On runs without a warm restart, which row 30 excludes for
every accepted text, this orders no two steps of which none is an arrival, and accesses without synchronisation race as
before. Two accesses conflict only at a byte both touch, so an access of no bytes conflicts with none. The zeroing of a
new mapping is a write (`STrace.WritesMem`): a load of the fresh zero is ordered after the mapping, not after an atomic
store from before the unmap. A host that maps over a range still mapped breaks its contract, and the machine shows it:
the bytes there read zero and `MemSafe` fails. `MemSafe` lets an unmap name only a range that is mapped as it stands,
never the durable one, and only after every region in it was given back in happens-before, by a free or by the end of
private memory (`FreesFrom`): the host may map the range again, and memory quarantined or revoked is not to be used
again; an access or an allocation after it needs a mapping made after it. Secrets are overwritten before: `Erasure` on S
asks at every end of a region, private memory included, that each secret word stored in it was overwritten with zero
after the store and before the end, in happens-before, as A and B ask at every free, quarantine and revoke. A store that
itself writes zero under secret control is its own overwrite: a loop under a secret branch that never joins may erase
and free as over A, and a run in which the same store writes another value owes the overwrite. The program cannot reach
them later, and the zeroing of a new mapping at the address, or a zero stored there after it, makes up for nothing. A
thread that exits by its own call holds no secret in its registers and flags. Those of a thread forced out are cleared
at its standstill (`SStep.stopNow`), and the copy the host saved with its context is the host's own, reachable by nobody
the model lets observe a thread, since only registers of a live thread are sampled. A word that only a fault of memory
touched is no secret of the program and need not be overwritten. The host may map again where it unmapped, and in
another run elsewhere, so the determinism leg of S compares an address by the mapping it lies in (`placed`: the mapping
of the same context with the same number) and records nothing of the private memory of an image, whose words may be
addresses the host chose.

**Open.** Open work of the model: a host that stops a single thread without row 22, yet without handing that thread's
handles to the outside party, is not yet carried by the legs (they would have to carry the stop without giving the
outside party rights beyond its confinement); it is recorded as open, not assumed away. An outside party's write reaches
every word of the pages its handle covers, in A as in B, with no regard for the cell's slot layout: a DMA device writes
every word the same way, so a program that ends or reshapes a cell an outside party may still write breaks memory safety
in both machines alike — on the queued path exactly as on the coherent one (the queued write is checked as a writing
access, and its drain only while the entry's cell still lives in its generation). The one regard the model pays the
layout is the recording: at a slot start the recorded type and width are the slot's, at a hole (an interior word,
padding, an untyped field) the recording is free and the leg marks the access.

## 3. The definitions

**3.1 Text and meaning, and the base of every form.** There is one way from a source text to its meaning:

```
source text --Parse--> forms (Lang/) --lower--> core text --A, B--> runs
```

`Parse` is the source-spanned parse relation of §2.1 over the grammar of SYNTAX.md; it is unambiguous, and printing and
parsing round-trip in both directions. A form is a constructor of one inductive family in `core/Core/Lang/`; it has no
machine of its own: what it does is what its core text does. The base calculus of all forms is therefore the core text:
the instructions of `Trusted/Instr` with the declarations and clauses of `Trusted/Decl`, executed by A and by B. Beside
`lower` stands a small meaning of every form in the words of the language, and the theorem that both agree (§8.7 item
2); it catches a wrong translation, and no guarantee rests on it. Where a form of SYNTAX.md and the model disagree, the
model is changed first or the checker refuses the form by name.

**3.2 Acceptance.** `Accepted E` says that the checker of the model accepts the core text `E` in every declared
configuration, decided symbolically over the configuration space, so no configuration that is never built can hide an
error; a unit without flags has one configuration. It is a computed function of the text.

- `Local`: the rules of the language as a predicate on the text — types, ownership, lock ranks and wait ranks, units,
  provenance of outside answers, waits only on conditions, a stack bound, catalogue rows selected by name, the
  labelled-flow rule, every partial operation guarded by a decided fact or an `else`, and every written clause valid
  through its verification conditions (§2.1); data shared with a handler is accessed by the interrupted context only
  under the mask, and a lock shared between a handler and the context it interrupts is refused. `Local` is a predicate,
  not an algorithm, and it is not claimed to be decidable.
- **What is proved of a checker `C`**, with `answer E` one of `accepted`, `refuted w` and `undecided c`:

  ```lean
  theorem checker_correct  : C.answer E = .accepted     → Local E
  theorem checker_explains : C.answer E = .refuted w    → Falsifies E w
  theorem checker_open     : C.answer E = .undecided c  → c ∈ conditions E
  ```

  `Falsifies E w` is a concrete witness of the violated rule: an assignment that falsifies a verification condition, an
  index out of range, a cycle of lock or wait ranks, a flow path from a high source to a low sink, an unhandled
  `else` channel with the answer that reaches it, a configuration that fails. `undecided c` names the condition that was
  not decided and claims nothing about it. Nobody gets a bare "refused". There is no `accepts ↔ Local`: with
  quantifiers and products no checker has it, and no guarantee needs it.
- **What a checker must at least decide** is a promise of use, stated apart and proved apart (`checker_minimum`): the
  formulas of the class that SYNTAX.md 22.7 names, up to the sizes it names, are never answered `undecided`. Two
  checkers that keep the promise may differ above it, and a program that both accept means the same. How a checker
  searches is no part of the language and no part of any statement ([CLAUSE-SEARCH.md](CLAUSE-SEARCH.md)).
- **Every leg follows from `Local`**, not from the way it was decided. So the goal holds for the acceptance of the model
  and for every other checker with `checker_correct`, the deployed one included (§8.4).
- There is no user premise and no proof of a clause, and no clause is checked at run time unless the program writes that
  check itself, with the path taken when it fails. A program whose clauses are true but whose invariants or measures are
  too weak for its verification conditions is refused with the failing condition.
- The checker reads only the text and the catalogue; never the machines A, B or S, an image or a run.

**3.3 The catalogue (`Hardware`).** Pinned, reviewed Lean objects in the repository: target-table rows, CPU, MMU,
interrupt delivery, devices, firmware, operating-system interfaces, float hardware, the loader. A program SELECTS rows
by name and never writes one. A row's vocabulary is hardware and environment entities only; it never mentions the
program's functions or carriers except through regions granted to it. In the built catalogue the rows above are kinds 17
(`freshRandom`), 18 (`imageIntact`), 19 (`fair`), 20 (`authenticLink`), 21 (`iommuFlush`), 22 (`noSignals`), kind 23
(hardness of a declared release) and kinds 24–31 beside kinds 0–16, and a text that selects a kind above 31 is refused.
A kind that reads no argument — every kind except 0, 1, 2, 4, 6, 16 and 23 — is selected only with argument zero, so `k
∈ rowsOf` is literally the kind chosen; three rows stand at argument one of such a kind: 45 = 32 + 13 (`messageOrdered`:
an interrupt of a device is a write behind all its earlier writes), 54 = 32 + 22 (`lineDelivered`: an interrupt line
raised while enabled is delivered at least once after its last raise) and 56 = 32 + 24 (`deviceReadsQuiet`: no access
the program did not make changes a word of device memory). Satisfiability is proved jointly for the rows a platform
uses. Hardware events in a run come only from rows. Same-address-space foreign code (`extern fn`) does not exist;
in-image bindings are ordinary Gabbro functions.

**3.4 The ideal meaning `I`.** Defined for every `E`, independent of the compiler and the image.
- **No second machine.** `I` is the set of runs whose units are whole. A step of `I` is one whole unit of one context,
  executed indivisibly at its linearisation point, or one event of the hardware or the environment (interrupt delivery,
  a translation-cache fill or drop, a reply, a crash, a delay). A form has no rule of its own in `I`, so the ideal
  meaning and the machines cannot disagree about what a form does; they differ exactly in atomicity. An `I` step carries
  the summed cost and time of its steps, so `WithinBounds` and the time observations of `NI` have their source there.
- Each thread steps exactly as its source says; shared state changes only at declared synchronisation points. A unit is
  a stretch of one context with at most one point visible to other contexts or to the outside (an atomic operation
  another context can read, a wait, an outside question, a device access, a durability event); `I` takes the whole unit
  at that point, its linearisation point. The order of source effects (internal effects included) is pinned by the core
  text; where mapping a whole unit at one point would reverse a recorded effect against another context's effect, the
  unit is interleaved there: other contexts and the environment may take any number of steps between any two steps of
  it. In the built form (`WholeUnits`, `core/Core/Trusted/Ideal.lean`) this is said directly over the run, with no
  second run to construct: if a hidden step of a context `c` and a step of anybody else, before or after it, touch one
  word, then between the two lies a visible step of `c` or the end of `c`. `RefinesIdeal` demands it of every run,
  wherever the run stops. So nobody touches inside a unit a word its hidden steps touch, however many contexts alternate
  with it, and every such run is, up to exchanging neighbours of different contexts that touch no common word, one in
  which every unit stands in one piece and each context keeps its order (`whole_contiguous`, proved for A, B and S). On
  A the rearranged sequence is again a run (`implOf_contiguous`, `implOf_contiguous_quiet`): from the same start, with
  the same visible steps in the same order and the same steps of every context, to a state with the same memory, durable
  contents, cells, handles, locks, messages and controls. It may differ in time alone: durations, timing cells, the
  timeline, the measured times, and what a transient run did, which leaves nothing but time. A clock reading shows the
  same number: the refinement reads the machine under the clock of its hardware, and the rearranged run is a run under
  some clock, for one clock fixed for both would show the time of the rearranged run. The theorem asks for steps inside
  their cells and for starts of contexts not yet started, which memory safety and the spawn leg give (`stays_of_safe`),
  for a run without a memory fault, and for units whole against the write-backs of the cache too (`ImagesWhole`): a
  write-back matters only where a hidden step of an open unit writes the word, whose durable image between two writes of
  the unit no rearranged run shows. On B the rearranged sequence is again an execution but for time
  (`ExecutionOfFrom.rearranged`, for accepted texts `rearrangedB_accepted`): the same events, each reading the update it
  read and citing the answer it cited, the visible ones in the same order and the events of every context in the same
  order, under every clause of an execution that is not about time. It is not shown to be one with times, and with the
  times unchanged it is none: a clock reading shows the timeline, which counts the ticks before it, so a hidden tick
  exchanged with a reading changes what the reading shows. The theorem asks for an execution without a memory fault, on
  hardware whose devices are coherent (row 16) or whose words persist whole (row 11). Over S the rearranged sequence is
  a run of S from the same start with the visible steps in the same order and the steps of every thread in the same
  order (`rearrangedS_accepted`, `SRun.rearranged`, rows 7, 29 and 30, no memory fault). Its state is the one of the
  given run in all a program can read; only stale words of the store buffers and the last quotient of the divider
  differ, so a transient run or a sample may see other values. The outside keeps along it what it was given
  (`OutsideKeeps`). Whole units are no demand of their own on A and B: a hidden step touches only cells its context
  alone holds, and nobody else reaches a cell before a visible step passes it on or its life ends, so the memory legs
  give them (`refinesA_accepted`, `refinesB_accepted`), on a host that restores no snapshot (row 27, A), on hardware
  without undeclared accesses (row 24, B) and without partial resets (row 30), rows every accepted text selects. On S
  they follow from memory safety, `SharedMarked` and row 30, on a host that restores no snapshot (`refinesS_accepted`):
  a plain access stays hidden on S only if no other thread and no party outside accesses the word, before or after it,
  without an allocation of the word between the two (in durable memory: at any time), no other thread flushes its line,
  allocated its region or ends it while the first one still runs, and no window onto it is open. An allocation, the end
  of a region, a give, a protection and the begin of a wait are visible there. The extent of a region stands in the
  trace of S, not in its state, so S says apart (`RegionsWhole`) that a step which makes or ends a region touches its
  words: between it and a hidden access to one of them lies a visible step of the accessing thread or its end; this
  follows because memory of a region is allocated again only after the region was freed (`Disjoint`, as on A and B). A
  plain store into durable memory is visible on B and hidden on S: on S it only fills the store buffer
  (`plain_durable`), and what reaches memory, and what a crash leaves, changes at the drain and the flush, which are
  visible (`drain_shown`). Visible is every step another context or the outside can observe, among them an atomic
  access, an access to a shared cell, a write of the durable region, an effect that cites an answer (its answer may
  arrive at any time), and every step that changes or reads the shape of the memory (allocation, release, grant, share,
  quarantine, revocation, protection, a start and its refusal). Which words a step touches is read exactly, a step on a
  whole cell touching the extent of that cell, and a write a device queues touching its word. The hardware's own steps
  touch none: a fault of memory or of a register, a transient run, a sample, noise on a timing cell, a write-back or an
  eviction, a bare observation (rows 25 and 26); other legs judge them. A crash and a restore end every context, a
  forced exit its victim, whoever forces it, and a reset the context it restarts. On S a store leaving its buffer, and a
  flush that takes effect, complete an earlier step of their own thread, and only against the other threads they count
  as foreign. Every unit has PROVED mover obligations (§3.6). A stretch with several visible points, or without those
  obligations, is several units. An answer, noise, a write-back, a device drain or an eviction may arrive anywhere
  inside a unit: it is a step of the environment at its own place in the run, and the unit is judged by the words alone.
  Over B an instruction's effect, tick and touch are separate events of one unit. The instruction reads its domain's
  timing cell once, when it runs: at its event, or for an instruction without an event at its context's next event: its
  tick, or an answer that reaches the context before the tick. An instruction that reads what arrived (a take, a pick)
  runs at its tick, with no answer between the two: otherwise two executions with the same events could differ in
  whether it took the answer, one of them in no order a run of A has, and neither determinism nor the coupling to A
  would hold. The tick charges the duration of that reading, and the touch changes the state it finds, whatever other
  contexts and the outside did to the cell in between. So no execution is stuck on a pending part of an instruction:
  every execution of B in which a started context has not ended goes on, inside the executions of B, to one where the
  context owes nothing, by at most its own tick and touch (`CodeModel.execsB_pays`, `CodeModel.execsBFrom_pays`).
  Sequential consistency over B compares, for every context that is no outside party (the contexts of devices, which run
  the text's code, included), the threads of two executions with the non-reading ticks dropped (the timing of
  instructions that read no answer, which an answer may pass and which an execution ending or crashing after an effect
  may lack); every effect, answer, reading tick and crash keeps its order. The own threads of the outside parties are
  not compared: they are hardware that may buffer its stores towards itself, which A, taking their writes one by one,
  does not show; every value a context of the program reads of them is compared in the thread of that context. Handlers
  and NMIs are cut by the same rule and are movers against the steps of the unit they interrupt; their exclusion from a
  context is proved from the concrete mask, ownership and NMI semantics, never assumed from a local mask. Every rule of
  `lower` names its units and their mover proofs.
- Asynchronous operations are split at their actual visible events: an outside call inside a lock section is
  acquisition, request, arrival of the reply, continuation and release, each its own transition, with the lock held
  across them. The ARRIVAL of an outside reply is a visible event in global order, matched at the same global event in
  `I`; an arrived but unconsumed reply is part of BOTH states across unit boundaries, and only its consumption by the
  context may wait. An operation with several effects at different times (e.g. `flush`: send interrupts, run remote
  handlers, wait for acknowledgements, release frames) has one `I` transition per effect. The translation cache of every
  core is state of `I` and of the implementation (a finite set of cached cells; hardware fills a cell from a present
  table entry and drops any cell at any time, a catalogue row). The release of the frames of a revoked mapping is
  enabled only when no core caches a translation of the range; the shootdown (send, handler on every existing core,
  acknowledgement) is the protocol that makes it true (`FlushProtocol`, which names every existing core), never a side
  effect of the release. No step of `I` or of the implementation may clear another core's cache atomically. `protect`
  (rights narrowing) is staged the same way: its first step narrows the table and records a pending narrowing token
  without touching any cache, the completion step (`flush` of the token) is enabled only when no cell of the range is
  wider than the table, and the invariant `TlbRightsCovered` says a cached cell grants more than the table only inside a
  pending narrowing. `map` maps only pages with no table entry and no pending release token, and `tlbCovered_reachable`
  proves that no cached cell of such a range exists, so `map` needs no clearing of the range.
- States carry lock owners, the ticket queue and hand-off, so a lock section with several units keeps ownership,
  hand-off and its protected invariant. A wait is enabled exactly when its condition holds. Lock acquisition is
  strong-fair (carried by the language's queue/ticket lock).
- Atomics behave as written: `seq_cst` truly sequentially consistent; `acquire`/`release`/`relaxed` with exactly
  their RC11 outcomes, with `po ∪ rf` acyclic (no load buffering). The compiler preserves it without a change of
  the model: on AArch64 and RISC-V, after every relaxed load, relaxed exchange that fails or read of a relaxed
  read-modify-write that is not followed by an ordering instruction before the next store, it emits a branch on the
  loaded register, which both architectures order before every store after the branch in program order (AArch64 `dob`,
  RVWMO preserved program order rule 11); the ordering holds across calls and returns, and no later pass folds the
  branch. The branch may be left out where a lemma over the target's order shows that `po ∪ rf` stays acyclic without
  it: where only stores to memory of the program that is not atomic follow before the next ordering instruction (in a
  race-free run no other context reads them before a release, which orders the load too), and where a branch or an
  address of the program already depends on the value. Until that lemma is proved for a target, the branch stands. On
  x86-64 TSO it is free. For non-atomic loads a lemma shows that in a race-free run every reads-from edge into a
  non-atomic read from another thread is covered by a happens-before path ending in an acquire, which is already
  ordered. The lowering theorem carries it. An ideal run carries ONE execution witness (reads-from, coherence, SC order)
  consistent with RC11, chosen together with the prefix map of §3.6 — neither one current value per location nor a
  freely chosen plausible value per read. Units, their linearisation points and their mover obligations are stated over
  the two machines.
- Authority, lifetime, isolation and the reason of every blocking are part of the state and step rules: a stale
  handle or a revoked capability has no step; an intended wait names its false condition and where it comes from.
  `I` distinguishes an INTERNAL deadlock (a cycle of joins, locks or waits whose conditions only the other members
  can make true — e.g. two threads each awaiting a flag the other sets after its own wait) from a specified
  outside non-answer of a catalogue row; an internal deadlock includes a lone `await` that no context can enable
  and every closed set of waiters. Lock cycles are excluded in every program by the lock ranks of `Local`. The
  absence of every other internal deadlock is the deadlock clause (§2.1): with its proof none is reachable,
  maximal cuts included; without it a reachable internal deadlock is a blocked state of `I` — the program's logic,
  never a violation of a guarantee.
- Scheduling: contexts the language runtime schedules are dispatched by the runtime with a generic dispatch
  proof. Contexts a program's own scheduler dispatches are scheduled inside `I` by that code: its choice is part
  of the program's logic, and `I` starves a context exactly when that code does. The boundary: starvation is
  logic only when it follows from the program's own scheduler executing in `I`; once that code dispatches a
  context, executing the dispatch is a language obligation. Dispatch and step obligations are defined at the
  current cut, before a scheduling choice can hide an eligible context.
- Outcome type pinned to two kinds: a written value or reason exit, and a catalogue event. A failed run-time check is
  never an outcome: it continues on its `else` path. No logic, budget, check or visibility stop exists in `I`.
- `I.Determined E`: deterministic up to named choice points (scheduler order at sync points, environment answers,
  explicit choice forms, the reads-from and coherence choices of the RC11 witness); no garbage values (every value
  has provenance from inputs).
- `I.Progress E`: every non-final state has a step or is blocked, and blocked only at a lock, an `await`, a join,
  an outstanding catalogue question whose enabling condition is false, or a HARDWARE DELAY: a context whose
  opportunity is withheld in the exogenous opportunity schedule of the run (a core that stops advancing with a
  runnable thread and no outstanding question) waits in `I` exactly as long.
- Crash and recovery: units are split at every durability event; the crash state of `I` is the state at the last
  unit boundary together with the persistence envelope's choice over the pending persistable writes.
- Observations: environment questions and answers, device accesses, outputs, stops, and the declared dimensions —
  time inside `timed` blocks, memory where bounded, labelled information flow.

**3.5 The implementation runs.** The implementation rules of the base are the rules of A (`Trusted/Machine`,
`Trusted/Code`) and, written independently, those of B (`Trusted/Axiomatic`), over the core text. No rule is guarded: an
access without a live handle holding the needed right, a racy access, a release of a released or foreign object, an
effect authorised by an earlier answer, a broken lock discipline is executed as the machine would, and shows as a broken
leg. From `Local` it is proved that no run of an accepted program breaks one. The step that ends the lifetime of a high
value overwrites its storage; this is what `Erasure` (§2.1) needs. The environment of A answers a started context also
after every started context of the program has ended, as B allows; such answers change no context control
state; the answer is recorded and forgotten at a crash, and no program step follows it except by a crash.

That two rules are wrong in the same way in two different styles is the risk that remains; it is why A and B are written
apart, why every leg stands over both, and why `execsA → execsB` is a conjunct of the goal.

**3.6 Refinement.** `RefinesIdeal` is proved by reduction. The steps of a unit before its linearisation point are right
movers and its steps after it left movers against every step of every other context and of every handler, except on a
timing cell (§3.4): a private step that changes only its domain's timing cell need not commute with a foreign step on
that cell, and the two keep their order. Then every run is equivalent to a run that executes whole units. A run that
ends inside a unit (stuck, an unfair hardware delay, a crash) maps to the ideal run with that unit taken when its
linearisation point has passed and without it otherwise. For every run there is ONE ideal run, chosen per run and not
per prefix. It keeps the logical contexts, the choice resolutions and the memory; the arrived answers are equal at every
cut, and their consumption by the context is tracked apart; visible events (outside questions, device accesses, outputs,
stops, atomics read by others, internal and authority effects, durability) appear in the same global order; the map
neither invents nor swallows ends, answers or effects. Authority is checked at the step that uses it, before anything
private is erased — this is what makes an unauthorised write that is undone before output an error. For an image the
theorem of the compiler (§8.4) reconstructs every erased source effect in the ordered trace, with its value and legality
proved; only private machine steps with no source effect may disappear. A crash is possible at every cut.

**3.7 Progress.** State and effect safety (`RefinesIdeal`, `GoalLegs`, bounds) hold on EVERY run. On an unfair hardware
history, a delay of a context caused by the hardware is the same outside delay in `I` (the ideal run waits too), so
whole-run matching never needs an ideal step the hardware withheld. `Hangs E ρ ι x` is defined over persistent
obligations: on a run whose hardware history is fair (finite stuck runs included), an open step instance of context `x`
whose `I` step stays enabled on a suffix (weak) or is enabled infinitely often (strong, for lock acquisition) is never
discharged — an obligation is discharged only by taking the step or by a specified exit or cancellation. The promise is
`¬ Hangs` for EVERY context, per-thread. `ClassProgress (progressClass E)` is proved in addition per checked progress
class (`lock_free` constructs also give system-wide progress); it never replaces `¬ Hangs`. Fairness assumed of the
environment is hardware only (cores step, interrupts are delivered): the named `fair` row (kind 19, selected by every
accepted text; its named bound is the assumption's content, not any leg's bound -- the shares legs quantify over every
positive bound) on A and B and the `fairSched` field of the selected host contract on S name the platform's duty that
real runs are fair; the progress legs quantify over fair runs themselves, and the composition legs over fair system runs
(on A with buffer delivery as part of fairness, per message; on B and S scheduler fairness only, the delivery duties in
the stuck and extension clauses, loss there being the absence of delivery). A kernel's scheduler is code, never assumed.
`WithinBounds` compares the cost, memory and stack determined by the run with the concrete bounds of `E`; for `timed`
blocks §3.4 fixes which time observation `I` shares and where its values come from (catalogue rows). A numeric time
bound holds only under a selected row with a guaranteed maximum duration; a `timed` block whose deadline the rows allow
to be missed (`else` after the block) is bounded by its declared `late` path, and that legal run satisfies
`WithinBounds` through it, never violates it.

**3.8 Noninterference.** `NI` of §2: for every admitted run, every environment with the same public projection (§2.1;
its high parts free) and every low-equal start, a comparison run under the same total public-history policies for the
low outside choices exists, and every such run has a low trace related by `LowEquivalent` (§2.1: equal up to each
declared release); scheduler decisions of program code and high choices stay inside the runs. `Erasure` compares, at the
same low event of two such runs, the whole architectural state without the storage of live secrets (§2.1). The
allocation provider is a function of the request history: two runs with the same sequence of request identities
(context, size, kind, purpose, executability, owner domain, layout — no duration or shape values of the run; the label,
an instruction immediate and thus a field of the request, is excluded by decision) up to a request receive the same
answer there (grant or refusal, base and generation); an inserted earlier request changes the history sequence and
decouples later answers. An answer an effect rests on is current when it is its receiving context's last take for its
question before the effect: a program context's last take as its shadow records it (a take that shows nothing leaves
none), an outside context's newest received answer (A: `newestReceived` tagged with the receiving context, crash epoch
and receipt index, compared by that origin; B: its newest receive event for that question before the effect with no
crash between receive and effect (`¬CrashBetween`), which binds the origin; a crash empties A's `received` list and
separates the epochs in B alike, so a receipt of an earlier epoch is current on neither side), so a coincidentally equal
message last taken by another context never makes a stale answer current.

## 4. Inside and outside — how TOCTOU is excluded without being named

- **Inside Gabbro** every state and every interference is known. Every condition an effect relies on — written clause or
  generated guard — is decided by the checker under the rely of the whole program (§2.1); a clause over current outside
  state cannot be written, only answer data appear in clauses. A stale decision that violates no written clause, no
  generated guard, no internal effect rule and no authority rule is logic.
- **Outside Gabbro** (operating system, file system, devices, firmware, guests, VMs, guest memory,
  hardware-changed state): knowledge is valid only at the moment of the answer; the rely for the outside is
  arbitrary change, except a stability a catalogue row states.
- Every outside answer carries the outside object and its generation. Outside provenance flows transitively through
  data, control, aliases, derived handles and object generations. An old answer is historical data: it never proves
  current authority, identity or a precondition, also not after being stored. Every current identity, right, generation
  and precondition an effect uses holds at its COMMIT, across every object it touches: established in the same catalogue
  event through its own handle, or by a pinned row's stability. For an asynchronous outside operation this holds at the
  effect's commit, not at the request: what was checked when the request left is established again atomically at commit
  or proved stable through commit under the arbitrary-change rely. A copied snapshot may supply historical data, never
  currency. An effect whose authorisation (on any object) rests on an earlier answer is refused. An atomically
  revalidated operation stays writable even when its choice depended on an earlier answer.
- Catalogue interfaces are admitted only if every query goes through a handle the program owns and every
  precondition is checked in the same question (handle-based, atomic, failure channel); name resolution only in
  operations that return a handle. `access`→`open`, double fetch of guest memory and "check, act later" on outside
  state are not writable.
- Every outside answer — its type, range, layout, generation and every property its row declares — is checked when
  it arrives, and an answer outside them takes the `else` channel of its question. The checker refuses a question
  without that channel. The content of answers is therefore never an assumption of a guarantee; a row constrains
  only when and whether the outside answers.
- Stability and footprint rows for devices hold only under a typestate the language tracks (linear device
  authority, `lend`/`take back`); DMA addresses and lengths are capabilities of lent regions, never integers.
  Hardware-held copies of inside state (TLB, caches) are invalidated by the language's own protocols before reuse.

## 5. What the model never contains

No assumption written by a program; no budget or hardware state that stops a run; no visibility stop (a wait has a named
condition); no foreign code in the same address space; no premise about a call, a provider or a register that is neither
a row nor a theorem. Unbounded recursion without a computed stack bound and allocation without a failure channel are
refused.

## 6. Build guards

Lean modules in `core/Core/Waechter/`, part of the package root, that fail the build of `core/`, with NO allow-list and
no ratchet:
1. `core/` depends only on Mathlib and its own modules (its lakefile requires nothing else); every module is reached
   from `Core.lean`; every file has fewer than 500 lines.
2. The checker is a computed function of the text: no `core/` definition the model of a goal theorem uses is
   noncomputable or replaced by other code, so acceptance cannot speak about the runs of a program.
3. Hash pins of the goal with everything it depends on, of the non-vacuity statements, of the clause statements and of
   the configuration of the guards itself; the safety properties of §2.2 depend on nothing of acceptance or refinement.
   A pinned statement of tier 1 has a satisfiability lemma. A pin moves only after its statement change was reviewed.
4. The guard of the goal, found by the shape of the type whatever the name: a theorem that ends in `GabbroGoal` has no
   premise and a closed model; `GabbroLegs` (every leg without `NonVacuous`, for a stage of the language too small for
   it) may be proved for every model with some property, and for a closed model without premise. Both depend on exactly
   `propext`, `Classical.choice` and `Quot.sound`.
5. A form of the language enters only with its case in one pinned theorem over the whole inductive family: that `lower`
   keeps its meaning (§8.7 item 2). `lower`, the checker and that theorem are total functions of the family, so a
   constructor without its rule, its check and its proof does not build.
6. No hardware or stop kind outside the catalogue.
7. No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `_zeuge`, `decide +kernel`, no witness modules.
8. Fast builds: `core/` is elaborated under `maxHeartbeats` 100 000 (half of Lean's default, set in its lakefile, whose
   budget arguments the acceptance compares exactly); a source scan fails the build on any `set_option` in a `core/`
   source outside `Core.Waechter` (there is no allowed source option; the budget names `maxHeartbeats`,
   `synthInstance.maxHeartbeats` and `maxRecDepth` are covered by the general ban), on `decide` over anything but small
   finite goals, on `simp`, `simp_all`, `simpa` or `simp?` without `only`, and on `aesop` without explicit bounded
   limits. The source scan is lexical: it does not reconstruct macro expansions from imported libraries or inspect code
   inside string antiquotations; the elaborated nets (axiom audit, decision guard, tier-1 audit) catch the soundness
   consequences of such expansions, and the fast-build policy for macro expansions beyond them is open work. Proofs go
   by structure (`induction`, `cases`, named lemmas, `simp only [...]`, `omega` on small goals), never by evaluating
   programs, strings or large terms. Budget: every declaration under 2 s, every module under 30 s, a full build of
   `core/` under 15 min with 12 threads. The acceptance reads the times of a build from the sources: above 30 s is a
   finding, above 120 s it is red.
9. Trusted size: tier 1 is exactly the modules under `core/Core/Trusted/` outside `Proofs/`, minus tier 3 (the module
   list `trustedBaseModules` in `Core/Waechter/Package.lean`); the guard counts the lines of those files in the build
   log and fails above `trustedBaseLimit`; tier 3 (`trustedHardwareModules`) is counted separately against
   `trustedHardwareLimit`. The two constants in that file are the only place where the sizes are stated, and they equal
   the measured value. They rise only when a new core instruction, a declaration or a leg of §8 needs trusted text, or a
   verified finding does, and then only to the measured value. For the closure audit theorems are leaves
   (`Core/Waechter/Dependencies.lean`), but their lines in a listed file count toward the budget — which is why
   proof-only files live outside the list (`Core/Trusted/Proofs/`). Every growth of tier 1 shows in the diff of its
   count.

The enforceable promise: **a new constructor keeps the build red until its complete rules, its jointly satisfiable
premises, the generic preservation of the pinned guarantees and the approved semantic diff exist.** No guarantee rests
on a translation rule: every leg is proved over the core text (§8.7 item 3). For the functional meaning of the language
a wrong `lower` must be wrong in the same way as the meaning beside it to survive `lower_correct`.

## 7. Trusted base and honest limits

The promise assumes exactly four things: the user's program logic, the Lean kernel, the selected hardware rows (that the
silicon behaves like its model), and the declared contract of the host operating system of a hosted program. There is no
fifth. No limit of the language is restated as one of the four; every other limit named anywhere is open work of the
model.

**The duties of platform and host.** What a run needs beyond the program is a row the text selects, a field of the
contract of the host OS, or an obligation the start code proves; the goal quantifies over all hardware and hosts that
meet them, so none is said only in prose. The table names those that `core/` still leaves to its comments, and step D of
§8 puts them into their place; the rows and fields that exist (fairness, random answers, clocks, cleared and disjoint
maps, resident memory and the like) stand in §2.4.

| Duty | Place |
|---|---|
| memory that is not shared, registers and flags are written and read by nobody and nothing outside the program, by whatever way (another program, a debugger, the system, a file such as `/proc/self/mem`, also one the program itself opens), and no counter of the execution is shown | bare metal, row `noUndeclaredAccess`; hosted, the field `noPeek` of the contract, a plain assumption: nothing tests it, at the start or later |
| no foreign handler runs in a thread, none is stopped alone | row `noSignals` |
| the image is mapped where its file says, with nothing of the host there, and zero where it asks for memory | field `loads` (`OsOk.loads`) |
| a call keeps the registers and flags the contract names; a signal may end a blocking call with `-EINTR` unless `noSignals` | fields `keeps`, `signals` |
| a stop has happened and a window is closed before the call that asks for it returns zero | field `closes` |
| the host reads and writes only the ranges a call names, answers `-EFAULT` or a short count outside mapped memory, and stores an answer word by word | field `touches` |
| what a party did before it hands memory over is ordered before the hand-over | hosted, field `ordered`; bare metal, rows `dmaCoherent` and `messageOrdered` |
| the only bus masters are the declared ones | hosted, field `masters`; bare metal, the start code proves that it denied every requester it does not own (LOW-LEVEL-SYNTAX-PLAN §4.12) |
| durable memory is changed only by the program, also between two starts; a write-back is durable at once | field `persists`, row `persistAtomic` for eight bytes at once |
| what a call shows: the number and the ranges, the arguments, never the payload of an output | field `shows` |
| the host guards its own entries against speculation it was led into by the program | field `entrySafe`; bare metal, row 12 |
| x86-64 runs the instructions an image uses as its model says (order of memory, free bits after `div` or a hash round, traps of non-canonical or unmapped addresses, what a transient run may show) | tier 3: machine S for the bootstrap, the table `HardwareX86` for the end compiler, one of them after step E2 (§8.4) |
| a declared device stays within its window | row `confined`; that it works as its program says is no assumption |
| an attestation key certifies only fresh keys, the store of the unit is its own | the row of the attestation unit |

What an accepted program can never do is no duty of anybody: a division by zero (`#DE` ends every thread on S), a window
onto the durable region, instruction addresses that do not increase are excluded by the checker or by the theorem of
`translate`. How declarations are read (a repeated scalar line takes the last, lists accumulate, every `recover` line
must hold, a first word that only looks like `declare` is refused, printable ASCII, no open comment) is the definition
of `Decl.ofText` and `Decl.TextWords`.

Trusted, in two tiers that a guard counts (§6 item 9); the forms are not trusted: the goal fixes the meaning of the core
text, and every form is translated into core text outside the trusted base, with a proved theorem per form (§8.7):

| Tier | What one trusts it for | Text |
|---|---|---|
| 1 | every guarantee: safety, information flow, erasure, time isolation, leaks, confinement, bounds, budgets, and what a core text means | the Lean kernel; the two base machines A and B, the shared event type `Event` and the instruction set `Instr`, `Goal` (§7.1), the declaration reader `Decl` and the reading of a core line. Tier 1 = the modules under `core/Core/Trusted/` outside `Proofs/`, exactly the import closure of the goal minus tier 3; modules a later step brings into the goal wait in `core/Core/Staged/` and are trusted only once moved (the guard refuses a module under `core/Core/Trusted/` outside `Proofs/` that stands in neither or both lists, a counted module the goal does not import, and a tier-1 import of a staged module) |
| 3 | that the hardware behaves as described | the HARDWARE rows (§2.4; the OS row with them is a premise of progress and of the legs over S, other environment rows of nothing): `Platform/Hardware`, the device rows and machine S of x86-64 (`Platform/S`), later the tables `Hardware T`; no CPU is verified, so these stay assumptions: for a declared device the assumption is its confinement alone (row `32c`: the IOMMU keeps it, and whatever takes it over, to the pages of the cells it holds) — that it behaves like the catalogue program of its class is no assumption, the program describes the working device and the environment may take it over at any time (§8.6; a kind named for a vendor part stands for its customary class) |

Not trusted in any tier: the parser, `lower`, the checker, the compiler, whatever computed the bytes, and every proof,
since each is proved against the texts above. Until step E4 of §8 the deployed bytes are not covered, and no document
says they are.

The promise of §1 covers every effect the pinned semantics records (internal state changes and authority effects
included); physical dimensions outside it stay invisible only under the rows that name them — kind 26
(`noPhysicalObservation`) excludes power, electromagnetic and bus measurement and remanence after a power loss as
observations of a word and of a control flow (a trace decoding control flow at level zero is its `physObsCF` step,
banned with the word step), kind 25 (`residentPrivate`) excludes copies of a word leaving memory (swap, hibernation or
snapshot page, core dump; `Erasure` covers the architectural state, and a copy out is covered only by the
`MemorySafe`/`Typed` ban on the step) and a second mapping of a physical range (its `aliasPage` step records the foreign
mapping in the state, and the legs refuse any access through it), and kind 24 (`noUndeclaredAccess`) excludes reading or
writing a word or register or S's flags by an undeclared party (register reads of stopped or preempted contexts and S
flag reads and flag-only settings are its steps, banned with the word accesses).

What these rows are worth is a theorem about any goal that holds (`guarantees_until_row_break`, `Proofs/Code/RowBreak`):
on hardware without rows 18 and 24 to 27 the guarantees of A hold for every part of a run up to the first undeclared
write, foreign mapping, changed image, restore or fork, and a step that only looks (a debugger reading, a page swapped
out, a measurement) costs none of them, so only secrets depend on nobody looking.

Speculation beyond its envelope stays invisible as before. The rows describe hardware without silent faults: a fault the
hardware reports (machine check, ECC report) is an event of its row and is handled; a bit flip the hardware neither
corrects nor reports (memory without ECC, a register, Rowhammer beyond the row's mitigation) is outside every row and
outside the promise, except in the part a program protects (§2.5).

### 7.1 Architecture of tier 1
Everything a reader must trust for the guarantees lies in `core/Core/Trusted/` (proofs only in `Trusted/Proofs/`),
imports nothing but itself and Mathlib/Init, uses only Lean's three standard axioms (the ZFC level: `propext`,
`Classical.choice`, `Quot.sound`; no `axiom` declaration) and contains no runnable code (no `main`, `IO`, `#eval`,
`partial`, `unsafe`, `extern`, compiled table). It consists of
- **base machine A**, operational (`Machine`, `Properties`, `Properties2`, `Reach`, `RunGuarantees`, `Code`): a
  reference machine whose steps carry the per-step guarantees, with unsafe behaviour only as a stopping error step;
- **base machine B**, axiomatic (`Axiomatic/`): a run is a finite event graph with program order and
  synchronisation, and every guarantee is a statement over that graph (memory, control, information and time
  guarantees; noninterference and time isolation over pairs of runs; `Consistent`, `NonVacuousB`);
- the **shared texts** `Event.lean` (the shared event type), `Instr` and `Platform/Hardware`, which A and B have in
  common. The core of B (`Execution`, `Memory`, `Control`, `Flow`, `Consistent`, `Thread/Base`, `Thread/Base2`,
  `Thread/Ctrl`, `Thread/Exec`, `Thread`, over `Vocabulary`, which imports `Event`) imports no module of A, and A
  imports no module of B. B's comparison modules do import A and `Runs.*` modules: `Behaviour` imports A's `Machine` and
  `Properties` (its `ProtocolsKept` states the A form beside B's), `FlowB` imports `Runs.Flow` and `Sites` imports
  `Runs.Forms`, `ComposeB` imports `Runs.Compose`, and `ProbB` imports `Runs.Draws` and `Behaviour`; `Liveness` imports
  `Behaviour` and `Sites`, `Secrecy` imports `Liveness`, `Reach` imports `Behaviour`, and `IdealB` imports `Behaviour`
  and `Ideal`, so those four are A-dependent through `Behaviour` as well. So the two cores are written independently,
  but B's comparison legs read A's definitions; a mistake in `Machine` or `Properties` can reach those legs, and the
  independence claim covers the cores, not the comparison modules. A and B are small, safe abstractions — at most an
  abstract CPU (contexts, cells with handles, accesses and fences, locks, questions and answers, domains, a clock,
  durations, keys) — with nothing low-level and nothing that is program logic in them. The program runs on them directly
  (§8.6): every run of an accepted program is a run of A and, read as events, a consistent execution of B, and
  `GabbroGoal` states every guarantee over these runs. So nothing a program does is unseen by a guarantee, and an error
  of the language shows as a broken leg. A definition of the bases changes only for a core instruction, a declaration or
  a leg that a step of §8 names, and every change is red until a deliberate new pin. The legs and their modules over A
  and over B are listed in [PLAN-TRUSTED-BASE.md](PLAN-TRUSTED-BASE.md).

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
| **M₀.0b Every step kind** | one thin form for every step kind the minimal language lacks: grant, share, spawn, join, locks, clock, persistence, devices, layouts (X1) | M₀.0a | `goal_satisfiable : ∃ M, GabbroGoal M` with the programs of `NonVacuous` in this syntax |
| **P Probe** | a first `translate` and a first `confirm` for the instructions of M₀.0a, without proofs, and one function of about 200 lines | M₀.0a | the Lean kernel checks `translate f = bytes` and `confirm f c = true` each within the limits of §6 item 8; time and memory per line are recorded. If it fails, the representation of code, bytes and certificate is changed before T1 to T3 are designed |
| **D Duties** | the fields of the host contract, the rows and the obligations of the start code of the table in §7 | M₀.0b | no duty of §7 stands only in a comment of `core/`; the legs over S take the contract as a hypothesis |
| **M₀.0c State** | the extensions that change the state of the machine, each in a thin form (§8.10), and the crypto leg in its general form (§8.9), in five parts (below) | M₀.0b | after each part every leg proved again for the whole family, and `goal_satisfiable` with one program for each new step kind; after the last no instruction adds a component to the state or changes the shape of an event |
| **M₀.3a Clause core** | terms and clauses, numbers without width and recursive functions (X35), `same` (X19), their meaning, `confirm` for certificates with one step for identities of products and of `^` (SYNTAX.md 22.7), a computed search within a stated number of steps | M₀.0b | `checker_correct`, `checker_explains`, `checker_open` for clauses (§3.2); a certificate that `confirm` takes makes the clause true |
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
| **M12 Closing** | every row of the table of §2 is stated and proved | all above | `GabbroGoal M₀` for the whole language is among the theorems the acceptance measures |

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

**Critical path.** H → M₀.0a → M₀.0b → M₀.0c → M₀.3a → M₀.1 → M₀.2 → M₀.3, from there two arms of which the longer
decides: M₀.4 → M₀.5 → M12 → E4 and T2 → T3 → K → E3 → E4, with E1 → E2 beside the second. P runs beside M₀.0b, D and T1
beside M₀.3a and M₀.1. The state comes before the clause core and the forms because every later proof goes by cases over
the state and its steps; what enters the state late is proved twice.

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
| X1 layouts | M₀.0b | | X19 cells compared | M₀.3a |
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
power controller, random source, measurement unit, persistence unit, performance counter, scrubber, flush unit, vCPU,
secure monitor; command processor, group barrier, ray tracing, texture and matrix unit. All their accesses and those of
the processors are events of the one memory graph, each through a handle.

### 8.2 Contracts on function values and module interfaces

A call whose callee is a value — a function value stored in data, a callback, the entry of a loaded module — is
checked against the contract of the value's TYPE, and the checker decides that every function that becomes such a
value fulfils it. No contract crosses an indirect call unchecked, and no property after one is left to program
logic when the type states it.

1. **Type.** A function-value type carries its signature (parameters, result, reason channel), `effects`, `costs`
   and a contract: `requires` over its parameters and `ensures` over its parameters and result, in the clause
   language of M₀.3. A missing clause is `true`; nothing is derived.
2. **Conformance, decided.** `&f` (and every export of a module against an interface, item 5) is accepted exactly when
   the signatures fit, `effects(f) ⊆ effects(T)`, `costs(f) ≤ costs(T)`, `requires(T) ⇒ requires(f)` and `requires(T) ∧
   ensures(f) ⇒ ensures(T)`, the two implications decided by the clause decision procedure of M₀.3 (§3.2; a pair it
   leaves undecided is refused as that), not by syntactic inclusion of conjuncts. The same relation decides
   `spec`/`impl` and `dyn` conformance; there is one conformance relation in `core/`.
3. **Call.** At an indirect call the verification-condition calculus takes the obligation `requires(T)` at the
   arguments and the assumption `ensures(T)` at the result from the type of the callee expression — never from the
   enclosing function's contract. The value of a function-value type in the model is a function of the unit or of a
   loaded module together with its decided conformance, so the call rule (`callr`, §8.10) proves: the
   callee starts in a state satisfying its own `requires`, and the caller resumes in a state satisfying
   `ensures(T)`.
4. **What still does not cross.** A function whose contract needs a held lock or an interrupt context is not a
   value (refused, as today); lock ranks cross only a module interface (item 5). Everything else of the callee —
   memory safety, race freedom, effects, costs, isolation, flows — holds as for a direct call.
5. **Module interfaces.** An interface of LOW-LEVEL-SYNTAX-PLAN §4.9 lists for every export a function-value type
   (item 1) and its lock rank, and the invariants and the regions and device values that cross it. A module is
   accepted against the interface only if every export conforms by item 2; the loading program is accepted against
   the interface's types alone. The linking theorem of G6 states, for every load, update and unload order of
   genuine modules: every call into a loaded export satisfies the interface contract of item 3, so the host's
   guarantees and the contracts it relies on hold whichever conforming module is loaded. `Genuine` stays the one
   premise about the module's bytes (§2.1).
6. **Non-degeneracy.** One `_erfuellbar` lemma per bundle: an accepted unit with a function value whose `requires`
   and `ensures` are not `true`, stored in data and called indirectly; a module plan whose interface carries such a
   contract and a host that calls it. A second lemma shows the decision is not vacuous: a unit in which `&f` would
   need an implication that fails is refused.

Placement: `callr` with M₀.0c, the type with M₀.1, the decision with M₀.3, item 5 with G6, item 6 with each.

### 8.3 No memory error escapes the goal

`MemorySafe` (§2.2) speaks of allocations: an access goes through a held handle of the current generation of a live
cell, inside its extent, and nothing freed is used again. That promise reaches exactly as far as the allocations
and accesses of the core text. Anything the language can release, reinterpret or reach below that
granularity would be invisible to the leg, and a checker that let such a use through would leave `gabbro_safety`
provable. Therefore every class of memory error is a violation of a `Ref` property, and `lower` allocates at the
granularity the language offers:

1. **Slots are cells.** Every carrier slot that can be released is its own allocation in `Ref`: `alloc` and a
   generated `insert` report `Ref.Step.alloc` with a fresh generation; `free A[i]`, a generated `remove` and `reset`
   (for every slot of the ending generation) report `Ref.Step.free` of that slot's handle; every read or write
   through an index or a pointer into the slot reports `Ref.Step.access` through that handle. A busy mark that is
   only a ghost and steers no step is no release.
2. **Indices and pointers carry their generation.** An index or pointer value into a carrier with releases is
   bound to the generation of the slot it was produced for (a ghost, no run-time word). The checker decides that no
   index or pointer outlives its slot — the static death of `free`, staleness after `reset`, the
   same rule for a generated `remove`, across function boundaries and through aliases; a use it cannot place is
   refused — and `lower` maps the value to the slot's handle, so a stale use the checker missed is a
   `MemorySafe` violation.
3. **Frames and scope regions are cells.** A place of a call frame whose address is taken and a scope region are
   allocations; leaving the function or the block (every exit) reports `Ref.Step.free`. No handle, index or pointer into
   them survives the exit: the checker refuses every escape. The stack depth is decided and the frames of an accepted
   program fit their declared stack, so an overflow is no run of an accepted program.
4. **Carriers without releases.** A table whose `ops` release nothing keeps every slot live for the table's
   lifetime; storing new content into a slot is an ordinary write to live memory. The language offers no way to
   release memory outside items 1–3, the release of a region (`Ref.Step.free`) and the quarantine of §2.2.
5. **Typed memory.** A `Ref` cell carries the layout its allocation was made for, and an access carries the type and
   width it reads or writes at its offset; `memorySafeAt` requires them to match the layout of the live generation. The
   layout is well formed (`LayoutOk`): the elaborated layouts define it only at slot starts — an interior word of a
   multi-word slot, padding and an untyped field are holes with no entry — every slot has positive width and a slot
   inside the cell ends inside it. An access may name bytes of its slot (1, 2, 4 or 8 at a multiple of that number,
   `Bytes.Ok`); a write of a part leaves the other bytes. Reading a variant's payload under another case, a slot under a
   foreign type, or a slot with another width than its layout gives is a `MemorySafe` violation; a checked decoding (a
   layout with `wire`) is the only way to read bytes as a type, and it is an access of that type.
6. **No undefined contents.** A `Ref` allocation starts zero; the model machine matches it: a read of a slot or
   region before its first write observes zero or breaks a leg, never an arbitrary value.
7. **Code is not data.** An executable region is a cell of its own kind: while it is executable no context holds a
   write handle to it (`make executable` revokes them first, LOW-LEVEL-SYNTAX-PLAN §4.9), and `memorySafeAt` refuses
   a write through any handle to it.
8. **Every accessor is seen.** CPU, device, DMA and accelerator lane accesses are events of the one memory graph
   (§8.6 item 2), each through a handle of the actor that holds it; memory from outside enters as a region with its
   extent, never from a number.
9. **No distinctness assumption.** A function that relies on two of its pointer parameters being distinct states
   it as a `requires`, decided at every call, across a link included (§8.2); without it a writable pair with a
   possibly shared root is refused. `noalias` is emitted only from decided facts.
10. **Non-degeneracy.** For each item an `_erfuellbar` lemma (an accepted unit that uses the form — frees and
    reallocates a slot, leaves a scope region, decodes bytes, publishes code — with `MemorySafe` holding) and a
    `_nichtTrivial` lemma (a run of the one machine that makes the error — a stale index, an escaped frame pointer,
    a read under a foreign type, a write to executable code — violates `MemorySafe`; only the checker excludes it).

Placement: items 1, 3, 5 and 7 with the memory group of M₀.1 and with M₀.0c (cells in cells), items 2 and 9 with M₀.3,
item 6 is the rule of A and B, item 8 with §8.6, item 10 with each.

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

### 8.5 Checker cost — the checker is fast by theorem

A checker that may run for ever, or for hours on a hostile source, is a defect of the tool that no goal theorem
catches. Its cost is therefore stated and proved, with the degree named — "polynomial" alone is not the claim.

1. **The language rules in near-linear time.** Types, authority and ownership, lock ranks, flows and labels, effects,
   typed layout and W^X, slot and generation discipline and race freedom of kernels are syntax-directed. Each pass has a
   step-counted version and the theorem that it ends within `c * size E ^ k` steps, with `c` and `k` written in the
   statement; the target is `k = 1`, up to a logarithm for symbol tables.
2. **Clauses are local.** Every function is checked against the contracts of what it calls (§8.2), so a verification
   condition is linear in the size of its function body, never in the program. A large program with small clauses is
   fast; a single large clause costs where it is written.
3. **The search always ends.** It is free (§3.2), and it ends within the step limit the program states, or it answers
   `undecided` there: a theorem about the counter, whatever the search does. Checking a certificate (`confirm`) is
   near-linear in the certificate.

The step count is an argument of the checker's functions, so the proofs go over the structure of `E`. A checker pass
without its cost theorem is not merged (M₀.3).

### 8.6 Legs only — the language runs on A and B

The language runs on the two base machines themselves. Every form of the language is elaborated into code of one small
instruction set (`Trusted/Instr`, shared syntax like `Trusted/Event`); machine A executes the code operationally
(`Trusted/Code`), machine B executes the same code as a set of event graphs without A (`Trusted/Axiomatic/Thread`). What
lies around them is `lower`, the hardware rows, the declarations and the checker; none of these chooses a step.

1. **One state.** A run of A has the state `Sys Ctl`: the reference state `Ref.State` and the control of
   every context (address and registers). Memory contents, cells and generations, handles and rights,
   locks, clocks and charged durations, the outside history, durability, domains and which contexts run
   exist only in `Ref.State`. An instruction of context `c` changes only the control of `c`, so no data
   passes between contexts or to the outside except through reference steps.
2. **Devices are code in libAB.** The IOMMU, DMA engines, ray-tracing and other accelerator cores, interrupt controllers
   and timers are not part of A or B. Each is a program of `Instr` in `Core/Katalog/Rows/LibAB` that runs as a context
   of its own; its tables, descriptors and registers are cells, a mapping is a `grant`, its removal a `revoke`, a
   transfer an access of the device's context. So every change of state a device makes is a reference step of A and an
   event of B. The program says what the working device does; no guarantee rests on the real device keeping to it. **A
   declared device may be compromised.** Every device context `c` has a bus side (`busSide c`), an outside party with
   the clearance of the device's domain. At any time after the start of `c` the environment may let the bus side force
   `c` out (`preempt`; no signal of the host, so row 22 does not exclude it): it takes every handle of the device, and
   from then on it acts under the rules of outside parties, through the handles the device held and the ones it is given
   later: it reads and writes any value on the pages of the held cells and through stale translations, answers questions
   with any payload or not at all, and never has to act. It creates no cell and passes no handle on: a compromised unit
   can pass data on, but it cannot extend the window the IOMMU gives another party. So nothing it does raises the label
   of the memory shape or counts against a memory limit or a time budget. A prefix of correct behaviour followed by such
   a rest is every behaviour a compromised device can show, since every access of a device program is one the bus side
   may take. Key cells are not on the bus: a compromised unit forges answers and tags, but that it gives out the keys it
   holds is not modelled. What it reads is judged at its clearance, what it writes is an outside value, and a driver
   that takes its buffer back with a revoke stays race free. A device raises a line and the interrupt controller takes
   it by relaxed accesses, so a handler knows nothing of what the device wrote; under the row `messageOrdered` the raise
   carries the device's earlier writes. For safety a line may come at any time, twice, without a cause or never: a
   controller may be compromised like any device. Fairness owes a controller steps only under the row `lineDelivered`,
   and only on fair runs does this row keep its bus side from taking it over, so nothing but progress and shares rests
   on it. Shared words are therefore accessed atomically, a value of a device is checked before it is used, and progress
   rests on no action of a device: a driver that needs an answer asks a question, whose missing answer progress excuses,
   as with any outside party. It may stop waiting when the clock passes a deadline and ask again; the new attempt is a
   question of its own (a request number), since a context repeats a question only after its answer has come
   (`AskOnce`). The row of a declared device is its confinement (`confined`, on the device and on its bus side); without
   it the checker refuses the text. A cell reaches a device or an outside party only at a label it may receive, never as
   a key, on whole pages and outside the durable region (`MayReach`), and the way does not matter: a grant, a share, or
   a forced exit, by which a device such as the vCPU unit takes every handle of the context it forces out. The layout of
   such a cell must have no gaps either, since the other side reaches every word of its pages: a text that lends a cell
   with a gap or a partly filled page is refused. What a device keeps for itself, apart from keys, are registers of its
   program. libAB is not trusted; it links device code with program code (`Katalog/Rows/LibAB/Link`) and proves the
   structural profile of each device from its code (`Profile`). The catalogue `LibAB/Devices` holds every device the
   plans need, each with its plan row: the DMA engine, a serial device, a network card and a block device (§4.6); one
   translation engine serving the IOMMU (§4.12) and the MMU (§4.3), with no cached translation; the interrupt controller
   and the timer (§4.4, §4.18); the power controller (§4.5, §4.13); the random source; the measurement and attestation
   unit; the persistence unit; the performance counter and the watchpoint unit (§4.14); the memory scrubber (§4.22); the
   flush unit for shared timing state (§4.21); the microcode unit; the vCPU entry and exit (§4.11); the secure monitor
   (§4.17), whose program loses its handles at each change of domain and cannot yet be driven by an accepted text
   (open); and the accelerator's command processor, group barrier, ray-tracing core, texture unit and matrix unit
   (§4.20). Every device keeps authority (it creates, frees, grants, revokes, widens or quarantines no handle) except
   that the power controller, the vCPU unit and the command processor start contexts and the monitor changes its domain
   (`Device.authority`). A start may fail: each of the three reports it to its driver in shared memory and goes on, and
   none retries for ever. **Channels.** A channel number is a name, never a level. The text declares each channel it
   uses, `declare channel N P L`: a send on `N` is meant for the party `P`, a question numbered `N` is one to `P`, and
   `L` is the level of what travels on it (`Decl.channel`). `P` is a declared outside party or device whose clearance
   `L` flows to. The flow leg lets a send carry only what flows to `L`, the secrecy and probabilistic legs show it to
   every observer `L` flows to, and one party may hold several channels of one level or of several. A context of the
   program sends only on declared channels, and asks only questions that are declared channels or declared random (the
   reach leg of A, of B and of S); an undeclared channel has level 0, so it carries no secret and everyone sees it. What
   arrives is as secret as the channel: the label of an answer to question `N` is the declared one (`declare label N M`)
   joined with `L` (`labelOfText`), so what a party of level 1 says never leaves by a channel of level 0, though the
   text forgets the label. What arrives is not restricted otherwise: the outside may send anything at any time. That it
   is `P` who answers is the meaning of the declaration and no guarantee. An answer names no sender (`Ref.Msg`:
   question, label and payload), any party may give it, whatever `P` does, and the outside may answer every question of
   the program with every word, several times or never (row 17 alone binds a declared random question to one fresh draw
   for each time it is asked); the one use of `P` in the statements is the check that its clearance reads `L`
   (`DeclsWellFormed`). So a program may rely on nothing about who answered, and its legs hold for every answer. A tag
   over the answer changes the program's course, not the theorems: the outside may also answer the right tag, and that
   it cannot is what the row of the release says of its function (§8.9). Only between linked programs does a row say
   more: under `authenticLink` no message is forged on a fed question at the context its wire names (§2.6), and there
   the sender is the other program, not a party. Firmware services are not devices but outside parties. The side
   machines of the low-level layer are these programs and stand nowhere beside them. **Drivers for any device.** A
   device without a libAB program, standard or not, is an outside party (`Decl.outside`, with its clearance). Its
   hardware row says only whether it is confined (an IOMMU or the host's memory protection keeps it to the cells it
   holds); an unconfined bus master may write any cell in A and in B, so no guarantee holds for a program that lets one
   run, and the checker refuses it. A driver shares a register window with the device (`share`: both hold the cell),
   shares or maps DMA buffers (through the translation engine), shares the cell of an interrupt line, and asks where the
   device sits beyond a bus the host owns. Every word the device writes is an outside value: the driver accesses shared
   words atomically (a plain access races with the device, which the race leg reports), waits a bounded number of times,
   and checks a value before it uses it (`Drivers/Generic`, with its profile and the theorem that it accesses the window
   only atomically). Taking a buffer back means freeing or quarantining its cell, which ends every holder's use of it at
   once.
3. **Every instruction has one fixed meaning in each machine.** In A an instruction performs at most one reference step
   with the values in its registers; nothing is guarded, so an unsafe instruction is executed and shows as a violated
   guarantee. The runtime is part of the semantics: an allocation takes a fresh range or is refused, a load returns the
   current word (A is sequentially consistent), a lock is taken only when free. A read-modify-write (`rmw`: swap, add,
   and, or, exclusive or, minimum and maximum with and without sign, and the exchange) is one access: it finds its word
   and leaves what the operation makes of it. An exchange leaves its new word only where it finds the expected one, and
   tells in a register whether it did; one that fails is a load with the reading half of the order. A weak exchange may
   also fail by a choice of the environment, like a refused start; a transient run does not make this choice. The
   outcome of an exchange is public, like a branch: hardware that builds it from a load and a conditional store shows it
   in time, so the cell and everything the exchange works with have the label zero (`Instr.ExchangeOpen`, on A and B; on
   S the flags it leaves). A context needs the right to write for every exchange, one that fails included. An entry line
   may stand for a family of contexts, from `C` up to but not including `C + N`: they begin at one line, and what the
   text says of the first holds for each. Each starts at most once in a start of the program, so a worker that starts
   again is another member; how many run at once the form of the language bounds, not this line. The start of a context
   (`spawn st c d`) may be refused like an allocation: the environment chooses at every start, the status register `st`
   holds one and the context runs from its entry, or zero and none starts (`spawnFail`, a step and an event of their own
   that change nothing else). The status carries the label an allocation's status carries, is an input of the
   determinism leg and the adversary's choice in the probabilistic legs, and a transient run reports success. There the
   adversary decides everything the environment decides, and what it decides is public to the observer the leg speaks
   of, except the payload of an answer and the value an outside party writes, where their label does not flow to the
   observer: which context acts, the base, the generation, the outcome and the contents of an allocation, the registers
   a crash leaves, a fault, the script of a transient run, how stale a read of B is. What an event of B does not show of
   such a choice the execution records (`Execution.free`: the registers after a crash, the registers a transient sample
   of another context finds, how many answers came between an instruction without an event and its tick). On S every bit
   an instruction leaves undefined (the flags of `div`, `imul`, a logical operation or bit test, locked or not, `rcx`,
   `r11` and the flags of the hash rows) is such a choice, architecturally and in the script of a transient run
   (`SameUndef`), where the text has no secret above the observer (`AllPublicS`): every question, outside party, domain
   and region has a label that flows to it, and no instruction works on a key. No vendor says what such a bit is made
   of, so in every other text it may carry the secret, or what a loader or an earlier program left in the flags: it is a
   secret payload from the first step on, and a program that branches on it, reaches an address through it or shows it
   is refused. The price is one comparison before a jump on flags an instruction left undefined, and, where the host
   sees the registers at a call (every contract but the blind one, which a text with a label selects), one before such a
   call. As the key is the same in the runs `Secure` compares, the label says so too: what a `mac` leaves undefined has
   the bit of a leftover (`Taint.step0`), and the text goes on from every `mac` as from a start: it writes `rcx`, `r11`
   (but for the result) and the flags from constants before anything else (`SImage.ClearsFirst`), so no jump, address or
   transient run depends on them. In B the choices the code leaves open are read off the graph (a load returns the value
   of the write it reads from, coherently; a picked handle is one the context holds), so B admits weak behaviours A does
   not have. A clause is evaluated by the base in the state at the `clause` instruction, so the report duty is a static
   property of the elaborated code; `Faithful` holds of every code run of A under the `dmaCoherent` row by construction
   (`cstep_faithful` needs the row, which every accepted text with a device or an outside party selects, so the goal leg
   is unchanged), and its B counterpart `FaithfulB` binds every read of B to the write it reads from, coherently, as A's
   `Faithful` binds it to the current word.
4. **The outside may do anything.** In both machines answers arrive at any point with any payload, outside parties write
   any word of any cell they hold, and a crash comes at any point. A guarantee never rests on the behaviour of the
   outside. The value written and the address reached are free; an outside read returns the value of the update it names
   (the start word when it names none), coherently, as A's `Faithful` binds a read to the current word; an access's `ty`
   and `width` are no capability of the party but the recording of the access, conditionally: where it lands inside a
   cell no step has ended, at an offset whose layout defines a slot there, the recorded pair is that slot (in A and in B
   alike); at a hole of the layout (an interior word, padding, an untyped field) the recording stays free and the leg
   marks the access; on the rest of the page, and through a cached translation after an ending step, the recording stays
   free. A partial, sub-word access is recorded as a whole-word access with a free value: an over-approximation (every
   byte-merged outcome is a free whole-word value), and the survival of the untouched bytes is never assumed.
5. **Only accepted programs, and every one of them.** Every guarantee is stated for exactly the programs
   the checker accepts, never for fewer. The checker and the elaboration are computed functions of the
   program text (`accepts : String → Bool`); the guard refuses a goal theorem whose model uses a Core
   definition that is noncomputable or replaced by other code, so the checker decides and cannot be a
   proposition about the program's runs.
6. **The only premises are hardware and OS.** `rows` (the selected hardware rows) is the only premise of
   every guarantee; fairness of hardware and host is added only for progress, as a property of the run
   (`FairRun`: a context enabled at infinitely many steps acts at infinitely many steps, and, where
   device DMA is not coherent, a device write that stays queued is drained later); durations are the
    hardware's. Fair runs exist from every state (`fairRun_exists`), so the progress leg is never vacuous.
    The selection itself is fixed: every program selects row 7 (`reliableCompute`), so no register of a
    computer faults, and a program that declares no fault envelope also selects row 3 (`reliable`); a
    declared envelope covers faults of memory only (`FaultsMasked`), never faults of registers.
7. **The goal is `GabbroGoal M₀`** (`Trusted/Goal`) for the one model `M₀` of `core/`: for every accepted program and
   every hardware choice its rows admit, the A safety legs hold from the model's empty start and from every
   catalogue-conformant start at the text's declared domains and durable region alike, durable contents, entry registers
   and timing-cell state free — and the B, relational, probabilistic, progress, shares, determinism, composition (under
   `faults = false ∧ cpuFaults = false` for every composed program's hardware, over A, B and S alike: a fault step may
   flip the word that selects which message is sent), effects/flows/answers and fault legs hold from every such free
   start on their machine as well, at every B start image (`img`/`ua0`), with every in-run crash restarting from a free
   admissible or canonical control chosen per context (the timing-cell state itself carries over a crash, a warm
   restart, on both machines); §2.1 names the remaining restrictions: the site-reachability, `ScOnly`,
   deterministic-transport and B-ideal legs still quantify from the empty start; the model's loader field is judged
   separately (`LoaderOkFreeCtl M.loadFree`) — every execution in B satisfies every guarantee of B, every run of A from
   the model's empty start read event by event is an execution in B, and likewise every run of A from a free start at
   its corresponding start image, every release is declared, the runs of A and the executions of B are noninterferent at
   every observer level with timed observations, the program refines its ideal run, on every fair infinite run every
   started context of the program that has not ended advances again (a synchronising step, or waiting for the outside)
   unless the outside crashes, and every execution of B in which a context acted and has not ended extends without a
   crash to one in which it acts again; `M₀` is not degenerate: every non-structural leg is broken by some refused
   program.

8. **Nothing else changes state.** `core/` contains no state and no step of the language outside `Core/Trusted` and
   libAB; the package guard refuses a declaration that names a state or a step anywhere else. The relations in
   `Core/Lang/` that say what a form does (§8.7 item 2) are no machine: the guard refuses an import of `Core/Lang/`
   outside itself and the package root, so no trusted text and no goal names them. Forms enter `M₀` one by one, each as
   elaboration into code.

Labels follow the data into sends and stores (a write may not store data above the label of its cell) and into the
program's grants, shares and forced exits to outside parties and devices (at most their clearance, whole pages, never
durable memory; what an outside party passes on to another one is its own act, which no program can prevent, so the
clearance leg of A, B and S does not bind it, while noninterference counts every handle or window a party of the
observer holds, whoever gave it: a program whose secret reaches a lower party this way is refused; on S closing a window
closes what was handed on from it); hold-time limits of locks; shared handles (`share`); page allocation (`allocP`: a
cell of whole pages at a page-aligned base, plain data or device memory, the form of every cell granted or shared to an
outside party); a test for an arrived answer (`msgPresent`); unconfined outside parties that write anywhere; and the
guard that a goal theorem has exactly the shape `GabbroGoal M`. Hardware facts are a fixed structure (`Hw`: durations,
timing cells, confinement, hash) and the only assumptions are the rows of the one catalogue of the trusted base
(`catalogue`) that a program selects; clauses are code (`assert`), evaluated identically and independently by A and B
from registers; noninterference is part of the goal at every observer level `ℓ`, over the runs of A and over the
executions of B (`Axiomatic/Secrecy`): the observer is every outside party of clearance at most `ℓ`; it sees, each with
the wall time at which it happens (an outside party times an arrival by its own clock, so a wait on another domain
shows; only the reads and clocks of its own domain contexts are timed in that domain, whose contexts belong to the
observer there), the sends on channels whose declared level flows to `ℓ` and that are not declared releases (a release
is declared in the text for a context and a channel, `declare release C CH`, and a send marked as a release elsewhere
breaks the release leg of A and B and is seen), the questions to the outside, every change the program makes to a cell
one of its parties holds at some event (any cell if one of them is unconfined): writes, creations, erasures, ends of
life, narrowed rights, wrapped keys, and every handle passed to one of its parties; its inputs are the answers up to
`ℓ`, the writes of outside parties into cells up to `ℓ` and the crashes; every run or execution has a counterpart in the
same set with every secret at `ℓ` zero and the same inputs and timed observations at `ℓ`. A login has to tell one bit of
a secret: with `declare reveal C N` the constant-time comparisons of context `C` reveal their results, at most `N`
between two crashes (the release leg counts them on A, B and S). The result is public and the program may branch on it,
answer and store after it, with a speculation barrier (row 10) between the comparison and the first branch on it: a
transient run that starts at the comparison computes the real result, and without the barrier it takes the branch before
anything is told and shows the result where none is declared. The result is an input every observer has, and the
counterpart runs with every secret zero take the same results (`Hw.simulated`: a revealed comparison there is free, on
the hardware never), so the promise is: an observer learns of the secrets only the results of the declared comparisons
(one made only transiently is no input: what it shows is a leak). The possibilistic and the timed legs say so of the
real login, against a stored and against a drawn secret: every run of the hardware is one of theirs. The probabilistic
leg speaks of adversaries that pick a revealed result from what the observer sees, both alike where both compare
(`SameLowF`). The hardware computes the result, so its own adversary is among them exactly where the result is the same
on all histories that look the same to the observer, as with a stored secret and one course of public inputs. Against a
secret the source draws (row 17) two histories that look the same tell different results, and the distribution of what
such a login shows is open work of the model. Comparing the distributions given the told results is no answer to it as
it stands: a drawn number the observer sees, compared with a stored secret, has given that the result is one the secret
as its only value, so two secrets give two distributions, and that is what the declaration releases. A context without
the declaration reveals nothing and keeps the statement without inputs of this kind. Progress is per context on every
infinite run of A on which hardware and host are fair (strong fairness; the outside stays free; a run may wait at any
step, so a deadlock is a fair run): the context advances, by a synchronising step (lock, join, spawn, end, send,
question, passing a handle; a refused start is none) or by waiting for the outside, directly for an answer or through a
chain of locks and joins that ends there (a cycle is a deadlock, and so is a join on a context whose start was refused;
an exchange that is tried again until it is made is no advance by itself), unless the outside crashes; a peer that waits
for a linked context whose start was refused waits as for a lost message; that a context ends (`ends`, `terminates`) is
owed for every context, except one that was not started after the environment refused a start; spinning on memory is no
progress; this implies progress as a possibility from every state reached within the fault envelope
(`goal_progress_possible`); in B progress is extension without a crash (`Axiomatic/Liveness`); refused programs break
each non-structural leg (A, B, noninterference over A and over B, refinement, progress in A and in B); B checks clauses;
a crash may come at any point in A and in B: it is ordered with every event, every context of the program that has not
ended starts again from its entry in the domain it started in, every lock is free, every question and answer before it
is forgotten, and every word falls back to its durable contents (an erasure, or an allocation that does not keep the
durable region, zeroes a word and its durable contents at once, a persist makes the current contents of its cell
durable); a read in B returns the latest update of its word that every crash since may have kept and sees no update that
certainly holds after it, and a read that names no update sees none that certainly holds; crash consistency is a leg of
both machines (in B: every durable contents a crash may fall back to satisfies the declared recovery invariant); over
links, a session is walked from its state 0 from every clean cut up to the next crash of an end: a clean cut is a pair
of points, one of each end, at which both ends stand at the start of a session and which no arriving message of the link
crosses (on A, B and S alike; A follows every message in its buffer back to its send). Either each end is at its start
or at a crash of its own, or, after an earlier clean cut, one end is at a crash and the other lives on, has not crashed
since that cut and has seen every session since complete: the walk of its own sends and of what it received stands in
state 0. So a client that restarts after complete sessions while its server stays up makes a clean cut each time, and so
does a callee that crashes while the request to it is in flight: the request arrives after the restart and belongs to
the new session, which the callee owes. A surviving end that still owes or awaits a message makes none: a message the
crashed end sent and lost was not received, so the surviving end still waits for it, whereas a last message the
surviving end sent and lost leaves it done. A receiver never takes a message of an earlier incarnation of its peer as
one of the new session. Without crashes the start is the only cut and the clause walks the whole run. A crash of one end
in the middle of a session starts no new walk while the surviving end goes on, since that end cannot see the crash. An
end that has ended for ever at state 0 stands at the start of a session as any other, so a restarted peer that opens a
session with it waits for a message the session owes: a program that ends for ever at a state whose next message is its
peer's is refused. So after a crash in the middle of a session crash only label flow, deadlock-freedom (excused only by
a crash that broke the session of a link an awaited message comes over -- since the last clean cut of that link one of
its ends crashed --, a crash of a member from t₀ on, a crash of the sender of an expected send from its sending on, or
the loss of an expected send -- expected by a member's waiting thread (S) or context (A, B) at its question/channel,
with no clean cut of its link after it; a wait for ever between ends whose sessions no crash touched, within one program
or caused by a crash elsewhere stays forbidden, and so does one after a crash that a clean cut followed; the finite
clause -- a waiting group can be extended until a member advances -- is excused by the first of these alone, on A, B and
S alike; on S an input takes from every link feeding its channel, so the model counts a loss on any such link as the
loss of an expected send; on A the buffer holds values, not send identities: the occurrence of an expected send is
attributed by net count as in `BufferFair` (the first step at which the count of its entry falls to its threshold);
copies (`dup`, `dropBuf`, `corrupt`) exist only where the receiver lacks `authenticLink`, so under the selected rows the
attribution is exact; the external-sender case, whose context has ended for ever (the context the wire names in that
program has a thread and every thread in it has ended, from t₀ on, as A's `ended x.dst`), is the second disjunct on A, B
and S, and it excuses the wait only if the session on the link that feeds it is complete as the waiting end sees it:
from some point on its walk from the last clean cut stands in state 0. A message in flight to a context that has ended
for ever leaves a run of A fair, so it excuses nothing. On S a signal that ends a wait (`-EINTR`) is no message: a group
that only signals wake waits for ever, and a message the signals keep from arriving is an expected send never delivered,
which is the loss above. A wait for a message the session still owes is a deadlock: a peer that ends in the middle of a
session is refused) and, where the receiving end selects the `authenticLink` row (row 20, which every text declaring a
session selects), not-linked authenticity remain of the composition (both ends select it only for the session-walk
clause); the IOMMU engine caches translations like real hardware (one sticky cache word per page, dropped only by an
invalidation of that page), so unmapping needs an invalidation and a stale translation to a freed region is a
memory-safety violation; the ideal run executes every private stretch of a context as one indivisible unit (a step is
visible only when another context or the outside can see it: an access to a cell that was ever shared or an atomic
access, synchronisation, the outside, authority passing, starting, ending, durability), so the refinement says that
every interleaving is equivalent to one in which private work runs undivided; B checks hold limits (`HoldWithin`); the
guard refuses any inductive relation between two values of one type of Core outside the base machines, libAB and
`Core/Lang/`, whatever its name. Timing: the duration of an instruction depends on the state of its domain's timing cell
(`Hw.timingCell`, shared or partitioned by the hardware row), every instruction changes that state (`Hw.touch`), and the
clock of a time-partitioned domain goes by its own steps alone; a text declaring `isolated n` selects the partition row
`32n + 2` and row `14` always with it, so a domain declared isolated never shares its timing cell; `cstep_time_isolated`
proves for every program that a domain with a timing cell of its own is untouched in its clock and timing state by every
step of another domain and of the outside, and where a row shares a timing cell the model shows the channel instead of
claiming isolation. Devices: the hardware's hash is an instruction (`hash`), the measurement unit folds with it, and the
translation engine's protocol is proved from its code (`translation_region_guarded`: a region is reached only behind a
nonzero table entry). A and B agree on what a context loses: a freed or quarantined handle leaves the context's handles
in A as it does in B. B admits every run of A, and the goal says so (every run of A of an accepted program, read event
by event with the reading of the trusted base `Trusted/Reading`, is an execution in B): `aRunsAreBExecutions`
(`Trusted/Proofs/AB/Run/Theorem`, on the standard axioms) proves that every run of A that keeps A's guarantees, crashes
included, read event by event (`Trusted/Proofs/AB/Reading`; a read names the latest update of its word that every crash
since kept), is an execution of B of the same code under the same hardware choice: the reading is well formed, satisfies
B's runtime (fresh and disjoint cells, real reads that see the latest surviving update, exclusive locks, answered
questions, crashes ordered with every event), every context of the program follows its thread in B from its entry and
again after every crash and acts only after its spawn, and every outside party only receives answers and writes as B
allows. Both sides state the same discipline: a question reaches its answer by hand-over, an allocation reuses a base
only where the cell is freed, a comparison goes through usable handles, a protection changes only the copies of the
handle it is applied to, in the acting context (copies another context holds by grant or share keep their right), and
equal answers authorise alike. The declarations are not supplied by the model: `CodeModel` gives only the code of a
program text and the checker, and the trusted base reads budgets, limits, recovery, outside parties, clearance, starting
domains and catalogue rows from the text (`Trusted/DeclText`); an accepted program has no `declare` line of an unlisted
form. Every libAB device has its protocol proved from its code (`LibAB/Protocols`): `enters_only_from` turns a check of
the code into a statement about every step of A wherever the device is linked, and each device acts only on the path its
request, flag or test selects and publishes only after the work it announces.

### 8.7 The text of the goal is the core text; the forms lie outside the trusted base

`GabbroGoal` quantifies over program texts and fixes their meaning: `M.elaborate p = elaborateText p`. The text it
speaks about is the **core text**: one instruction, declaration or clause per line, with the meaning tier 1 gives
it (`elaborateStmt`, `Decl.ofText`, the site map). A model can therefore neither decode witnesses from a text nor
give a core line another meaning than the base does.

The forms of the language (blocks, bounded loops, conditionals, scoped regions and locks, calls, and the forms of
the inventory) are not part of the trusted base; they live in `core/Core/Lang/`. The forms grow with the language
while the trusted base stays the size of A, B and the goal (§7):

1. **Forms and their translation.** `Form` is the inductive family of the surface forms (M₀.1), nested.
   `lower : List Form → core text` is one rule per form, with jump targets placed by address; the parser of the
   full syntax into forms belongs with it. Neither is trusted.
2. **Proofs per form.** That the core text of a form does what the form says (its effects, its interface, its
   reference steps, its sites) is a proved theorem in `Lang/`, form by form; it is never a premise of the goal.
3. **What a wrong translation can do.** Every leg of the goal holds for the core text the checker decides and the
   compiler compiles, whatever `lower` produced: a wrong translation can make a program compute something other
   than its forms say (the per-form theorems exclude that), never break a leg. Declarations and clauses pass
   into the core text line for line, a proved theorem of `lower`, so a translation cannot drop a label, a
   contract or a bound the user wrote.
4. **Calls.** `call`, `ret` and `callr` are instructions of the core with a return stack that no data reaches (§8.10),
   from step M₀.0c on, before the forms. A function of the source is a function of the core text: one block with its
   entry, its clauses and its frame. So `translate`, `confirm`, bounds of the stack, recursion and proofs about programs
   go function by function, and a program is never written out into its callers.
5. **Order.** The `if`/`else`/`while` blocks and assignments that `elaborateText` reads today move to `Lang/` with
   M₀.1, leaving one core line per instruction in tier 1.
6. **From core text to x86-64.** `translate` in `core/Core/Lang/` is one rule per core instruction into
   instructions of S, each with a proved theorem; with item 2 this gives one theorem per form: the machine code of
   the form does what the form says. The generic theorem over whole programs is composed from these and speaks of
   every accepted program. The rules and their proofs are not trusted; S, the encoding of its instructions and the
   image format are. A form without a rule is refused by name, never approximated. S grows with the rules
   and with nothing else (§7.2): it holds every x86-64 instruction a rule uses, with the behaviour the vendors state.
7. **The bootstrap.** x86-64 is its only target, and it has no intermediate representation and no optimisation. C1 is a
   small compiler written in Gabbro, proved in Lean to compute `translate` (over its functions as §8.8 gives them; a
   bound on core instructions of A is part of the equation) for every input whose certificate its own `confirm` takes.
   Its image is the byte string for which the Lean kernel has checked `translate C1 = bytes`, function by function; what
   computed the bytes is not trusted, so neither a C compiler nor the Lean runtime is. That C1 is accepted is shown in
   the same way: a certificate states what a checker had to find (types, ranges, loop invariants, sets of loans, the
   arithmetic steps of each decided clause), any program may have found it, and the function `confirm` in
   `core/Core/Lang/` decides whether it fits the core text, with the theorem `confirm p c = true → Local p`. The Lean
   kernel evaluates `confirm C1 c` function by function. These two evaluations happen once; no other output of a
   compiler or checker is given to the kernel. The end checker and the end compiler are proved in Lean for every input,
   and nothing checks their single results. The end checker searches freely; its parser, its rules, the `confirm` it
   contains, the evaluation of counterexamples and its end within the step limit are proved, so a fault of the search
   can only end in `undecided`. C1 compiles the end checker and the end compiler; the end compiler then compiles itself
   (§8.4). The program that runs the Lean kernel is itself the output of a C compiler, so the acceptance of the image
   checks the equation and the proofs it rests on with the kernel built twice from one source, by GCC and by Clang, and
   with the second checker. All of them must accept, and the file on the disk must equal the checked bytes. A
   disagreement stops the bootstrap; it is never settled by a vote. This lowers the risk in the assumption "the Lean
   kernel" and adds none.

The user never writes core text: it is the representation the checker and the compiler read, as AGENTS.md §2
requires of every instruction-shaped interface.

### 8.8 Proofs about programs

The checker decides clauses. What is more than a clause (a kernel gives no right without a login, a compiler computes
`translate`, a checker accepts only what is true) is stated and proved in Lean about the program itself. A user program
never needs such a proof to be accepted, and `GabbroGoal` never has one as a premise; the bootstrap needs those of steps
T3, K and E3. Every proof depends on the same three axioms. This section adds no rule about machines, memory, crashes,
faults or devices: they are those of tier 1 and of sections 2 and 3, and where a proof needs one it uses the definition
itself.

1. **The statement.** A *program theorem* says `Phi p` of a core text `p`, the constant `lower P` of the exported forms
   `P`. `Phi` is about all runs of machine A over `p`, about all executions of machine B, or, for a bootstrap image,
   about all runs of S, for the `M₀` of `GabbroGoal`. A claim about S follows from the claim about A by the theorem of
   `translate` for the target (section 8.7 item 6) and speaks of what that theorem relates: exchanges with the outside,
   marks, starts and ends of contexts, not registers or places. For an image of the end compiler the claim about A is
   enough where the text is `ScOnly` and reads no clock or has one thread; else the claim about B is transferred (§8.4
   line 12). It is written in the words of tier 1 and of definitions given beside it; none of these names the program,
   and forms, `Denote`, views and exported definitions do not occur. A claim for A and for B is proved for each by
   itself, and its definitions are proved to agree on what the coupling of the goal relates.
2. **The premises.** They are the gates of a leg of the goal, by their names there, with the hardware, the start, the
   outside and every fault they leave open quantified as that leg quantifies them. A gate that the leg does not have is
   not allowed, with one exception: `Genuine` for modules loaded at run time. Any other condition stands inside `Phi`.
   That the checker accepts `p` is such a gate; the kernel never evaluates it for a program.
3. **Not empty.** Beside every program theorem stand `NAME_erfuellbar`, runs of `p` under exactly its premises in which
   what `Phi` allows and what it guards against being done wrongly are both tried (a login that succeeds and one that
   fails); and `NAME_refutable`, another text `p'`, the program with one named change, accepted and with the same
   premises, for which `¬ Phi p'` is proved. All of them have acceptance as a premise; the acceptance of the proof (item
   5) runs the checker on `p` and on `p'` and is red unless both are accepted. What a clause can say is a clause and
   needs no program theorem.
4. **Trust.** Trusted for a program theorem are its statement with the definitions beside it, tier 1 and the Lean
   kernel. `Denote`, the views, their laws, the translation of clauses and the exporter do not occur in the statement,
   and `lower` only inside the constant `p`, which item 5 ties to what was compiled; so an error in them can only stop
   the proof. A *library theorem* speaks of a function through its view (item 7); there `Denote` and the view are read
   and trusted too, and its statement shows it by naming them.
5. **The link to the shipped file.** Lean proves something about `p`. That the shipped sources give this `p` is
   computed: the acceptance runs the deterministic exporter on them, for the configuration, the target and the generic
   instances of the image, and is red unless it gets the imported file byte for byte, the axioms are the three, and the
   compiler compiled the same `p`. It runs the guards of `core/` on every file of the proof, and prints beside the
   theorem its statement with all definitions, its gates, the rows of the text and its axioms. Until the parser is
   proved to agree with the parse relation of section 2, and the checker and the compiler are proved, the acceptance
   says "about the exported program" and names what is still trusted. **The exporter is a Gabbro program.** It is part
   of C1 and of the end compiler and uses their parser and their `lower`; steps T3 and E3 prove that for sources which
   the parse relation of section 2 relates to forms `P` it writes the text of `lower P`. Only the first export of C1
   comes from another program, which is not trusted: the bytes of C1 are `translate` of the text Lean has checked, and
   C1, run on its own sources, must write that same file byte for byte, or the bootstrap stops. After that no exporter
   but the one in Gabbro is used.
6. **`Denote`.** The meaning of a form stays its core text. `Denote` in `core/Core/Lang/` is a relation between a start,
   a list of exchanges, a number of core instructions and an outcome, generic, by recursion on the form, and proved to
   follow from the core text. What the program does not choose is an exchange or a free result, the callee of a function
   value included; where the gates leave faults of memory or processor open, so is a value or a place that a fault
   changed. Every way a run can go on or end is an outcome, being watched only up to some point included. Generic
   theorems connect it with the machines, in both directions and for A and B each by itself:
   - *Every run is described.* What a context does between two crashes is a run of `Denote` of its body or the beginning
     of one, from the durable words at that start (`denote_soundA`, `denote_soundB`). This carries what holds of every
     run and each of its beginnings.
   - *Described runs exist.* A run of `Denote` of one context whose exchanges and free results the outside, the host and
     the hardware may give is the run of that context in a run of A and in an execution of B. For several contexts the
     runs must fit together (what one reads another wrote, locks and starts in one order), which is a hypothesis of the
     theorem. This gives the runs of item 3. Progress, comparisons of two runs, probabilities and times come from the
     legs of the goal.
7. **The function view.** Where the checker shows that a function ends and `Denote` has neither an exchange nor a free
   result, there is exactly one outcome that is not cut short for every start that satisfies `requires`, and the
   function is a Lean function there. The exporter writes a plain definition of it with the equation to `Denote`: its
   parameters and locals are variables of Lean, so a proof about it knows no names and no table of values. Loops and
   recursion go by the measure of the clauses; what a loop keeps beyond its clauses is stated in the proof. With free
   results only it is a relation.
8. **Borrows in the view.** `&` is a value in, `&mut` a value in and a value out on every way back to the caller, `&out`
   the part that was written. A function that returns a `&mut` gives the part and `put`, which belongs to the call and
   places a changed part into the whole. Per form is proved, wherever the part is there (an index within the length, a
   place that is taken): putting back what was taken changes nothing; what was put is found; of two `put`s the last
   counts; `put`s into places that do not overlap can be exchanged and leave each other's part as it is; `put`s compose,
   for a borrow taken from a borrow, held in a record or in a variable that moves on; and reading and writing through
   the borrow is reading and writing the part. A type that is written through `&` (SYNTAX.md 7.3) has no function view.
9. **Clauses.** Each kind of clause has one proved translation: about values into a proposition about the view, about
   effects into one about the exchanges, about costs into one about the number of core instructions; a `decreases` gives
   the measure, a `from` the whole that `put` changes. What the checker decided, the inferred clauses included, is so
   available as a theorem with the premise that the checker accepts `p`.
10. **Cost.** Theorems about the machine are proved for every program that contains functions with given lemmas. The
    program is a balanced tree of functions, each a constant of its own that a proof uses without its value; that the
    program contains a function is shown along one path. The clauses and lemmas of a function stand in a file that says
    nothing of its body, and other proofs import only this one; none of them names a place in the code. After a change
    of a body that leaves its clauses as they are, only the proof of that body, the tree and the theorems about the
    whole program are checked again. The limits of `core/` for time, memory and file length hold for every file. The
    probe of each step measures at 10,000 and at 100,000 lines the whole check and the check after one changed body, and
    passes when the first grows in proportion and the second, without loading, only as fast as the tree and the
    statements about the whole program.
11. **Views beyond functions.** Contexts with locks and atomics, starts and crashes, hostile and loaded code, devices,
    lanes: each gets its view with its forms, and `Denote` the exchanges and outcomes these forms need. A view is proved
    to contain what every run of A under the gates of item 2 does, and what every execution of B does; a view that
    leaves one out has no such proof. For several contexts it is a relation on all of them together: what is read under
    a lock is what its last holder left, proved over A and over B from their legs about races and locks. A view is
    accepted with the probe that the table of steps names, and a probe about safety against an opponent takes the
    strongest one that the machine has.

### 8.9 The crypto leg in its general form

The core knows no cipher, hash, tag or signature. It knows keys, draws, uses and releases. What a release computes is a
function defined in the text; that its results tell nothing is said by the row of the release. The instructions
`crypto`, `wrap` and `mac`, the state fields `noncesSeen`, `keysUsed` and `keysOnce`, the hardware functions `Hw.mac`
and `Hw.keyOf`, the row `CryptoOk` and `TagPurpose` leave the core; single rounds of ciphers and hashes and the
carryless product are ordinary total functions on words (X3).

**The idea.** A key lives in a cell of its own kind whose label has a bit that nobody is cleared for (`keyBit`). What is
computed with a key has this bit too, by the ordinary label rules, so it reaches no data cell, no output and no
observer. One step takes the bit off: `reveal`, the end of a *use* of the key under a declared release, and only when
the cell holds the value of the function that the release names. The run of a program is then exactly what the
definitions of cryptography speak about: an opponent who sees the values of a named function under a key that was drawn,
with every number at most once, and nothing else of that key.

**Declarations and shared words** (`Trusted/Decl`, `Trusted/Event`):

```lean
/-- The label bit of keys and of what is computed with them. No clearance, channel or level of a text has it
    (`DeclsWellFormed`); bit 64 is the bit of leftovers. -/
def keyBit : Nat := 1 <<< 65

/-- Where the words of a key come from. Two keys of one origin have the same words, or words that nobody can tell
    apart beforehand; `apart` says that keys of different origins have different words. -/
inductive Origin where
  | drawn (n : Nat)                                          -- the n-th draw of the run
  | derived (parent : Origin) (fn : Nat) (info : List (List Nat)) (apart : Bool)  -- by `fn` from `info`
  | salted (n fn : Nat) (info : List (List Nat))             -- the same with draw `n` as salt, whatever the parent is
  | given (n : Nat)                                          -- from outside; its words name nothing

/-- The key is new in this run, and no key of another origin has its words. -/
def Origin.New : Origin → Prop
  | .drawn _ | .salted .. => True
  | .derived p _ _ apart => apart = true ∧ p.New
  | .given _ => False

/-- `declare key N …`: what a release does. It rests on the row of kind 23 with the number of the release. -/
structure KeyRelease where
  purpose : Nat                 -- of the key cells it uses
  fn : Nat                      -- the function defined in the text that it computes
  derives : Option (List Nat)   -- it makes a key, which parties of these levels can compute too; `none`: it reveals
  apart : Bool                  -- a derivation whose row says: other data or another salt, another key
  keyWords : Nat                -- the length of the key that the function takes
  numbered : Bool               -- each use takes a number that no other use of the key takes
  level : Nat                   -- the label of what it reveals; never `keyBit`
  carries : List Nat            -- purposes of the keys it may take as data
  limit : Nat                   -- at most so many uses with one key
  size : Nat                    -- at most so many bytes of data in one use

/-- One use. A `Range` is a handle with an offset and a number of bytes. -/
structure Use where
  (key : Handle) (num : Option Nat) (data : List Range) (salt : Option Handle) (dst : Range) (rel : Nat)

/-- What a use finds at its begin: the words of key, data and salt with the number of its draw, the whole cell of `dst`;
    `label`, the join of the labels of the data, where a carried key counts with the level of the release, since it is
    protected by the key that carries it; and `shape`, the join of the control and of the labels of the number, the
    offsets and the sizes. -/
structure Found where
  (key : List Nat) (data : List (List Nat)) (salt : Option (Nat × List Nat)) (cell : List Nat) (label shape : Label)

/-- What the state of A records of a use. -/
structure Used extends Use where
  (origin : Origin) (found : Found)

/-- What the cell of `dst` has to hold at the end: what it held, with the value of the function in the range (`put`
    fills the range, with zeros where words are missing). -/
def Decl.result (d : Decl) (u : Use) (f : Found) : List Nat :=
  put f.cell u.dst (d.value u.rel f.key u.num (f.salt.map Prod.snd) f.data)
/-- The same with zeros in the range: the use was given up. -/
def Decl.cleared (u : Use) (f : Found) : List Nat := put f.cell u.dst []

def KeyRelease.origin (ρ : KeyRelease) (parent : Origin) (f : Found) : Origin :=
  match f.salt, ρ.apart with
  | some (n, _), true => .salted n ρ.fn f.data
  | s, a => .derived parent ρ.fn ((s.map Prod.snd).toList ++ f.data) a
```

`d.value` is the meaning of the definition that the text gives for `fn`: a term over words whose functions may call
themselves with a smaller measure. Tier 1 holds this meaning, a total function; M₀.3a widens the terms by numbers
without width and changes no component of the state. `Decl.heldBy P` lists the levels of the parties that may know the
keys of purpose `P` too. `DeclsWellFormed` refuses a release without its row or its definition, a numbered one that
derives, one without a number that reveals and carries keys, because equal keys would show as equal results, and two
releases of one function that differ in `apart`. `d.fullWord q` says that the declared random question `q` draws every
word below `2 ^ 64` alike: a key drawn from fewer values is no key.

**Instructions** (`Trusted/Instr`), each with one step in A and one event in B:

| Instruction | Effect |
|---|---|
| `draw k q` | fills the cell of `k` with fresh answers to the declared random question `q`, each a full word; the cell keeps the number of the draw until it is written, and the mark *unread* until it is read, compared, written back or part of a use |
| `use u` | begins a use: records what it finds and raises the label of the cell of `u.dst` by `keyBit`; `dst` may be one of the data, so work in place needs no copy |
| `keyLoad r k off rel` | reads a word of a key cell inside a use of release `rel`; the label of `r` gets `keyBit` |
| `reveal dst` | ends a use. The label of the cell becomes the level of the release and the control, joined with the label it had before the use unless the range is the whole cell |
| `keyMake k purpose from` | makes the data cell of `k`, held by this context alone, a key cell with `keyBit`: `from` is `drawn`, `given`, or `derived`, which ends the use of a release that derives into this cell |

`draw` replaces a read of the random source into data where a key or a salt is meant; `Usable`, `Sole` (no other context
or party holds a handle of the cell) and `cellLabel` are those of the memory legs. No allocation makes a key cell; only
`keyMake` does. A cell has at most one open use. For the legs on memory, races and erasure `draw` is a write of the
cell, `keyLoad` a read, `use` a read of key, data and salt, and `reveal` and `keyMake` an access of the whole cell of
`dst`, each through its handle. Recording is ghost: no instruction of this table but `draw` and `keyLoad` has code. In a
transient run `reveal` and `keyMake` take no bit off, so a loop of rounds that is left too early in speculation shows
nothing; a barrier (row 10) is needed only before a branch or an address made of what was revealed, as after a login.

What a body computes with the key it keeps in registers and in cells that were allocated with `keyBit` in their label;
such a cell is no data of a use, nobody reads it outside, and it is erased at its end like every labelled cell. A key
that is prepared once for many uses (the round keys of a cipher) is a key of its own, derived, with one layout for every
implementation that uses it.

**The leg over A** (`Trusted/Properties2`). The state gains `origin`, `made` (each origin with the purpose of a key that
was made of it), `drawnAt`, `uses` and `openUses`. A crash keeps the first four and empties the last, since the contexts
that would end those uses are gone.

```lean
def keyHygienicAt (d : Decl) (s : State) : Step → Prop
  | .access _ via .. | .persist _ via => ¬ s.IsKey via
  | .ctEq _ a b .. => ¬ s.IsKey a ∧ ¬ s.IsKey b
  | .draw c k q .. => d.fullWord q ∧ s.Sole c k ∧ s.WritesData c k
  | .use c u =>
      ∃ ρ o, d.keyRelease u.rel = some ρ ∧ 32 * u.rel + 23 ∈ d.rows ∧ s.KeyFor c u.key ρ.purpose ∧
        s.origin u.key = some o ∧ s.keyWords u.key = ρ.keyWords ∧ s.Sole c u.dst.via ∧ s.WritesData c u.dst.via ∧
        s.openUseAt c u.dst.via = none ∧ s.inDurable u.dst.via.loc = false ∧ Flows (s.shapeLabel u) ρ.level ∧
        (∀ r ∈ u.data, s.ReadsData c r.via ∨ ∃ P ∈ ρ.carries, s.KeyFor c r.via P ∧
          (ρ.derives = none → ∀ ℓ ∈ d.heldBy ρ.purpose, ℓ ∈ d.heldBy P)) ∧
        (u.data.map Range.size).sum ≤ ρ.size ∧
        ρ.numbered = u.num.isSome ∧
        (∀ n, u.num = some n → o.New ∧ (∀ ℓ ∈ d.heldBy ρ.purpose, Flows (s.dataLabel u) ℓ) ∧
          ∀ v ∈ s.uses, v.origin = o → v.num ≠ some n) ∧
        (u.num = none → Flows (s.dataLabel u) ρ.level) ∧
        (∀ w, u.salt = some w → ρ.derives.isSome ∧ ∃ n b, s.drawnAt w = some (n, b)) ∧
        (s.uses.countP fun v => decide (v.origin = o ∧ v.rel = u.rel)) < ρ.limit
  | .keyLoad c key _ rel .. => ∃ v ∈ s.openUses c, v.rel = rel ∧ (key = v.key ∨ key ∈ v.data.map Range.via)
  | .reveal c dst => s.Sole c dst ∧ ∃ v ρ, s.openUseAt c dst = some v ∧ d.keyRelease v.rel = some ρ ∧
      (s.words dst = d.cleared v.toUse v.found ∨ ρ.derives = none ∧ s.words dst = d.result v.toUse v.found)
  | .keyMake c k P src => s.Sole c k ∧ s.WritesData c k ∧ s.inDurable k.loc = false ∧
      match src with
      | .drawn => ∃ n, s.drawnAt k = some (n, true) ∧ ∀ P', (.drawn n, P') ∉ s.made
      | .given => s.cellLabel k ∈ d.heldBy P
      | .derived => ∃ v ρ ps, s.openUseAt c k = some v ∧ d.keyRelease v.rel = some ρ ∧ ρ.derives = some ps ∧
          v.dst.whole ∧ s.words k = d.result v.toUse v.found ∧
          (∀ ℓ ∈ d.heldBy ρ.purpose ++ ps, ℓ ∈ d.heldBy P) ∧
          ∀ P', (ρ.origin v.origin v.found, P') ∈ s.made → P' = P
  | .restore _ | .fork _ => False
  | _ => True

/-- No context ends or leaves its domain with a use open; a forced exit waits for its end, as it waits for a lock. -/
def UsesClosed (init : State) (r : Run) : Prop :=
  AllSteps init r fun s st => ∀ c, st.leaves c → s.openUses c = []

def CryptoHygienic (d : Decl) (init : State) (r : Run) : Prop :=
  AllSteps init r (keyHygienicAt d) ∧ UsesClosed init r
```

`ReadsData c h` and `WritesData c h` say that `c` holds `h` with this right and that its cell is live, of kind data and
without `keyBit`; for a cell in which a use of `c` is open, `WritesData` leaves out the bit. `s.KeyFor c h P` says that
`c` holds `h`, and that its cell is live, of kind key and of purpose `P`; `s.keyWords` is its length. `s.openUses c` are
the open uses of `c`, `s.openUseAt c h` the one whose `dst` lies in the cell of `h`; `s.dataLabel u` and `s.shapeLabel
u` are `label` and `shape` of `Found`. A context that is interrupted keeps its open uses; `leaves` is true of its end, a
change of its domain and `drop`.

What each condition stops:

| Program | Condition |
|---|---|
| reveals the key, a state after few rounds, or anything but the value; changes bytes beside the range | the words of the cell at `reveal` |
| draws a key, copies it as data, then makes the key | the cell is no longer *unread* |
| draws a key from few values, or takes a short key for a function that wants a long one | `fullWord`; `keyWords` |
| chooses the number, the place or the length by a secret | `shape` flows to the level of the release |
| makes a key, crashes before its words are durable, and seals with what it finds | no key cell and no open use lies in the durable region |
| makes one draw, or one derivation, a key for two purposes, or splits one key in halves for two | `made`; two keys come from two derivations with two infos |
| derives a key twice and starts its numbers again | both cells have one origin, and numbers count for the origin. Two releases of one function give one origin too |
| takes one key out of two wraps, or from an exchange whose half serves often, and starts its numbers again | without `apart` the result is not `New` and seals nothing before it is derived with a salt; made twice from the same data it has one origin, so one purpose and one limit |
| reads one key twice from a disk and derives with one salt and one info | the origin of a salted key leaves out the parent |
| two threads take one number, or a run takes one again after a crash | `uses` belongs to the run and stays |
| seals under a key that a peer has agreed to, for somebody else than the peer | `heldBy`: the label of the data must flow to every party that knows the key; a key that is derived from such a key or carried by it is known to the party as well |
| names a row that says nothing of the release | the row is the one of kind 23 with the number of the release |

**The leg over B** (`Trusted/Axiomatic/Flow`), written over events and without a list of what was used. A `use` carries
what it found, `reveal` and `keyMake` the use they end and the words of the cell:

```lean
/-- The origin of the key in the cell of `h`, read off the event that made it. -/
inductive Execution.OriginOf (x : Execution) (d : Decl) : Handle → Origin → Prop
  | drawn {i c h P n ws} : x.event i = some (.keyMake c h P (.drawn n) ws) → x.OriginOf d h (.drawn n)
  | given {i c h P ℓ ws} : x.event i = some (.keyMake c h P (.given ℓ) ws) → x.OriginOf d h (.given i)
  | derived {i j c h P ws u f ρ o} :
      x.event i = some (.keyMake c h P (.derived j) ws) → x.event j = some (.use c u f) →
      d.keyRelease u.rel = some ρ → x.OriginOf d u.key o → x.OriginOf d h (ρ.origin o f)

/-- The cell of `h` holds before `i` the answers of draw `n`; `Unseen`: and nobody has read them. -/
def Execution.Holds (x : Execution) (h : Handle) (n i : Nat) : Prop :=
  ∃ m c q ws, m < i ∧ x.event m = some (.draw c h q n ws) ∧ ∀ j, m < j → j < i → ¬ x.Writes j h
def Execution.Unseen (x : Execution) (h : Handle) (n i : Nat) : Prop :=
  ∃ m c q ws, m < i ∧ x.event m = some (.draw c h q n ws) ∧ ∀ j, m < j → j < i → ¬ x.Touches j h

def CryptoHygiene (x : Execution) (d : Decl) : Prop :=
  -- an access, a comparison or a write-back touches no key cell; a use and `keyLoad` do not count as one
  (∀ i h, x.TouchesAsData i h → ¬ x.IsKey h i) ∧
  (∀ i c h q n ws, x.event i = some (.draw c h q n ws) →
    d.fullWord q ∧ x.AloneAt i c h ∧ x.WritesData c h i) ∧
  -- every use: its release, its key, its data, its number
  (∀ i c u f, x.event i = some (.use c u f) →
    ∃ ρ o, d.keyRelease u.rel = some ρ ∧ 32 * u.rel + 23 ∈ d.rows ∧ x.KeyFor c u.key ρ.purpose i ∧
      x.OriginOf d u.key o ∧ f.key.length = ρ.keyWords ∧ x.AloneAt i c u.dst.via ∧ x.WritesData c u.dst.via i ∧
      (∀ j v, x.OpenAt j c v i → v.dst.via ≠ u.dst.via) ∧ ¬ x.InDurable u.dst.via ∧ Flows f.shape ρ.level ∧
      (∀ r ∈ u.data, x.ReadsData c r.via i ∨ ∃ P ∈ ρ.carries, x.KeyFor c r.via P i ∧
        (ρ.derives = none → ∀ ℓ ∈ d.heldBy ρ.purpose, ℓ ∈ d.heldBy P)) ∧
      (u.data.map Range.size).sum ≤ ρ.size ∧ ρ.numbered = u.num.isSome ∧
      (∀ n, u.num = some n → o.New ∧ (∀ ℓ ∈ d.heldBy ρ.purpose, Flows f.label ℓ) ∧
        ∀ j c' u' f', j ≠ i → x.OriginOf d u'.key o → u'.num = some n → x.event j ≠ some (.use c' u' f')) ∧
      (u.num = none → Flows f.label ρ.level) ∧
      (∀ w, u.salt = some w → ρ.derives.isSome ∧ ∃ n ws, f.salt = some (n, ws) ∧ x.Holds w n i) ∧
      (x.usesOf o u.rel).length ≤ ρ.limit) ∧
  -- a key word is read inside a use of this key or of a key it carries
  (∀ i c key off rel w, x.event i = some (.keyLoad c key off rel w) →
    ∃ j u, x.OpenAt j c u i ∧ u.rel = rel ∧ (u.key = key ∨ key ∈ u.data.map Range.via)) ∧
  -- a use ends with the value of its function, or with zeros
  (∀ i c dst j ws, x.event i = some (.reveal c dst j ws) → x.AloneAt i c dst ∧
    ∃ u f ρ, x.event j = some (.use c u f) ∧ x.OpenAt j c u i ∧ u.dst.via = dst ∧ d.keyRelease u.rel = some ρ ∧
      (ws = d.cleared u f ∨ ρ.derives = none ∧ ws = d.result u f)) ∧
  -- every key: where it comes from, and one purpose for one origin
  (∀ i c h P src ws, x.event i = some (.keyMake c h P src ws) → x.AloneAt i c h ∧ x.WritesData c h i ∧
    ¬ x.InDurable h ∧ match src with
    | .drawn n => x.Unseen h n i ∧ ∀ j c' h' P' ws', j ≠ i → x.event j ≠ some (.keyMake c' h' P' (.drawn n) ws')
    | .given ℓ => x.labelAt h i = ℓ ∧ ℓ ∈ d.heldBy P
    | .derived j => ∃ u f ρ ps, x.event j = some (.use c u f) ∧ x.OpenAt j c u i ∧ u.dst.via = h ∧ u.dst.whole ∧
        d.keyRelease u.rel = some ρ ∧ ρ.derives = some ps ∧ ws = d.result u f ∧
        (∀ ℓ ∈ d.heldBy ρ.purpose ++ ps, ℓ ∈ d.heldBy P) ∧
        ∀ o k c' h' P' src' ws', x.OriginOf d h o → x.OriginOf d h' o →
          x.event k = some (.keyMake c' h' P' src' ws') → P' = P) ∧
  -- every use is closed before its context goes
  (∀ i c, x.Leaves i c → ∀ j u, ¬ x.OpenAt j c u i) ∧
  (∀ i, x.event i ≠ some .restore ∧ x.event i ≠ some .fork)
```

`AloneAt`, `KeyFor`, `IsKey`, `OpenAt`, `Leaves` and the two rights on data are read off the graph by the events before
`i` of the context and by happens-before for what other contexts gave away, as `Holds` and `LiveAt` of the memory legs
are today; none names a list of A. `Hb` orders the events between a draw and its key, since nobody else holds the cell.
The words in `use`, `keyLoad`, `reveal` and `keyMake` are bound to the writes they read, like those of a load; the
number of a draw is the place of its event; being part of a use counts for `Touches`; a crash closes every use.
On S a use, a reveal and a `keyMake` are marks of the image (`tr.op`), as `crypto` is today, and the words are those of
the memory at the mark.

**How a program shows the value.** The condition of `reveal` is a clause like every other, and the checker decides it.
The function of the release is a *definition*: short, without tables, written like the standard, and without code in the
image. Each implementation (rounds of the hardware, lanes, plain words) has `out == f(…)` as an ordinary `ensures` that
it reaches in steps, by the invariants of its loops and by statements about values (SYNTAX.md 7.2). So all of them share
one release and one row, and a new processor adds no assumption. Rounds of a cipher stand in definition and code as the
same function, so they are compared without looking at a bit; products with prepared powers and arithmetic in limbs need
the identities of SYNTAX.md 22.7. A release whose definition is the code itself is sound too, but its row then speaks of
a function that nobody compared with a published one.

**What an observer learns.** `SecureA`, `Secure` and `S.Secure` take the words of every `reveal` whose level flows to
the observer as inputs, as they take the result of a revealed comparison today: the run without secrets writes the same
words at its `reveal` (`Hw.freeTold`; on the hardware a `reveal` leaves the words as they are), and every other thing
the observer sees is the same. By the leg above these words are values of declared functions, so the goal says: *of
every secret the observer learns only the values of the declared releases, each under a key that keeps the leg above.*
Time, addresses, lengths and every other output depend on no secret and no key. What the values tell is what the row of
the release says of its function, in the words of the science of ciphers (`hard.indistinguishable(F)`,
`hard.unforgeable(F)`), and the build report names it; the probabilistic leg takes them as given and says nothing of
their distribution. The row speaks of `F` in the presence of all other releases of the same purpose, since they work
with the same key: a block of the cipher in the open beside a seal, or two derivations whose results overlap, make the
row false though each function alone is good. With `apart` it also says that other data or another salt give another
key, for as many uses as the limit allows: a half of an exchange that serves once has it, though two points may have one
result. The report therefore prints the releases of a purpose together.

**Definitions of `core/` that change.** `Instr` (five for three), `Ref.Step`, `Ref.State`, `Axiomatic.Ev`,
`cryptoHygienicAt`, `CryptoHygienic`, `CryptoHygiene`, `S.CryptoHygiene`; `ReleasesDeclared` on all three (a reveal
names a declared release with a selected row; the count of revealed comparisons stays); the inputs of `SecureA`,
`Secure`, `ProbNoninterferent(B)`, `S.Secure`; `Hw` and row 23, which becomes a family of rows with the number of the
release as argument; `rowsOfText`; `heldBy`; `CryptoTrigger` (a key cell or one of the five instructions); `Decl` with
`declare key` and the definitions of the functions; `NonVacuous`.

**Not vacuous.** (1) `goal_satisfiable` needs an accepted program that draws a key, seals two secrets of different value
under two numbers, sends both, opens one and answers on the outcome; its rows are satisfiable, since a row about a
function restricts no machine. (2) One refused text for each part, as a conjunct of `NonVacuous`: a number used twice; a
number used twice through two cells of one origin; one origin for two purposes, with `apart` and without; a key made of
a draw that was read, of a coin, or too short; a number chosen by a secret; a second use of an open cell; a key in the
durable region; a sealing for a reader under a key that another party holds; a release without its row; a sealing under
a given key and under one that came out of a wrap; a key read outside a use; a key as data of a release that does not
carry it; a key word revealed instead of the value; a byte beside the range changed; the limit passed by one, the size
by one. (3) The leg speaks of runs in which a key is really used, since every use is an event of A and of B.

**Not weaker than the leg it follows.** Each part of the present leg is a case of the new one, except the last:

| Today | Now |
|---|---|
| no access and no comparison reads a key cell | the same; `keyLoad` reads it, inside a use, into a register that nobody may see |
| the key has the purpose of the operation | the same, and for every word that is read |
| a number is not used twice with one key *cell* | not with one *key*: two cells with the same words count as one |
| a key without number serves once, or tags of public data | a release without number shows only what its data may show, with a limit |
| a key leaves by `wrap` alone | a key leaves by a release that carries its purpose |
| no restore, no fork | the same |
| the result of `mac` is free of its label because of `CryptoOk` | it is free because of a declared release with a selected row, whose function it is shown to be |

`CryptoOk` says that one word of output is possible for every datum. It holds for the function `Hw.mac`, which no
processor has, and is false for every cipher whose text is longer than its key, so with it no real library could be
accepted without a contradictory premise. In its place stands the lemma `told_nothing`: for a release whose function has
the property that `CryptoOk` states (every output is reached from every datum by some key), the revealed words need not
be inputs of the comparison. So whatever follows today follows still.

**Limits, said openly.** The rows of releases are assumptions about functions, of the kind *selected row*; they are no
statement about a machine and no part of a proof. A key that came from outside or out of a wrap seals nothing itself,
because the program cannot know where its numbers were used; it opens, tags within its limit, and derives a new key with
a drawn salt. Whether two given keys have equal words the program cannot rule out either, so limit and purpose hold for
each given key by itself. The rows speak of keys whose words were drawn alike: how hard a given key is to guess (a
password) no row says, and the build report names the releases that work with given keys. A limit counts the uses of
this run. The data of a use are there when it begins: a text that is still arriving is sealed record by record. A use in
place whose range is only a part of its cell leaves the label of the cell, so it takes a cell of its own (X16) or writes
to another one. A signature that needs a secret number of its own computes it from key and text, so the whole is one
function (Ed25519, and ECDSA by RFC 6979). Two linked programs that derive one key from an exchange name the end that
seals in the info of the derivation (X23, step M₀.5).

### 8.10 Thin forms of the extensions that change the state

Step M₀.0c brings each of these with the smallest form that makes its step happen, its rules in A and in B, and its case
in both invariants. A names what is added to `Ref.State` or to the control of a context, B what is added to the events
and to their order. No entry names an architecture.

| | State of A | Events and order of B | Instructions | Legs that see it |
|---|---|---|---|---|
| **X5** call | control: a list of frames (return address, saved registers from number `w` on, their labels and handles) | the same list in the thread; no event, since no other context can notice a call; the saved values are no reads | `call t w`: registers below `w` are shared with the callee, those from `w` on come back at `ret`; `ret`; `callr r T` jumps only to an entry of the declared table `T`; `tail t` ends the frame as `ret` does and goes to `t` (`@tail`) | memory safety and leaks (saved handles stay held), flow (the return follows the label of the call), bounds (`declare depth`), written before read, progress by the measure of a recursion; transient runs may return wrongly without row 12 |
| **X10, X17** what the hardware picks | none | `choose` names the word; in program order, ordering nothing | `choose r q rs`: any word of the set that `q` of the text gives for `rs`, with the labels of `rs`; an empty set is refused | written before read, flow, determinism (a text with `choose` has it only under a policy that leaves one word); a form that rounds or estimates rests on it |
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
