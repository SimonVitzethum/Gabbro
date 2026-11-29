# PERFECT-MODEL — the one definition of Gabbro's goal theorem, its model and the way there

Status: **binding**. This file is the ONLY place where the goal theorem, the model it speaks about and the
construction of that model in the package `core/` are defined. `AGENTS.md` §3 and the rows B23, B24 and O27 of
[PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) point here and hold no own version. It changes only by an explicit
decision, shown as a concrete diff of this file before merge; nothing else may restate, extend or soften it. A
draft elsewhere is not a decision.

## 1. The promise

> For every text `a` that denotes a program `E` which the checker accepts, with or without proofs of its logic,
> and for every hardware and environment described by the catalogue rows `E` selects: **every run of the
> implementation is a run of the ideal meaning `I` of `E` with the same environment answers and the same effects
> in the same order, and under the hardware fairness of the selected rows no thread hangs whose next `I` step is
> enabled.**

Everything `I` allows is the program's logic. Everything `Impl` marks as an error step, and every violation of the
properties of §2.2 and of the legs of `GoalLegs`, is an error and is excluded; the properties of §2.2 are defined
over machine primitives, independently of the error marks, so an error class nobody marked still violates them.
"Effects" are all effects the pinned semantics records: outside questions and answers, device accesses, outputs,
stops, internal state changes and authority effects — an unauthorised internal write that is undone before any
output is an error too. The promise is over the modelled machine of `core/` (for the fragment retained from the
frozen model also G∞, transported in M11; new low-level forms have no G counterpart; after B6/C9 the image). The
user is not a premise. Hardware enters only as catalogue rows.

**Logic proofs are optional; safety is not.** Acceptance is decidable and needs no proof of the program's logic
(§3.2). Every guarantee of the language — memory safety, authority, isolation, race freedom, lock discipline,
TOCTOU freedom, bounds, information flow — holds for every accepted program, proved or not. A clause without a
proof is executed as a run-time check whose failure is the defined outcome `violated` of `I`; a proof of the clause
removes the check and makes that outcome unreachable for it. Proofs therefore buy speed and the absence of
`violated`, never safety.

## 2. The theorems

```lean
theorem gabbro_goal :
    NonEmpty                                              -- §2.1: nothing below holds vacuously
  ∧ ∀ a E P, Denotes a E → Accepted E P → Proved E P → ∀ H, Hardware (catalogue E) H →
      (∀ s, AdmissibleStart E H s → ∃ ρ, Runs E P H ρ ∧ start ρ = s)
    ∧ ∀ ρ, Runs E P H ρ → ∃ ι, I.Runs E P ι ∧ Refines E P H ρ ι

theorem gabbro_ni :
    NINonEmpty                                            -- §3.8: NI is refutable and non-degenerate
  ∧ NI
```

`gabbro_goal` has two parts: it is not vacuous, and every run of every accepted program refines ONE run of `I`.
`gabbro_ni` stands beside it, says that no secret leaks, and shares its definitions. `a` ranges over RAW TEXT. `P`
is a decidable selection of the program's clauses: those whose check is removed. `Accepted E P` requires every
clause that is not `Executable` to be in `P`; `Proved E P` — the optional proofs — says that each clause in `P` is
true over `I.Runs E P`. `Proved E ∅` always holds, and `Accepted E ∅` holds for every program whose clauses are all
executable. `Runs E P` checks exactly the clauses outside `P`. The names are pinned definitions (§2.1):

```lean
def NonEmpty : Prop :=
    (∀ a, WellFormedText a ↔ ∃ E, Denotes a E)
  ∧ (∀ a E E', Denotes a E → Denotes a E' → E = E')
  ∧ (∀ f : Form, ∃ a E P, Contains a f ∧ Denotes a E ∧ Accepted E P ∧ Proved E P ∧ Realises f a E P)
  ∧ (∀ E P, Accepted E P → CatalogueWellFormed (catalogue E))
  ∧ (∀ K, CatalogueWellFormed K → ∃ H h, Hardware K H ∧ FairRuns K H h)
  ∧ (∀ a E P, Denotes a E → Accepted E P → ∀ H, Hardware (catalogue E) H → ∃ s, AdmissibleStart E H s)
  ∧ (∀ a E P, Denotes a E → Accepted E P → Proved E P → ∀ H s h, Hardware (catalogue E) H →
        AdmissibleStart E H s → FairRuns (catalogue E) H h → ∃ ρ, Runs E P H ρ ∧ start ρ = s ∧ hw ρ = h)
  ∧ (∀ E P, Accepted E P → Proved E P → I.Determined E P ∧ I.Progress E P)
  ∧ (∃ a E k H ρ, Denotes a E ∧ Accepted E ∅ ∧ Hardware (catalogue E) H ∧ Runs E ∅ H ρ ∧
        EndsWith ρ (violated k))                          -- a check really fails
  ∧ (∃ a E k, Denotes a E ∧ Executable E k ∧ Accepted E {k} ∧ Proved E {k})
                                                          -- a proof really removes a check

def Refines (E P H ρ ι) : Prop :=
    Sim E P ρ ι                                           -- §3.6: same effects, same order
  ∧ (∀ t : Cut ρ, GoalLegs E P H ρ t)                     -- the guarantees of every cut
  ∧ (FairRuns (catalogue E) H (hw ρ) →                    -- §3.7
       (∀ x, ¬ Hangs E P ρ ι x) ∧ ClassProgress (progressClass E) ρ ι)
  ∧ WithinBounds E P ρ                                    -- stack, memory, cost, time

def NI : Prop :=
  ∀ E P H₁ H₂ ρ₁ s₂, Accepted E P → Proved E P → Hardware (catalogue E) H₁ → Hardware (catalogue E) H₂ →
    Runs E P H₁ ρ₁ → SameLowEnvironment E H₁ H₂ → AdmissibleStart E H₂ s₂ → LowEqual E (start ρ₁) s₂ →
      (∃ ρ₂, Runs E P H₂ ρ₂ ∧ start ρ₂ = s₂ ∧ SamePolicy E ρ₁ ρ₂)
    ∧ ∀ ρ₂, Runs E P H₂ ρ₂ → start ρ₂ = s₂ → SamePolicy E ρ₁ ρ₂ →
        LowEquivalent E (LowObservation E ρ₁) (LowObservation E ρ₂)

def NINonEmpty : Prop :=
    (∃ E P H₁ H₂ ρ₁ ρ₂, Accepted E P ∧ Proved E P ∧ Hardware (catalogue E) H₁ ∧ Hardware (catalogue E) H₂ ∧
        Runs E P H₁ ρ₁ ∧ Runs E P H₂ ρ₂ ∧ SameLowEnvironment E H₁ H₂ ∧ AdmissibleStart E H₂ (start ρ₂) ∧
        LowEqual E (start ρ₁) (start ρ₂) ∧ SamePolicy E ρ₁ ρ₂ ∧
        HighAnswersDiffer E ρ₁ ρ₂)                        -- the same high question, different answers
  ∧ (∃ E H₁ H₂ ρ₁ ρ₂, LocalWithoutFlow E ∧ ¬ Accepted E ∅ ∧
        Hardware (catalogue E) H₁ ∧ Hardware (catalogue E) H₂ ∧ Runs E ∅ H₁ ρ₁ ∧ Runs E ∅ H₂ ρ₂ ∧
        AdmissibleStart E H₁ (start ρ₁) ∧ AdmissibleStart E H₂ (start ρ₂) ∧ SameLowEnvironment E H₁ H₂ ∧
        LowEqual E (start ρ₁) (start ρ₂) ∧ SamePolicy E ρ₁ ρ₂ ∧
        ¬ LowEquivalent E (LowObservation E ρ₁) (LowObservation E ρ₂))
                                                          -- a leaking program exists and is refused
```

**2.1 What the names mean.** `#print axioms` of `gabbro_goal`, `gabbro_ni` and `gabbro_safety` is exactly `propext`, `Classical.choice`,
`Quot.sound`. Every name above is ONE pinned concrete definition, never a parameter: the statement of M12 is over
these constants, and the guard of §6 checks the types of the three theorems against this text and pins every definition
it depends on down to the approved foundations (a wrapper with an unchanged hash over a changed helper fails).
Bindings that are part of the definitions:
- Text: `a` is raw text. An independent, source-spanned parse relation accounts for EVERY semantic token of `a`
  (a parser that reads `print 1; print 2` as `print 1` violates it); the reference parser and the deployed parser
  are proved to agree with it. `WellFormedText` is independently ELABORABLE text — grammar and typing as Lean
  predicates, defined without `Denotes`, acceptance or any parser — so a total `Denotes` into the
  intrinsically typed unit is meaningful; printing and parsing round-trip modulo an explicitly defined trivia and
  canonicalisation relation. `Form` is
  derived from the actual constructors of the reference AST (surface constructors only; core-only constructors
  carry an origin proof instead, §6.5). `Realises f a E` ties ONE occurrence of the
  constructor in `a` to its corresponding ideal and implementation transitions in one admissible matched run (for
  a declaration form: its effect on the unit).
- Catalogue: `CatalogueWellFormed K` is an approved row selection whose composition is valid; `Accepted E P →
  CatalogueWellFormed (catalogue E)` follows from `Local`. `Hardware K H` says the environment `H` behaves as the
  rows say on the OUTSIDE side of the interaction, mandatory answers included; permitted non-answers are explicit
  in the rows. `hw ρ` is the run's exogenous opportunity schedule (core steps, interrupt and delivery opportunities, and
  crash points with their recovery continuation under the persistence envelope of B22)
  together with the total reactive outside policy; request-specific replies are separate events of the run, and an
  offered delivery is recorded even when the implementation fails to consume it, so a failure never makes a run
  inadmissible or unfair. `FairRuns K H` are the schedules and policies that are fair in the rows' sense — over
  hardware alone, independently of any program and of refinement success; the seventh conjunct proves that every
  such history lifts to a run from every admissible start of every accepted program denoted by raw text.
- Starts: `AdmissibleStart E H s` are the catalogue-conformant starts (every legal boot input, start assignment and
  initial outside state the rows allow), defined independently of loader success; every run starts at one. For
  EVERY admissible start a run exists and every admissible fair history lifts to a run from it, so a loader that
  drops a legal input is caught; a loader failure at an admissible start is in scope.
- Runs: `Runs E P H` are exactly the maximal runs of the composition from the real loader and `start` under
  row-conformant outside behaviour, including finite stuck or failing runs, and are defined for every elaborated
  unit independently of acceptance; `Cut` covers every finite prefix, also one that issues an invalid request,
  violates authority, gets stuck or prevents a legal reply — an implementation failure stays in scope.
  `Cut ρ` contains every state of the run; `hw ρ` is its hardware projection.
- `GoalLegs E P` is defined and proved in `core/` as the core-native form of the frozen model's whole guarantee,
  not a list of leg names, and depends on `P`: the legs that do not rest on a clause (race freedom, ownership,
  cycle freedom by lock rank, authority, time, call logs) hold for every `P`; a contract or invariant leg holds for
  the clauses in `P` and, for a checked clause, on every cut before the run ends with its `violated`; the
  deadlock leg holds when the deadlock clause is in `P`. The transport package `transport/` (M11) proves that
  `GoalLegs E (all E)` preserves the frozen guarantee, where the frozen user duty (b) becomes `Proved E (all E)`.
  That proof starts from the FULL premises of the frozen `GabbroZiel`: every retained case (checker, oracle, budget,
  a `Laufzeit` with a partial start assignment, every `lebt0`, every order assignment of `SchwachX`, the address
  layout) is embedded into an accepted text and an actual loader run, its cut is named, and the exact conclusion of
  the frozen model is transported with its nested quantifiers (`spawnSicht`, `SchwachX`, `ZeitAbX`); a budget stop
  of the frozen model transports as a finite prefix. A case a new loader or memory rule cannot represent needs a
  preservation argument or an approved exclusion, listed here (there is none).
- Clauses: the clauses of `E` are the written ones (`requires`, `ensures`, type, module, lock and loop invariants,
  `decreases`) and the generated ones (the guard of every partial operation without an `else`, which states that
  the next `Impl` step is not an error step, and the absence of an internal deadlock). `Executable E k` is a pinned
  decidable predicate: `k` is total, effect-free and terminating, with a cost and stack bound that `Local`
  computes; it reads only state the checking context owns or holds the lock or mask of, its parameters, `old`
  snapshots and outside answer DATA — never current outside state and never an atomic another context can write;
  its evaluation lies inside one unit and adds no visible point; an invariant reads only its declared carriers.
  The deadlock clause is never executable.
- Checks: `Runs E P` checks every clause outside `P` at its places, in program order: `requires` at the call,
  `ensures` at the return, `decreases` at every iteration, a loop invariant at loop entry and at every back edge,
  a type, module or lock invariant at its establishment (construction, unit start, lock initialisation) and before
  every publication point of its carriers (the end of the writer, every release, every release store or
  read-modify-write that can publish a carrier, every unmask that lets a handler read it, every handler return).
  A false check ends the WHOLE program with the terminal outcome `violated k`: the checking context makes no
  visible step after its check, the effects of other contexts up to the halt precede the outcome in `I`, the
  linearisation point is the halt, and nothing follows except the catalogue-defined halt (lent regions stay lent).
  The checker removes no check outside `P` and uses no clause outside `P` to discharge an obligation of the
  language.
- Proofs: `Proved E P` holds when every clause in `P` is true over `I.Runs E P` under the rely of the whole program,
  at exactly the places listed above — a proved clause may rely on the checked ones. The proofs come from the user
  (GabbroProve) or from the deployed checker, which carries `checker_clauses : Proved E (C.proved E)` beside
  `checker_correct` (phase B). The last two conjuncts of `NonEmpty` show that `violated` is a real outcome and that a
  proof really removes a check.
- `NI`: `SamePolicy` means the same total policies for the LOW outside choices (outside choice-givers,
  hardware scheduling, answers to low questions), defined on public history before either run; scheduler
  decisions made by program code and high choices stay inside the compared runs and are never equated by a
  premise. Both equality premises are pinned equalities of PUBLIC PROJECTIONS, never equalities of the whole
  object: `SameLowEnvironment E H₁ H₂` holds exactly when `H₁` and `H₂` satisfy the same catalogue rows and
  have equal low parts (public row parameters, the answers to low questions and the public answer metadata); their
  high parts (answers to high questions, secret device and outside contents) range freely, so two environments
  that differ only in a secret are always compared. `LowEqual E s₁ s₂` is the same equality of the public
  projection of two starts. The domain of comparison starts is defined independently of the existence claim; for
  every admitted run and every such start a comparison run exists (first part of `NI`). `LowObservation` is the low
  trace: EVERY low event of §3.4 with its public metadata — outside questions, answer arrivals, committed device
  accesses with their addresses (a secret bit choosing between two public MMIO addresses is observed), public
  memory and outputs, low termination, the declared time of `timed` blocks, for declared
  constant-time code its control, address and cost observations, and speculative accesses under every predictor
  the speculation envelope allows (B15–B17). The two traces are related by `LowEquivalent`, a pinned relation:
  equal up to each declared release, differing only as that release authorises; the labelled-flow rule of `Local`
  that proves it is named in the registry. The flow rule treats every clause outside `P` as a branch whose outcome
  is observed at the termination label: a clause that reads data above that label must be in `P`. Run-time checks
  are lowered speculation-safe (index masking or a barrier as the speculation envelope requires), and the B17 leg
  covers them.

**2.2 The safety theorem beside it.** The goal implies memory safety, invariant preservation, race freedom and
TOCTOU freedom through the refinement of `I`. As a safety net they are stated AGAIN, directly over the
implementation runs, in a separate theorem (`core/Core/Goal/Safety.lean`):

```lean
theorem gabbro_safety :
    SafetyNonEmpty                                -- each of the four is violated by some run of some unit
  ∧ ∀ a E P, Denotes a E → Accepted E P → Proved E P → ∀ H, Hardware (catalogue E) H → ∀ ρ, Runs E P H ρ →
      MemorySafe E H ρ ∧ InvariantsPreserved E P H ρ ∧ RaceFree E H ρ ∧ ToctouFree E H ρ
```

The four are defined over the state and events of the implementation machine (§3.5), the memory model (M3) and the
outside rule (§4, M10) ONLY — never over `I`, `Sim`, `Refines`, `Accepted` or the error-step marks of `Impl` (a
guard of §6 checks their dependency closure, and a pinned lemma proves that every step violating them is an error
step of `Impl`), so an error in the ideal meaning, in the refinement or in the error marks cannot hide a violation.
They hold on EVERY run, fair or not. They follow from `Local` and `Proved E P`; with `P = ∅` from `Local` alone; a
removed check is justified only by `Proved E P`:
- `MemorySafe`: every memory access is to an allocated, live (current generation), in-extent location through
  a handle the acting context holds with the needed right; no release of a released or foreign object; no
  integer becomes an address.
- `InvariantsPreserved`: every declared invariant (type, lock-protected, module, loop) holds at every cut before a
  `violated` stop of that invariant at which no context is inside a writer of it, at every release and at every
  acquisition of its lock; a writer that stops with `violated` counts as inside the writer at every later cut, and
  its state is never published.
- `RaceFree`: in the run's RC11 graph every two conflicting accesses (same location, one a write, one
  non-atomic) are ordered by happens-before; device registers only under linear device authority.
- `ToctouFree`: every committed outside effect is `ValidAtCommit` under every outside history the selected
  rows admit; no effect is authorised by an earlier answer.

## 3. The definitions

**3.1 Text and meaning.** The language is ONE reference AST: a Lean inductive family in `core/Core/Ast/`,
the single definition of every surface form — the existing forms, every low-level form of
[LOW-LEVEL-SYNTAX-PLAN.md](LOW-LEVEL-SYNTAX-PLAN.md) §4 (execution states and transfers, address spaces, entries,
interrupts and NMIs, cores, devices and DMA, guests, VMs, IOMMU, firmware interfaces, images, timed blocks,
compile-time selection) and async — all on the same level, none in a separate layer. The parser produces it; the
doc comment of each constructor is its reference description; `SYNTAX.md` describes it and never defines a form.
`Elaborates : Ast → Unit → Prop` gives one rule per constructor what a tree means; the meaning of raw text is
`Denotes a E := ∃ ast, Parse a ast ∧ Elaborates ast E`, with `Parse` the source-spanned parse relation of §2.1;
it is functional and the parser is unambiguous. The elaborator is proved sound (`elab_sound`) and complete
(`elab_complete`) against `Elaborates`, and
printing/parsing round-trips in both directions. The core is the intrinsically typed syntax (`Stmt`, `Block`,
`Endblock`, `Expr`), extended by the low-level constructors at the end of the same inductives; it stays the one
definition of the language. A registry records for every constructor of the reference AST its `Denotes` rule,
its `Impl` rule with its error steps, unit decomposition and mover proofs, its compatibility lemma and its
`_satisfiable` lemma; a guard (§6) fails the build for a constructor
missing any of them.

**3.2 Acceptance — decidable, without logic proofs.** `Accepted E P := Local E ∧ NotExecutable E ⊆ P`.
- `Local`: the decidable rules of the language, independent of `P` (types, ownership, lock ranks, units, provenance
  of outside answers, waits only on conditions, a stack bound, a length bound per unit, catalogue rows selected by
  name, the labelled-flow rule; data shared with a handler is accessed by the interrupted context only under the
  mask, and a lock shared between a handler and the context it interrupts is refused). Every bound `Local` computes
  (stack, cost, unit length, `timed` blocks) includes every executable clause checked, its `old` snapshots and its
  `decreases` history; removing a check never increases a bound (a monotonicity lemma). In declared constant-time
  code a clause outside `P` must itself be constant-time.
- `NotExecutable E ⊆ P` is a decidable condition on the selection `P`: a clause that cannot be checked at run time
  must be selected for proof. Its truth, `Proved E P`, is the optional premise of §2.1.
- **Clauses are logic, and logic is optional.** Every guarantee of §2.2 and every clause-free leg of `GoalLegs`
  follows from `Local` and `Proved E P`, with `P = ∅` from `Local` alone; none rests on a clause outside `P`. An
  internal deadlock beyond the lock ranks is a reachable blocked state of `I` — the program's logic — unless the
  deadlock clause is in `P`.
- `Accepted` and `Proved` may use only the syntax, `I` and the catalogue (whitelist); never G, GX, W, the image,
  runs or the error notion. `I` never mentions `Accepted`. The real checker is a separate algorithm that decides
  `Local` exactly: `checker_correct : C.accepts E = true ↔ Local E`, with `checker_clauses` of §2.1 for the clauses
  it proves itself (phase B obligations beside the goal). Because acceptance needs no proof of logic, there is no
  fragment of the language that compiles only with proofs.

**3.3 The catalogue (`Hardware`).** Pinned, reviewed Lean objects in the repository: target-table rows, CPU, MMU,
interrupt delivery, devices, firmware, operating-system interfaces, float hardware, the loader. A program SELECTS
rows by name and never writes one (AGENTS.md §1: the user "chooses named assumptions" = selects rows). A row's
vocabulary is hardware and environment entities only; it never mentions the program's functions or carriers
except through regions granted to it. Satisfiability is proved jointly for the rows a platform uses. Hardware
events in a run come only from rows. Same-address-space foreign code (`extern fn`) does not exist; in-image
bindings are ordinary Gabbro functions.

**3.4 The ideal meaning `I`.** Derived generically from `Impl` (§3.5), defined for every `E` and `P`, independent
of the compiler and the image.
- **Derived, not written per form.** An `I` step is either one whole error-free unit of one context, executed
  indivisibly at its linearisation point, or one catalogue event (hardware or environment: interrupt delivery, a
  translation-cache fill or drop, a reply arrival, a crash point, a hardware delay), unchanged from `Impl`. No form
  has a separate `I` rule; a form contributes its `Impl` rule, its error steps and its unit decomposition. `I` and
  `Impl` therefore cannot disagree about what a form does; they differ exactly in atomicity and in the absence of
  error steps, and that difference is what the refinement (§3.6) and the safety theorem (§2.2) prove. An `I` step
  carries the summed cost and time annotations of its `Impl` steps, so `WithinBounds` and the time observations of
  `NI` have their source in `I`.
- The `Impl` rules (and so `I`) let each thread step exactly as its source says; shared state changes only at
  declared synchronisation points. A unit is a stretch of one context with at most one point visible to other
  contexts or to the outside (an atomic operation another context can read, a wait, an outside question, a device
  access, a durability event); `I` takes the whole unit at that point, its linearisation point. The order of
  source effects (internal effects included) is pinned by the `Impl` rules and preserved by the derivation; where
  mapping a whole unit at one point would reverse a recorded effect against another context's effect, the unit is
  split there. Every unit has PROVED mover obligations (§3.6). A stretch with several visible points, or without
  those obligations, is several units. Handlers and NMIs are cut by the same rule and are movers against the steps
  of the unit they interrupt; their exclusion from a context is proved from the concrete mask, ownership and NMI
  semantics, never assumed from a local mask. Every `Impl` rule names its units and their mover proofs (registry,
  §3.1).
- Asynchronous operations are split at their actual visible events: an outside call inside a lock section is
  acquisition, request, arrival of the reply, continuation and release, each its own transition, with the lock
  held across them. The ARRIVAL of an outside reply is a visible event in global order, matched at the same global
  event in `I`; an arrived but unconsumed reply is part of BOTH states across unit boundaries, and only its
  consumption by the context may wait. An operation with several effects at different times (e.g. `flush`: send interrupts, run
  remote handlers, wait for acknowledgements, release frames) has one `I` transition per effect — it is the
  acceptance case of M7.
  The translation cache of every core is state of `I` and of the implementation (a finite set of cached
  cells; hardware fills a cell from a present table entry and drops any cell at any time, a catalogue row).
  The release of the frames of a revoked mapping is enabled only when no core caches a translation of the
  range; the shootdown (send, handler on every existing core, acknowledgement) is the protocol that makes it
  true (`FlushProtocol`, which names every existing core), never a side effect of the release. No step
  of `I` or of the implementation may clear another core's cache atomically. `protect` (rights narrowing)
  is staged the same way: its first step narrows the table and records a pending narrowing token without
  touching any cache, the completion step (`flush` of the token) is enabled only when no cell of the range is
  wider than the table, and the invariant `TlbRightsCovered` says a cached cell grants more than the table
  only inside a pending narrowing (THEOREM-MAP §219). `map` maps only
  pages with no table entry and no pending release token, and `tlbCovered_reachable` proves that no cached cell of
  such a range exists, so `map` needs no clearing of the range.
- `Impl` (and so `I`) states carry lock owners, the ticket queue and hand-off, so a lock section with several units
  keeps ownership and hand-off, and its protected invariant where the invariant is in `P` or checked (§2.1). A wait
  is enabled exactly when its condition holds. Lock acquisition is strong-fair (carried by the language's
  queue/ticket lock).
- Atomics behave as written: `seq_cst` truly sequentially consistent; `acquire`/`release`/`relaxed` with exactly
  their RC11 outcomes, with `po ∪ rf` acyclic (no load buffering). The compiler preserves it without a change of
  the model: on AArch64 and RISC-V, after every relaxed load or read of a relaxed read-modify-write that is not
  followed by an ordering instruction before the next store, it emits a branch on the loaded register, which
  both architectures order before every store after the branch in program order (AArch64 `dob`, RVWMO preserved
  program order rule 11); the ordering holds across calls and returns, and no later pass folds the branch. On
  x86-64 TSO it is free. For non-atomic loads a lemma shows that in a race-free run every reads-from edge into a
  non-atomic read from another thread is covered by a happens-before path ending in an acquire, which is already
  ordered. The lowering theorem carries it. An ideal run carries ONE execution witness (reads-from, coherence, SC
  order) consistent with RC11, chosen together with the prefix map of §3.6 — neither one current value per location
  nor a freely chosen plausible value per read. Units, their linearisation points and their mover obligations are
  stated over the operational graph machine of M3.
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
- Outcome type pinned to three kinds: a written value or reason exit, a catalogue event, and `violated k` — the
  terminal outcome of the whole program when clause `k` outside `P` is false at its check (§2.1). No budget or
  visibility stop exists in `I`.
- `I.Determined E P`: deterministic up to named choice points (scheduler order at sync points, environment answers,
  explicit choice forms, the reads-from and coherence choices of the RC11 witness); no garbage values (every value
  has provenance from inputs).
- `I.Progress E P`: every non-final state has a step or is blocked, and blocked only at a lock, an `await`, a join,
  an outstanding catalogue question whose enabling condition is false, or a HARDWARE DELAY: a context whose
  opportunity is withheld in the exogenous opportunity schedule of the run (a core that stops advancing with a
  runnable thread and no outstanding question) waits in `I` exactly as long.
- Crash and recovery: units are split at every durability event; the crash state of `I` is the state at the last
  unit boundary together with the persistence envelope's choice over the pending persistable writes (B22).
- Observations: environment questions and answers, device accesses, outputs, stops, and the declared dimensions —
  time inside `timed` blocks, memory where bounded, labelled information flow.

**3.5 The implementation `Impl`.** `Impl` is defined over `core/`'s OWN syntax and events (M3, M4): threads with
every interleaving, the memory model of M3 with true SC for `seq_cst`, no loop budget, real `start`/`child`
statements, waits instead of visibility stops, and the run-time checks of the clauses outside `P`. It is the one
hand-written operational semantics: one rule per constructor, with its ERROR steps explicit — an access without a
live handle holding the needed right, a racy non-atomic access, a release of a released or foreign object, an
effect authorised by an earlier answer, a broken lock discipline, every violation the four properties of §2.2 and
the clause-free legs of `GoalLegs` name. From `Local` and `Proved E P` it is proved that no run takes an error step;
`I` (§3.4) is `Impl` without them and with whole units. The correspondence to the budgeted machine G of the frozen
`grammatik/` (every finite prefix of a run of the retained fragment is a G run for a large enough budget) is proved
in M11 for the retained fragment only. After B6/C9, the emitted image refines `Impl`, and through `Sim` `I`.

**3.6 Refinement `Sim`.** `Sim` is proved by reduction. Mover obligations of every unit: its steps before the
linearisation point are right movers and its steps after it left movers against every step of every other context
and of every handler; the steps after the linearisation point never block and have no visible effect. Then every
`Impl` run without error steps is equivalent to a run that executes whole units — an `I` run. A run that ends inside
a unit (stuck, an unfair hardware delay, a crash, a `violated` check) maps to the ideal run with that unit taken
when its linearisation point has passed and without it otherwise. A new form adds its rule, its error steps, its
unit decomposition and its mover proofs, and the generic reduction proof is adapted wherever the form brings a new
kind of step. The resulting map: for every run ONE ideal run, chosen per run (not per prefix): a state-and-step
simulation for the whole run. A state relation holds at EVERY matched cut (not only at the start); every
implementation transition is either matched by its ideal transition or is a checked stutter case; the map is
monotone along prefixes, covers BOTH runs (no unmatched ideal suffix), and matches termination, blocking and
divergence; it keeps the same logical contexts and the same choice resolutions. Concrete accesses and authority
are checked at the transition that uses them, before any projection erases private implementation steps — this
is what makes an unauthorised write that is undone before output an error. For the image (B6/C9), the proof reconstructs every
erased source effect in the ordered source trace, with its value and legality proved; only private machine steps
with no source effect may disappear. ONE event accounting rule holds for `I`, `Sim` and the image: at every cut the
prefix of ARRIVED answers is equal in both runs (an answer event carries its context instance, outside object and
question instance; the order inside a context is kept across objects), and CONSUMPTION by the context is tracked
separately in both states — an arrived reply is never an implementation-only pending answer. Durability changes
are effects, and a crash is possible at every concrete cut (B22). Visible events (outside
questions, device accesses, outputs, stops, atomics read by others, internal and authority effects) appear in the
same global order as in the run; the map neither invents nor swallows ends, answers or effects. The initial cut of `ι` is the canonical ideal initialisation of `start ρ`: the initial relation preserves the
boot input, the declared start assignment and the initial outside state at the catalogue boundary. Stutter: in every
interval without its ideal step during which its next step stays enabled, a context takes at most the checked
length bound of its unit of its own implementation steps; a blocked context stutters only invisibly.

**3.7 Progress.** State and effect safety (`Sim`, `GoalLegs`, bounds) hold on EVERY run. On an unfair hardware
history, a delay of a context caused by the hardware is the same outside delay in `I` (the ideal run waits too),
so whole-run matching never needs an ideal step the hardware withheld. `Hangs E P ρ ι x` is defined over persistent
obligations: on a run whose hardware history is fair (finite stuck runs included), an open step instance of context `x` whose `I` step stays enabled on a suffix (weak) or is
enabled infinitely often (strong, for lock acquisition) is never discharged — an obligation is discharged only by
taking the step or by a specified exit or cancellation.
The promise is `¬ Hangs` for EVERY context, per-thread. `ClassProgress (progressClass E)` is proved in addition per checked
progress class (`lock_free` constructs also give system-wide progress); it never replaces `¬ Hangs`. Fairness
assumed of the environment is hardware only (cores step, interrupts are delivered): catalogue rows. A kernel's
scheduler is code, never assumed. `WithinBounds` compares the cost, memory and stack determined by the run with the
concrete bounds of `E`; for `timed` blocks §3.4 fixes which time observation `I` shares and where its values come
from (catalogue rows). A numeric time bound holds only under a selected row with a guaranteed maximum
duration; a `timed` block whose deadline the rows allow to be missed (L18 `else late`) is bounded by its declared
`late` path, and that legal run satisfies `WithinBounds` through it, never violates it.

**3.8 Noninterference.** `NI` of §2: for every admitted run, every environment with the same public projection
(§2.1; its high parts free) and every low-equal start, a comparison run under the
same total public-history policies for the low outside choices exists, and every such run has a low trace related
by `LowEquivalent` (§2.1: equal up to each declared release); scheduler decisions of program code and high choices stay
inside the runs.

## 4. Inside and outside — how TOCTOU is excluded without being named

- **Inside Gabbro** every state and every interference is known. Every condition an effect relies on — written
  clause or generated guard — is proved under the rely of the whole program or checked at run time at its place
  (§2.1); a clause over current outside state is never executable, only answer data may be checked. A stale
  decision that violates no
  written clause, no generated guard, no internal effect rule and no authority rule is logic.
- **Outside Gabbro** (operating system, file system, devices, firmware, guests, VMs, guest memory,
  hardware-changed state): knowledge is valid only at the moment of the answer; the rely for the outside is
  arbitrary change, except a stability a catalogue row states.
- Every outside answer carries the outside object and its generation. Outside provenance flows transitively
  through data, control, aliases, derived handles and object generations. An old answer is historical data: it
  never proves current authority, identity or a precondition, also not after being stored. Every current
  identity, right, generation and precondition an effect uses holds at its COMMIT, across every object it
  touches: established in the same catalogue event through its own handle, or by a pinned row's stability. For an
  asynchronous outside operation this holds at the effect's commit, not at the request: what was checked when the
  request left is established again atomically at commit or proved stable through commit under the arbitrary-change
  rely. A
  copied snapshot may supply historical data, never currency. An effect whose authorisation (on any object)
  rests on an earlier answer is refused. An atomically revalidated
  operation stays writable even when its choice depended on an earlier answer.
- Catalogue interfaces are admitted only if every query goes through a handle the program owns and every
  precondition is checked in the same question (handle-based, atomic, failure channel); name resolution only in
  operations that return a handle. `access`→`open`, double fetch of guest memory and "check, act later" on outside
  state are not writable.
- Stability and footprint rows for devices hold only under a typestate the language tracks (linear device
  authority, `lend`/`take back`); DMA addresses and lengths are capabilities of lent regions, never integers.
  Hardware-held copies of inside state (TLB, caches) are invalidated by the language's own protocols before reuse.

## 5. What the model never contains

`core/` is built without these; they exist only in the frozen `grammatik/`: `D.Annahme`, `AnnahmeEintrag`/`Profil` as program text, `Hardware.fortschritt`, `Hardware.sichtbarkeit`,
`HaltArt.budget`, `flagge` as a stop (it becomes a wait with a named condition), `nieZurueck` as a stop (a catalogue row with an
explicit catalogue-bound wait state or a written exit), the `passes`
budget in the implementation, the spawn over-approximation of `FadenMaschine`, `forever … progress a`,
`retries … a`, program-written environment contracts, `extern fn` in the same address space, and the premises
`GutO`, `AxVertragO`, `AxVertragOSw`, `ForeignPflicht`, `CallSitePflicht`, `PostDeckt`, `ProviderTreueG`,
`RegLokal`, `ImBereichO`, `Laufzeit` (in `core/` they are catalogue rows or proofs). Unbounded recursion without a
computed stack bound and allocation without a failure channel are refused.

## 6. Build guards

Lean modules in `core/Core/Guards/`, part of the package root, that fail the build of `core/` — strict from its
first semantic commit (M0; the scaffolding commit before it holds only the shape), with NO allow-list and no
ratchet:
1. `core/` depends only on Mathlib and its own modules (its lakefile requires nothing else; it never imports
   `grammatik/`, `stage0/` or `programmlogik/`); every module is reached from `Core.lean`; every file has fewer
   than 500 lines.
2. `Accepted` and `Proved` whitelist (syntax, `I`, catalogue) and the reverse guard (`I` does not mention `Accepted`).
3. Hash pins: the shape (`Frame`, `NonEmpty`, `Refines`, `NI`, `NINonEmpty`, `GabbroGoalForm`, `GabbroNIForm`, `Safety`,
   `SafetyNonEmpty`, `GabbroSafetyForm`) and the four safety properties of §2.2 with their closure free
   of `I`, `Sim`, `Refines` and `Accepted`, `Impl` with its error steps and unit decompositions, the generic
   derivation of `I` and its outcome type with `violated`, `Proved`, the run-time checks of clauses outside `P`,
   `Denotes`, `Parse`, `Sim`, `Hangs`, `LowEquivalent`, every catalogue row.
4. The closing guard (from M12): one argument-free `R₀ : Frame` with every field bound to its approved concrete
   constant; the exported `theorem gabbro_goal : GabbroGoalForm R₀` and `theorem gabbro_ni : GabbroNIForm R₀`; the guard checks their
   elaborated types, each field binding of `R₀`, their transitive semantic dependencies down to explicit trusted
   roots, and the axiom set (`propext`, `Classical.choice`, `Quot.sound`). It also checks that `Accepted` of
   `R₀` unfolds to `Local E ∧ NotExecutable E ⊆ P` of §3.2 with the outside rule of §4 inside `Local`, `Proved` to the clause semantics of §2.1, and
   that the public projections of §2.1 and the releases of `LowEquivalent` are the pinned label constants; beside
   the goal, `gabbro_ni` proves NI non-degenerate (`NINonEmpty`: an accepted program, an admitted run of it, a second environment and a start
   that jointly satisfy the whole comparison premise of `NI`, and in the two runs the same high question receives
   different high answers; and a program refused only by the flow rule whose two runs differ in their low traces).
5. The registry of §3.1, indexed by each actual constructor of the reference AST and of the core syntax, with
   typed proofs (not names): each SURFACE constructor carries its `Parse` and `Elaborates` proofs and a source
   occurrence as `Realises` evidence; each CORE-ONLY constructor (e.g. a continuation node created when an
   `.await` resumes) carries a checked elaboration-origin or runtime-origin proof instead; both carry their `Impl`
   rule with error steps, units and mover proofs, their preservation lemma and their joint
   satisfiability (`_satisfiable`). A constructor without its complete entry fails the build — so a constructor enters `core/`
   only together with all of it.
6. No `_ =>` in `Impl`, the derivation of `I`, the rules and the fundamental proofs; no hardware or stop kind outside the catalogue and `violated`.
7. No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `_zeuge`, `decide +kernel`, no witness modules.
8. Fast builds: `core/` is elaborated under `maxHeartbeats` 100 000 (half of Lean's default,
   set in its lakefile); a source scan fails the build on any `set_option maxHeartbeats`,
   `synthInstance.maxHeartbeats` or `maxRecDepth`, on `decide` over anything but small finite goals, on bare `simp`
   in a terminal position where `simp only` would do, and on unbounded `aesop`. Proofs go by structure (`induction`,
   `cases`, named lemmas, `simp only [...]`, `omega` on small goals), never by evaluating programs, strings or
   large terms. Budget, measured from the build log by the lead's acceptance: every declaration under 2 s, every
   module under 30 s, a full build of `core/` under 15 min with 12 threads; a slower module is a finding and is
   fixed before more is built on it.

The enforceable promise: **a new constructor keeps the build red until its complete rules, its jointly
satisfiable premises, the generic preservation of the pinned guarantees and the approved semantic diff exist.**
A wrong but consistent `Impl`-rule or `Denotes`-rule is caught only by the pin and review — the
review of a new language design stays part of the trusted base.

## 7. Trusted base and honest limits

Trusted: the rules of `Impl` with their error steps and unit decompositions, the generic derivation of `I`, and
`Denotes` (together the language's promise), the catalogue rows, the Lean kernel;
until B6/C9 the bytes. The promise of §1 covers every effect the pinned semantics records (internal state
changes and authority effects included); physical dimensions outside it stay invisible (undeclared side
channels, speculation beyond its envelope). `Local` is decidable and the real checker decides it exactly
(`checker_correct`); `Proved` is undecidable, and the proofs of it are optional: a clause without proof is checked
at run time, at a cost the proof removes.

## 8. Building `core/` — the plan

The model is built FRESH in the package `core/`, not by migrating `grammatik/`. Rules:
- `grammatik/` is frozen: no new features; only repairs that keep the `master` gate green. Its `gabbro_ziel` stays
  green and is the interim promise until M12. Deliveries for `grammatik/` are
  not merged; what they contain is ported.
- Porting, never importing: a piece of `grammatik/` (or of an unmerged branch) enters `core/` as a copy rewritten
  onto `core/`'s definitions, with its statement reviewed (AGENTS.md §7). The ONLY place that sees both packages is
  the transport package of M11.
- `core/` is green at every commit: the guards of §6 hold from the first semantic commit (M0), so a constructor enters only with
  its complete registry entry, and no step leaves a red build behind.
- Stage 0 and GabbroV stay on `grammatik/` until M12 and then move onto `core/` (PLAN-COMPILER-READY, phase B).
- Each step is merged on its own after a green build of `core/`; sizes are new Lean lines (ranges); no other plan
  text restates them.

| Step | Done when | Depends on | New lines |
|---|---|---|---|
| **M0 Package and guards** | the package and `Core/Goal/Form.lean` as scaffolding (done); guards 1–3 and 5–8 of §6 are Lean modules of the package root before any semantic commit enters (until then nothing but the shape enters), and the commit that activates them checks every module of `core/` under all of them, so nothing enters the accepted baseline unguarded; guard 4 is activated at M12 | — | 2 000–5 000 |
| **M1 Text** | constructor-independent foundations: raw text, tokens with source spans and trivia, the FRAMEWORK of the parse relation `Parse` and of `WellFormedText` (each constructor adds its rule when it enters), the canonicalisation relation of the round trip, the registry type of §3.1, and the INVENTORY as data with source reference and owning step: today's forms, every low-level form (LOW-LEVEL-SYNTAX-PLAN §4), async, the M6F forms, the PLAN §0 forms (substring, bounded `while`, effect groups, tuples), aggregate passing and in-place construction (PLAN P1), the clause forms of B11 and the persistence forms of B22 | M0 | 5 000–12 000 |
| **M2 Catalogue** | `Hardware` of §3.3 with rows for x86-64, AArch64 and RISC-V 64 (ported from the S2 branch `agent/s2-catalogue`); catalogue-conformant starts `AdmissibleStart`; hardware histories `hw` with `FairRuns`, independent of programs; joint satisfiability per platform; folded in: A1 foreign software as rows, A2 register answers, A3 float hardware, A4 address ranges and core plan, A6 C interop (only outside the address space, as rows — never `extern fn` or a program-written assumption, §3.3 and §5), the persistence envelope of B22 | M0 | 16 000–42 000 |
| **M3 Memory model** | RC11 with truly SC `seq_cst`, `po ∪ rf` acyclic, DRF-SC, the operational graph machine (sound and complete), the sink and append lemmas, ported from `grammatik/Grammatik/Speichermodell/RC11/` and the branch `agent/s5b-w`; an event type that the machines of M4 and `I` both produce | M0 | 15 000–40 000 |
| **M4 Machines and `I`** | constructor-independent foundations of the implementation machine and of `I` (§3.4, §3.5): states, contexts, events over M3, units at proved linearisation points with their mover obligations, the generic derivation of `I` from `Impl` (whole error-free units), the error steps of `Impl` and the run-time clause checks with `violated`, lock owners with queue and hand-off, the delay rule, authority and lifetime, the pinned outcome type, `I.Determined`, `I.Progress`; the state contains the low-level concepts from the start (per-core state, privilege, active space, masks, interrupt and NMI preemption, devices, DMA and guests as outside with typestates, catalogue events); statements such as `start`/`child` become real when their constructors enter in M6 | M2, M3 | 26 000–65 000 |
| **M10 Outside rule** | the foundation of §4: transitive outside provenance, validity at commit, the catalogue admission rule, device typestates | M2, M4 | 4 000–10 000 |
| **M5 Acceptance** | `Accepted E P := Local E ∧ NotExecutable E ⊆ P` (decidable, §3.2), `Executable`, the clauses of §2.1 (written ones and the generated ones: the pinned table of partial operations, the deadlock clause), their check places and `violated`, `Proved` over `I`, the bounds with every check included and their monotonicity, the whitelist guard | M4, M10 | 4 000–10 000 |
| **M6 Existing forms** | every form of the existing language, the PLAN §0 forms (substring, bounded `while`, effect groups, tuples) and P1 (aggregates by value, in-place construction), each constructor in ONE guarded commit with its complete registry entry of §6.5 (surface constructors: `Parse`, `Elaborates` and `Realises`; core-only constructors: a checked origin proof; both: `Local`, the `Impl` rule with its error steps, unit decomposition and mover proofs, preservation and `_satisfiable`); `Denotes`, `elab_sound`, `elab_complete`, both round trips | M1, M4, M5, M10 | 30 000–80 000 |
| **M6F Further forms** | the same for async (`async fn`, `.await`, `join`, executor; PLAN S8) with complete registry entries (M8 proves their progress after M7 closes), statically checked internal state (PLAN S9), scope regions (PLAN S10), plain payloads of `publish`/`awaits` (B12), invariants inside a running writer (B14), isolation in `I`'s authority (B18) | M6 | 44 000–118 000 |
| **M6L Low-level forms** | the same for every low-level form of LOW-LEVEL-SYNTAX-PLAN §4 (rows L0–L18 of PLAN-COMPILER-READY) — outside-interface forms (firmware, OS and device services) select pinned catalogue rows by name, and the selected row supplies the service contract; a program never writes one; done also requires the cross-constructor theorems of the L rows — isolation, TLB shootdown, DMA through the IOMMU and through `dma` values with quarantine, the linking theorem for modules loaded at run time, the boot hand-off chain from 16 bit; for timed low-level forms (L18) M6L delivers the time semantics and its local preservation, and their numeric upper bounds close in M9 with B19 | M6 | 245 000–620 000 |
| **M7 Refinement** | `Sim` of §3.6 for every run, proved as the generic reduction theorem; STARTS on M4 from the S7 prototype (`grammatik/Grammatik/Zielsatz/Ideal/Prototyp/`, ported) and grows with every form; CLOSES only with the cases of M6F and M6L (the acceptance case `flush`; linearisability of lock-free structures, B20) and the missing legs (B10); `Sim` covers crash points and the recovery continuation generically from M4 on, and M9 re-closes `Sim` for the persistence forms of B22 | starts M4; closes M6, M6F, M6L | 48 000–125 000 |
| **M7S Safety theorems** | the four properties of §2.2 defined over the implementation machine, M3 and M10 (defined on M4/M10, before the forms enter), their refutability `SafetyNonEmpty`, and the generic proof of each from the per-form obligations; every M6/M6F/M6L constructor discharges them with its registry entry; `gabbro_safety` is stated in M12 | M4, M5, M10; closes with M7 | 8 000–20 000 |
| **M9 Observations and NI** | `WithinBounds`: hold bounds and cost and time first (B8), then stack (B9), memory (B21), real time (B19, including the numeric upper bounds of the L18 forms); `gabbro_ni` of §2 with `NINonEmpty` and information flow (B15), constant time (B16), speculation safety (B17); crash consistency over the persistence envelope with the B22 forms and their registry entries | M7 | 69 000–178 000 |
| **M8 Progress** | §3.7 per context and per class under hardware-only fairness; liveness with spawned threads (B7, model side); waiting bounds and starvation freedom (B13) on M9's hold bounds | M7, M9 (B8 part) | 24 000–63 000 |
| **M9P Probability** | random sources as rows with their draw laws; the B11 clause forms with their registry entries; a CAUSAL, measure-preserving lifting under every admitted scheduler and non-random policy; from it the B11 guarantees (model side) | M9 | 30 000–80 000 |
| **M11 Transport** | `GoalLegs` is defined and proved in `core/`; the package `transport/` imports `grammatik/` and `core/` and proves that `GoalLegs E (all E)` preserves the frozen model's whole guarantee from the full premises of the frozen `GabbroZiel` (§2.1, the user duty (b) as `Proved E (all E)`), including the budgeted-G prefix correspondence for the retained fragment (§3.5); an excluded case only with approval | M6, M6F, M6L, M7, M8, M9, M9P, M10 | 6 000–20 000 |
| **M12 Closing** | the model is closed: `R₀`, `gabbro_goal : GabbroGoalForm R₀` and `gabbro_ni : GabbroNIForm R₀` over the concrete constants; non-degeneracy of every premise bundle (C11); `gabbro_safety : GabbroSafetyForm R₀ S₀` (§2.2); the closing guard of §6 active; zero open registry entries. `grammatik/` and `transport/` stay until Stage 0, the bridge and the guardians have switched to `core/` (PLAN-COMPILER-READY phase B); then both are removed in one green cutover and the header of `Spec.lean` gives way to this file's §2 | M11 | 4 000–11 000 |
| **Total** | | | **579 000–1 497 000** new (without the low-level forms 334 000–877 000; M6L 245 000–620 000) |

**Image gate** (PLAN-COMPILER-READY B6 in phase B, C9 in phase C; outside this plan): it lifts the WHOLE promise
to images — an image run for every catalogue-conformant start, the lift of every admissible fair hardware history,
`Refines` on EVERY image run (fair or not), and `NI` with comparison-run existence; state reachability alone
does not pass it.

Critical path: M3 → M4 → M10 → M5 → M6 → M6L → M7 (close, with M7S) → M9 → M8 → M11 → M12. M1, M2 and M3 start at once;
M7 starts on M4 and grows with every form; M6F and M6L run form by form beside M7–M9. Riskiest step: M7, the refinement to `I`; its prototype exists. Scope: every
model item of [PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) is inside a step above (the L rows, S8–S10, A1–A4, A6,
B7–B22, C11); Stage 0, GabbroV and the compiler and kernel are not — they are rebuilt on `core/` and get easier
through it: Stage 0 parses into the reference AST and its input's meaning is `Denotes` with `elab_sound`;
GabbroV generates its duties from the one AST and the registry; the image theorem proves `Refines` for the image.
