# Plan: the trusted base, the model machine and the bridges

This plan holds the architecture of everything a reader must trust and the order in which it is built. The
language and its syntax are not touched until it is done. `PERFECT-MODEL.md` §7 states the honest limits.

## 1. Architecture

```
 Surface syntax  = the domain of the translation (derived from it, no separate grammar text)
        │ translate (one clause per form, counted base text)
        ▼
 Program of the model machine (Trusted/Model) ──── accepts (Trusted/Model/Accepts, a Prop)
        │ every run
        ├──────────── bridge A (proved once) ───▶ Base A: operational reference machine
        │                                          (Machine, Properties, Properties2, Textbook,
        │                                           Simulation, Realization)
        └──────────── bridge B (proved once) ───▶ Base B: axiomatic machine (Axiomatic/: event graph)
                       shared by A and B: Trusted/Event.lean only; Mathlib/Init only
```

- **Everything a reader must trust lies in `core/Core/Trusted/`**: the two base machines, the shared event type, the
  model machine, its acceptance and the translation. Proofs live only in `core/Core/Trusted/Proofs/`. Nothing in
  the counted text imports anything outside `Trusted` except Mathlib/Init.
- **Two base machines, written independently.** A is a state machine whose steps carry per-step guarantees
  (`Ref.Realization`). B is an event graph with program order and synchronisation; every guarantee is a statement
  over that graph. Neither imports the other. Both bridges must hold, so a mistake in only one base is caught
  without a proof that A and B agree.
- **One fixed model machine** for all Gabbro programs (`Trusted/Model/`), written new and standalone. It is the
  functional meaning of every program: the compiler is proved against it, so it is counted base text, not a proof.
  Unsafe behaviour there is only a stopping error step, so every run of every program keeps the guarantees; the
  checker's duty is progress (an accepted program makes no error step and is never stuck before it terminates).
- **The surface syntax is derived from the translation.** The type of surface programs is the domain of
  `translate`, one clause per form; a form without a translation clause does not exist, and `SYNTAX.md` is
  generated from that domain. The meaning of a form is its translation, read in the base; no guarantee needs a
  proof per form, and parser and printer are proved against this domain outside the base.
- **Two bridges**, each proved once: every run of the model machine is a run of A (`Realization`: `simulates`,
  `stepsGuaranteed`, `progress`, `NonVacuous`, `Correct`) and, read as events, a consistent execution of B.
- **After they are finished, base, model machine, translation and bridges are pinned by hash and stay unchanged.**
  A change is red until a deliberate re-pin.
- **The model contains no runnable code** (no `main`, `IO`, `#eval`, `partial`, `unsafe`, `extern`, compiled
  table). Acceptance is a proposition with a proved decidability theorem; the runnable checker, parser and compiler
  live outside the model and are proved against it.

## 2. Rules of the base

- Location `core/Core/Trusted/` (definitions, statements, doc comments); proofs only in `core/Core/Trusted/Proofs/`.
  It imports nothing but itself and Mathlib/Init; the guard's `trustedBaseModules` lists every counted module,
  the model machine, acceptance and translation included.
- Size: up to 10 000 lines without proofs, readable by hand, a doc comment for every declaration (at most 40
  lines), no tactics, `decide`, meta definitions or computed tables in base files.
- **Axioms are ZFC only:** no `axiom` declaration; `#print axioms` shows `propext`, `Classical.choice`,
  `Quot.sound`. The guarantees of B are definitions over natural numbers, finite lists and relations.
- **Not vacuous:** every guarantee of A and B is refutable (a run violating exactly it), one non-trivial run
  satisfies all, and every premise bundle has a proved `_erfuellbar`/`NonVacuous` lemma.
- **Statements are about the path taken.** A run guarantee is stated over the reference run that the events of
  exactly that run emit (`ReachesBy`, `emitted`), never over "some run reaching the same state".
- **No free acceptance.** `accepts` of the instance is the base's `Accepted`, not a field chosen by the instance.

## 3. Guarantees of A and B

Every leg of the goal is one guarantee of A and one of B. A leg missing on one side is open work, not an accepted
difference.

| Leg | A (`stepGuarantees` / `RunGuarantees`) | B (`Consistent`) |
|---|---|---|
| spatial and temporal memory safety | `memorySafe` | `spatial`, `temporal` |
| disjoint allocations | `memorySafe` (its `alloc` clause: no overlap with a live cell) | `disjoint` |
| race freedom | `raceFree` | `raceFree` |
| no stale check (TOCTOU) | `toctouFree` | `current` |
| no leak | `leakFree` | `noLeak` |
| confinement | `confinement` | `confined` |
| rights only shrink | `rightsOnlyShrink` | `rightsShrink` |
| lock discipline | `lockDiscipline` | `lockDiscipline` |
| answer provenance | `askProvenance` | `askProvenance` |
| device phases | `devicePhase` | `devicePhase` |
| only active contexts act | `activeOnly` | `activeOnly` |
| crash consistency | `crashConsistent` | `crashConsistent` |
| constant time | `constTime` | `constTime` |
| barriers complete | `barrierComplete` | `barrierComplete` |
| jumps declared | `jumpDeclared` | `jumpDeclared` |
| no downward flow | `noDownFlow` | `noDownFlow` |
| cryptographic hygiene | `cryptoHygienic` | `cryptoHygiene` |
| erasure | `erasure` | `erasure` |
| take-back order | `erasureOrder` | `takeBackOrder` |
| budgets | `budgetsMet` | `budgetsMet` |
| noninterference, time isolation (relational) | open | `Relational` |

## 4. Work, in order

Each step is done when the named theorems build on `dev`, `#print axioms` of each shows only the three standard
axioms, and the guard (layout, standalone imports, pins) is green.

1. **Base A.** Done: statements, `Simulation`, `Realization`, all proofs out of the base files
   (`TextbookProofs`, `SimulationProofs`, `RealizationProofs`), one `…_refutable` and `…_independent` per guarantee
   (`Proofs/Ref/Refutable/`, each independence run also race-free and within budget), `Correct` over the path
   taken (`simulates_allStepsBy`), race freedom and budgets inside `RunGuarantees`, a clean start, a final-state
   notion that makes no step and progress without stuck states in `Realization`, a doc comment on every
   declaration. Open: the relational forms of noninterference, erasure and time isolation; independence theorems
   for `RaceFree` and `BudgetsMet` themselves; object reuse — `alloc` does not clear the words of the new cell, so a
   read of a fresh cell may see the previous owner's data; either `alloc` zeroes its extent or `memorySafeAt`
   forbids reading a word not written since the allocation.
2. **Base B.** Done: `Vocabulary` (32 event kinds), `Execution`, `Memory`, `Control`, `Flow`, `Relational`,
   `Consistent`, `NonVacuous`, `OfEvents`, the proofs `guaranteesIndependent`, `everyEventOccurs`, `nonVacuousB`,
   and a value-based nonce guarantee (a crypto event carries the nonce value; no two operations with a key at the
   same base use the same value). Open: the same object-reuse question as in A.
3. **Model machine, new, in `Trusted/Model/`.** Done: programs (`Program`: instructions, barrier groups, start
   domain, budgets, comparison duration, persistence), the control of each context (`State`), one operation per
   constructor of `Ref.Step` (`Op`, `OpStep`), and the step relation `MStep` (`Step`): an operation's reference
   step happens exactly when `stepGuarantees` holds, otherwise it is an error step that stops the machine; an
   empty handle or message register and running past the last instruction are errors too; join, take and a held
   lock wait; a crash is a step of the outside only for a program in a persistence domain. Proved for every
   program (`Proofs/Model/Bridge`): `model_simulates`, `model_steps`, `model_startClean`, `model_finalStops`,
   and `realizationWith`. Acceptance (`Check`, `Accept`): the answers of the outside are the program's input
   stream, and a program is accepted when its run, executed within a fuel bound, keeps every rule — exactly one
   context can act in every state, no instruction fails, every reference step passes the decided guarantees
   (`guardB`, with a `Book` of allocation bases, acquired locks and dirty ranges), and in a persistence domain a
   crash is admitted; `Accepted` is decidable. Proved (`Proofs/Model`): `guardB_sound`, `bookInv_step`,
   `accepted_progress` (no reachable state of an accepted program makes an error step or gets stuck),
   `coreRealization`, `coreRealization_nonVacuous` (three accepted programs emit every constructor, the empty
   program is rejected) and `coreRealization_correct`, on `propext` and `Quot.sound` only. Open: acceptance
   is decided per input stream and for programs in which exactly one context acts at a time; a typed
   acceptance that is independent of the inputs (a theorem `Accepted (p with inputs i) ↔ Accepted (p with
   inputs j)` for the typed fragment) and admits real concurrency is the next extension. Fixed from the design: `Ref` had no arrival step for a barrier (only a group of one could pass)
   and never reset its record of arrivals (a second round needed no arrival); `Step.arrive` and counts of
   arrivals and passes per group and context fix both. Open from the design: outside a persistence domain no crash is a step, which `Spec.lean` must name as an environment assumption;
   a held lock is waited for by repeating `lockAcquire`, so progress is non-stuckness, not freedom from
   starvation.
4. **Bridge A.** Done: `coreRealization` instantiates `Realization` with the model machine, `Accepted` and
   `Sys.Final`; `coreRealization_correct`. The former system machine and its proofs are deleted.
5. **Bridge B.** Bases A and B were written independently and differ in corners; each difference is decided
   by the stronger variant in both before the bridge is proved:
   (a) barriers: rounds in B as in A (an arrival event, a round in arrival and pass, a synchronisation from the
   arrivals of a round to its passes); (b) questions: a question id is asked once (A refuses a repeated ask, B
   states it), so the synchronisation from an ask to the answers of its id cannot form a cycle; (c) a context
   ended by `stopCore` synchronises with a join of it, like `endCtx`; (d) handing a handle to another context
   has no synchronisation in B, so acceptance admits grants to the acting context only until a grant carries
   one; (e) crashes: A also requires every write to be persisted (B's structural rule) and B keeps it, so a
   program in a persistence domain is accepted only where every crash point is clean. Done: (a)–(e).
   Design of the bridge: the reading `readB` turns the reference run that a run emits into an event list —
   one event per step, the generation, owner, nonce value, barrier round and the indices of read-from writes
   computed from the reference state before the step — and `Execution.ofList` with the start domain of each
   context taken from its spawn. Where A and B still differ, acceptance (v1) admits only runs in which they
   agree, each a decided rule beside `guardB`: a lock is acquired only when free; an allocation overlaps no
   earlier allocation (no address reuse); no effect cites an answer; a barrier group has one member; a jump
   goes to a target its own context declared; a domain switch leaves no secret cell (label above zero) of
   the domain; a take-back takes only a public cell; a device phase changes through a usable handle. With
   grants to oneself only, a cell and its handles stay with one context, so B's happens-before is program
   order wherever a guarantee needs it. The proof keeps an invariant from step to step: the reading of the
   run so far is consistent and corresponds to the reference state (cells, handles, locks, nonces, writes
   not yet persisted). A crash is admitted only while context `0` is the only context ever started, because B
   orders a crash after the events of context `0` only. Done: `bridgeB` (`Proofs/Bridge/BridgeB`) — every finite
   run of an accepted program, read by `readB`, is a consistent execution of B with the declared duration and
   budgets, all 22 parts of `Consistent`, on the three standard axioms. Open: lifting the v1 rules (grants to
   other contexts, address reuse, barrier groups of several members, crashes with several contexts) needs B
   synchronisation for each, decided in B first.
6. **Pins and goal chain.** Done: pins on `Realization.Correct`, `BridgeB` and `GabbroGoal` (their closures
   cover A, B, the event type, the model machine, acceptance and the reading); `gabbro_goal`
   (`Proofs/Goal`) = bridge A for the model machine and bridge B, on the three standard axioms. Open:
   `gabbro_ni` needs the relational legs of §3 first; the named assumptions of the new goal (hardware rows,
   the outside of a persistence domain, the input stream) go into one `Spec` header, and `AGENTS.md` §3/§11
   name the new goal files once `gabbro_ni` stands.
7. Only then: language and syntax work (renaming, surface forms, `SYNTAX.md` generated from the translation's
   domain), the build guards of `PERFECT-MODEL.md` §6.

**Size estimates (Lean lines, proofs included).** Step 1 rest 1 500–4 000; step 2 rest 200–600; step 3 8 000–25 000
(the critical path: 21 legs, progress, decidability); step 4 1 500–5 000; step 5 3 000–10 000; step 6 500–2 000.
The counted base grows by the model machine, acceptance and translation, estimated 3 000–6 000 lines, and stays
under 10 000.

## 5. Who writes what

The lead writes every design (the model machine, acceptance, translation, new forms, every change of a base
statement). Delegated agents prove fixed statements and mechanical moves; each delivery's statement diff is read
before it is merged. Agents build only their changed modules and importers in one call; the integration build
measures pins and registrations.
