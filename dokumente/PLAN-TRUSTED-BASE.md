# Plan: the trusted base, the model machine and the bridges

This plan holds the architecture of everything a reader must trust and the order in which it is built. The
language and its syntax are not touched until it is done. `PERFECT-MODEL.md` §7 states the honest limits.

## 1. Architecture

```
 Program text ─(translation, pinned, short per form)─▶ Program of the model machine
                                                              │ every run
                           ┌──────────────────────────────────┴───────────────────────────┐
                    bridge A (proved once)                                        bridge B (proved once)
                           ▼                                                               ▼
        Base A: operational reference machine                        Base B: axiomatic machine (event graph)
        (Trusted/Machine, Properties, Properties2,                   (Trusted/Axiomatic: Execution, Hb, axioms)
         Textbook, Simulation, Realization)
                           └──────────────── shared: Trusted/Event.lean, Mathlib/Init only ──┘
```

- **Two base machines, written independently.** A is a state machine whose steps carry per-step guarantees
  (`Ref.Realization`). B is an event graph with program order and synchronisation; every guarantee is a statement
  over that graph. Neither imports the other; they share the access event of `Trusted/Event.lean` and nothing else.
- **One fixed model machine** for all Gabbro programs, independent of surface syntax: the system machine with its
  group rules (`Trusted/Proofs/System`). Unsafe behaviour there is only a stopping error step, so every run of
  every program keeps the guarantees; the checker's duty is progress (an accepted program makes no error step).
- **Two bridges**, each proved once: every run of the model machine is a run of A (`Realization`: `simulates`,
  `stepsGuaranteed`, `progress`, `NonVacuous`, `Correct`) and, read as events, a consistent execution of B.
- **After they are finished, base, model machine and bridges are pinned by hash and stay unchanged.** A change is
  red until a deliberate re-pin.
- **Syntax is only translated into programs of the model machine.** No guarantee needs a proof per syntactic form.
- **The model contains no runnable code** (no `main`, `IO`, `#eval`, `partial`, `unsafe`, `extern`, compiled
  table). Acceptance is a proposition with a proved decidability theorem; the runnable checker, parser and compiler
  live outside the model and are proved against it.

## 2. Rules of the base

- Its location is `core/Core/Trusted/` (definitions, statements, doc comments); proofs live only in
  `core/Core/Trusted/Proofs/`. It imports nothing but itself and Mathlib/Init. Size: up to 10 000 lines without
  proofs, readable by hand, a doc comment for every declaration (at most 40 lines), no tactics, `decide`, meta
  definitions or computed tables in base files.
- **Axioms are ZFC only:** no `axiom` declaration; `#print axioms` shows `propext`, `Classical.choice`,
  `Quot.sound`. The guarantees of B are definitions over natural numbers, finite lists and relations.
- Every guarantee of A and B is refutable (a run violating exactly it) and one non-trivial run satisfies all.

## 3. Work, in order

1. **Base A** — done on `dev`: `Simulation`, `Realization` (statements) and their proofs in `Proofs/Ref`; the
   system-run theorems derive from the generic ones. Open: move the remaining proofs out of `Simulation` and
   `Textbook`; `…_refutable` per guarantee in `Properties`; relational forms of NI, erasure and time isolation.
2. **Base B** — done on `dev` apart from its non-degeneracy proofs: `Vocabulary` (33 event kinds), `Execution`
   (`Hb`, handles, lifetimes, domains), `Memory`, `Control`, `Flow`, `Relational`, `Consistent`, `NonVacuous`
   (statements) and `OfEvents` (an event list read as an execution). Open: `GuaranteesIndependent` and
   `EveryEventOccurs` in `Proofs/Axiomatic`; known gap: a nonce cell rewritten with the same value counts as fresh.
3. **Model machine** — the group rules (`allRules`) are non-empty and refine `Ref`; guarantees proved for memory
   safety, TOCTOU, leaks, flow, confinement and erasure. Open: the device rule must require a device cell (the
   proved gap `allRules_cryptoGuarantee_false`) so that cryptographic hygiene holds; the guarantees for locks, answers,
   devices, activity, crash, constant time, barriers, rights, jumps and take-back order; `progress` for accepted
   programs; `coreRealization` and `coreRealization_nonVacuous`.
4. **Bridge A** — instantiate `Realization` with the model machine; `Realization.Correct` for it.
5. **Bridge B** — events of the model machine are total and injective on memory, authority and outside effects;
   every run is a consistent execution of B.
6. **Pins and goal chain** — hash pins on A, B, the shared event type, the model machine and both bridges;
   `gabbro_goal` and `gabbro_ni` derived from the model machine and the bridges (`Spec.lean` diff for the owner).
7. Only then: language and syntax work (renaming, surface forms), the build guards of `PERFECT-MODEL.md` §6.

## 4. Who writes what

The lead writes every design (base B, the model machine, new forms). Delegated agents prove fixed statements and
mechanical moves; each delivery's statement diff is read before it is merged. Agents build only their changed
modules and importers in one call; the integration build measures pins and registrations.
