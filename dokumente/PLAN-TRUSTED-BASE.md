# Plan: the trusted base and its bridges

This plan holds the architecture of everything a reader must trust for the guarantees of the language and the
order in which it is built. `PERFECT-MODEL.md` §7 states the honest limits.

## 1. Architecture

```
 Machine of the language (the model of core/: Impl, acceptance Local)
        │ refinement (proved in the model)
        ▼
 I: the ideal run, built from Impl by the generic construction of the trusted base
        │ every run of an accepted program, abstracted
        ├──────────── bridge A ───▶ Base A: abstract CPU as a state machine (Ref)
        └──────────── bridge B ───▶ Base B: abstract CPU as an event graph (Axiomatic/)
```

- **The goal theorems stay on the model of `core/`, but not all of their meaning.** The construction of the
  ideal run `I` (whole error-free units at their linearisation points, catalogue events unchanged) is counted
  text of the trusted base, so what "ideal" means is fixed and small; the model supplies only its `Impl` rules and
  unit decomposition. Every safety leg is stated over the abstraction of a run into A and B.
- **A and B catch the errors of the model.** They cover every guarantee — memory, authority, races, stale checks,
  leaks, flows, erasure, keys, time, budgets, crashes, barriers, device protocols, IOMMU authority — with a fixed
  set of generic building blocks: contexts (devices included), cells with handles, accesses with orders and
  fences, hand-over and revocation of handles between contexts, outside channels, domains and time, durability
  and crash, and order obligations (a point is marked, a later event requires it). A new feature of the model
  adds a line to the abstraction, never a constructor to A or B.
- **The machine of the language is the model of `core/`.** It is large (low-level forms, devices, IOMMU,
  hypervisor, async, …) and stays the one definition of what programs do. A and B stay small: nothing
  low-level appears in them as such; a device is a context, an IOMMU mapping a handed-over handle, its removal a
  revocation that must complete before the memory is reused. Whether the mapping is the one the device protocol
  needs is program logic; whether it respects authority is the language's.
- **What A and B catch are errors of the language**: almost every error or non-ideal run the language machine can
  produce has an image in A or B — an access outside a cell, a use after free, a race, a stale check, a leaked
  handle, authority taken from nothing, a downward flow, a secret left behind, a reused nonce, an exceeded budget.
  Because A and B are small, such an image is visible there, and both bridges must hold, so the error cannot
  hide in the size of the language machine.
- **Two base machines, written independently.** A is a state machine whose steps carry per-step guarantees
  (`Ref.Realization`). B is an event graph with program order and synchronisation; every guarantee is a
  statement over that graph. Neither imports the other, so a mistake in only one base is caught.
- **Two bridges**, each proved once over the language machine: every run of an accepted program, abstracted to
  the reference steps it performs, is a run of A (`Realization`: `simulates`, `stepsGuaranteed`, `progress`,
  `NonVacuous`, `Correct`) and, read as events, a consistent execution of B. The abstraction is counted text:
  every effect on memory, authority or the outside maps to a reference step, so no such effect can be mapped to
  nothing and hide an error.
- **After they are finished, base and bridges are pinned by hash and stay unchanged.** A change is red until a
  deliberate re-pin.

## 2. Rules of the base

- Location `core/Core/Trusted/` (definitions, statements, doc comments); proofs only in `core/Core/Trusted/Proofs/`.
  It imports nothing but itself and Mathlib/Init; the guard's `trustedBaseModules` lists every counted module.
- Size: small enough to read by hand (today about 1 800 lines without proofs), a doc comment for every
  declaration, no tactics, `decide`, meta definitions or computed tables in base files.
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
| lock discipline | `lockDiscipline` | `lockDiscipline` |
| answer provenance | `askProvenance` | `askProvenance` |
| constant-time comparison | `constTime` | `constTime` |
| no downward flow | `noDownFlow` | `noDownFlow` |
| cryptographic hygiene | `cryptoHygienic` | `cryptoHygiene` |
| erasure | `erasure` | `erasure` |
| budgets | `budgetsMet` | `budgetsMet` |
| order obligations | `required` | `required` |
| crash consistency | `crashConsistent` | `crashConsistent` |
| noninterference, time isolation (relational) | `NI`, `TimeIsolation` | `Relational` |

## 4. Work, in order

Each step is done when the named theorems build on `dev`, `#print axioms` of each shows only the three standard
axioms, and the guard (layout, standalone imports, pins) is green.

1. **Base A.** Done: an abstract CPU with 26 step kinds, the per-step guarantees above, `Simulation`,
   `Realization`, one refutation and one independence theorem per guarantee. Fixed on the way: a new allocation
   zeroes its words; `Correct` is stated over the path taken and includes race freedom, budgets and progress
   without stuck states; a question is asked once.
2. **Base B.** Done: 26 event kinds, 18 guarantees in `Consistent`, `guaranteesIndependent`, `everyEventOccurs`,
   `nonVacuousB`. Fixed on the way: the nonce guarantee is value-based, a join needs an ended context, a revoke
   ends the life of its cell.
3. **Generic building blocks.** Done: order obligations (`mark` of a point, `require` of a marked point; in B
   the mark is handed to the requirement), durability and crash (A tracks unpersisted writes per context; in B
   every event is handed to a later crash), and the hand-over of a handle to another context (in B the grant is
   handed to every later event of the receiver). B has 18 independent guarantees, A 15 step guarantees; each is
   refuted by a run that breaks only it. Barriers, device phases, declared jumps, suspension, erase-before-reuse
   and unmap-before-reuse are mapped onto order obligations by the abstraction.
4. **The ideal run `I` in the trusted base.** The generic construction from a step relation with marked
   linearisation points: whole error-free units, catalogue events unchanged; the model supplies `Impl`.
5. **Differences of A and B.** Decide each by the stronger variant in both: handing a handle to another context
   needs a synchronisation in B (a grant before the first use by the receiver, a completed revoke before reuse);
   address reuse after a free; a cell with a secret at a domain switch (erased before, not written since). These
   are the places where the earlier proof of bridge B had to restrict runs.
6. **Bridge A** from the language machine: the abstraction of its state to `Ref.State` and of its events to
   `Ref.Step`, total on memory, authority and outside effects, and `Realization.Correct` for its accepted
   programs under the hardware rows.
7. **Bridge B** from the same abstraction: every run, read as events, is a consistent execution of B. The reading
   of a reference run as events (`readB`) and the invariants proved for it earlier are in git history
   (`proof(core): bridge B …`) and can be reused.
8. **Pins and goal chain.** Pin A, B, the abstraction and both bridges; derive the goal theorems from them, show
   the `Spec.lean` diff, and name the new goal files in `AGENTS.md`.

## 5. Who writes what

The lead writes every design (the abstraction, every change of a base statement). Delegated agents prove fixed
statements and mechanical moves; each delivery's statement diff is read before it is merged. Agents build only
their changed modules and importers in one call; the integration build measures pins and registrations.
