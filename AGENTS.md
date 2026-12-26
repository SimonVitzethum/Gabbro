# AGENTS.md — rules for working on Gabbro

Rules for everyone who works here, human or model (`CLAUDE.md` links to this file). Every rule below prevents a
mistake that has happened or would be expensive; if a rule no longer does, delete it. Site details (hosts, slots,
credentials, agent line-up) live in an untracked `CLAUDE.local.md`; the goal and the model are defined only in
[PERFECT-MODEL.md](dokumente/PERFECT-MODEL.md), which wins over anything here.

## 1. What we build

A Gabbro user writes only the logic of their own program and selects named catalogue rows about hardware and
environment; everything else — memory safety, race freedom, locks, declared contracts and invariants, bounds,
isolation, information flow, in concurrent runs and on every target — is carried by the language. The checker decides
every clause that can be written (accept, refuse with a counterexample, or refuse as not decided within the step limit the
program states); there are no proofs of clauses and no user premise (theorems beyond clauses are optional for a
program and proved in Lean about the exported text, PERFECT-MODEL §8.8), and no clause is checked at run time unless
the program writes that check itself, with the path taken when it fails.

**Every error that can occur is a defect of the language.** If a run of an accepted program can break a guarantee, the
model, the checker or the compiler is wrong and is repaired there — the checker refuses, or the model makes the
violation visible so the goal theorem cannot be proved. It is never booked as intended behaviour, an accepted gap,
"not claimed" or the program's own logic.

Order of work: the goal theorem over the Lean model in `core/` → a checker and compiler verified down to the bytes (the
proved translation `translate` to x86-64 → the first compiler C1 in Gabbro → the end checker → the end compiler) → a
kernel in Gabbro, with no assembly anywhere. Never say "Gabbro is verified" before the deployed checker and compiler are
the ones in the statement.

## 2. The goal theorem — never weaken it

- **One source.** `GabbroGoal`, its model and its construction are defined in PERFECT-MODEL.md. Plans, briefs, commit
  messages and this file never restate or soften it.
- **Only strengthen; stay provable.** No change weakens a guarantee, check or semantics to make a proof or a build go
  through. If a strengthening makes a statement unprovable, take the strongest provable variant and put the needed
  premise explicitly into the one leg that needs it. A wall that only yields by weakening is recorded as a finding.
- **A change of the goal's meaning is decided explicitly:** a concrete diff of PERFECT-MODEL.md with a recommendation,
  confirmed before merge.
- **Not vacuous.** A proof that closes only through contradictory premises is no proof. Every premise bundle that could
  be contradictory has a proved satisfiability lemma (`NAME_erfuellbar`), and every new language form gets one.
  `NonVacuous` is part of the goal. No witnesses: no `_zeuge` theorems, no fixtures evaluated to show a statement.
- **Four assumptions, nothing else:** the user's program logic, the Lean kernel, the selected hardware rows, the
  declared contract of a hosted program's OS. Firmware, runtimes, libraries and services are none of these; any other
  limit is open work of the model.
- **Axioms:** every proved goal theorem (`GOALS` in `instrumente/abnahme.py`) depends on exactly `propext`,
  `Classical.choice`, `Quot.sound`.

## 3. The trusted base

`core/Core/Trusted/` without `Proofs/` is tier 1: what a reader must trust. It imports only Mathlib and holds
definitions and statements only, under a size guard.

- **Keep tier 1 small.** It grows only for core instructions with their A/B rules, declaration semantics and the goal.
  Language forms go to `core/Core/Lang/`, translated into core text with a proved theorem per form (PERFECT-MODEL
  §8.7). Proofs never go into tier 1.
- **Machines model hardware and environment only.** A and B are small abstract CPUs; guarantees are legs of the goal,
  never part of a machine's semantics. Every error class must have a visible image in A or B, so that no error maps
  to nothing.
- **Every leg twice:** stated over A and again over B, which are written independently (neither imports the other). A
  one-sided leg is a finding.
- **A realistic, fully powerful environment.** The outside may change outside objects at any time. Never restrict the
  adversary or the hardware model to make a proof easier; what a vendor leaves undefined stays free.
- **The model comes first.** A rule changes in `core/` first, then in checker, compiler and docs. A form the checker
  accepts and the model lacks is a checker bug; where the model has no rule, refuse.
- **Only generic theorems.** Nothing in model, checker or compiler exists for a particular program; no translation
  validation, no unproved fast path.

## 4. Lean

- **Forbidden:** `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `decide +kernel`, `set_option`; outside the guard
  modules also `syntax`, `notation`, `infix`/`prefix`/`postfix`, `macro`, `elab`, `run_cmd`/`run_elab`/`run_meta`,
  `initialize`, `declare_syntax_cat` — they can change what a statement reads as (`local macro … : tactic` is allowed).
- **Bounded simp:** `simp only [...]`, `simp_all only [...]`, `simpa only [...] using …`. The package guard refuses the
  unbounded simp set — a bare `simp` too — and a single-module check does not run that guard: before reporting,
  `grep -rnwE 'simp|simp_all|simpa' <files> | grep -vE '(simp|simp_all|simpa) only|@\[simp'` must be empty.
- **Fast proofs:** every declaration in seconds (`maxHeartbeats` 100000), every module well under two minutes and 2 GiB.
  Never evaluate strings, whole programs, runs or images in the kernel; prove from general lemmas and the program's
  text/code facts. A slow module is a finding. Two exceptions: the equation `translate C1 = bytes` of the
  bootstrap image and the check of its certificate `confirm C1 c = true` (PERFECT-MODEL §8.7 item 7), each function by
  function under the same limits.
- **Factor, don't multiply:** a recurring proof pattern becomes one general lemma. Never generate Lean text with a
  script, except the exported forms and definitions of PERFECT-MODEL §8.8 and their equations, which lie outside `core/`
  and pass the same guards.
- **Tactics that hold:** `split`, not `split_ifs`; `cases h : … with` for `Except`/`Option`; `match`/`termination_by` for
  recursion; generalise a fixed index of an indexed family; a dependent `match` used in a statement is a named
  function (two inline copies are two different constants).
- **Layout:** `module` system with minimal `@[expose]`; files below 500 lines, folders at most 20 entries, lines at most
  120 characters; every module registered in `core/Core.lean` (an unimported module is never built and rots).
- **New constructors go at the end** of their inductive (tables number them by position).
- **Pins:** a hash mismatch means a pinned statement changed; update the pin only to the measured value after the
  statement change was reviewed. Merge pin tables as a union and compare the name sets — a lost row is invisible.
- **Grep every lemma name** in the tree or toolchain before use; the pinned Lean and Mathlib decide, not memory.
- **A green proof of a wrong hardware definition is a finding**, not a result.

## 5. Builds

- Every `lake build`/`lean` runs under a `timeout`, in a memory-limited scope without swap, with `LEAN_NUM_THREADS`
  set (threads × largest module must fit). Never set `ELAN_TOOLCHAIN`.
- During work, build the changed modules and all their importers in one call; the full package before a merge to
  `dev`. One integration build per wave.
- Never edit a tree a build reads, never run two builds in one tree, never modify artifacts another build reads.
  Shared caches are read-only lower layers — never hard links, because Lean rewrites build files in place.
- Replace scripts that running jobs execute atomically (write new, rename).
- Scratch lives in `.scratch-*` of the own tree, never in `/tmp`; delete clones right after their merge.

## 6. Agents and review

- **The lead decides** everything except a change of the goal's meaning, a rule of the language, or an open plan
  decision — those it asks once, with a recommendation and the diff. Otherwise it picks the strongest variant.
- **A brief is self-contained:** goal, base commit, the files and folder it may touch, the exact statements (copied
  from the goal files), the allowed premises, the rules, what to deliver, "report fully before stopping".
- **A false-looking leg is a finding.** The agent stops there, proves the rest and reports the counterexample; it never
  turns a program into a trivial one to save a leg. A program change must keep the program's non-vacuity purpose and
  is justified in the report.
- **Every delivery is reviewed before merge**, by reading statements, not proofs: does each main statement match its leg
  or row verbatim; are its premises allowed and satisfiable; is it vacuous; did it change a program, a goal file or
  tier 1. The lead checks each finding and reads the statement diff itself.
- **Merge at the reported, checked hash**, never the live head of a running agent; one clone per agent; no unmerged
  backlog.

## 7. Repository

- **English** everywhere: documents, names, comments, commits, diagnostics, all Gabbro syntax and every Lean name.
- **Documents hold the current state only:** no dates, status logs, "replaces" notes or attributions — history is in
  git. Record decisions neutrally, as facts with their reason. No tracked work list.
- **Commits:** Conventional Commits, message from a file (`git commit -F`), only the model's `Co-Authored-By` trailer.
  Give merges an explicit message (`git merge -m …`): a default message of a fetched branch carries the remote's
  address.
- **Branches:** `dev` advances only by fast-forward to a commit whose full `core/` build with its guards is green;
  `master` only to a `dev` commit on which `./instrumente/abnahme.py` is green. Exit `2` means not measured, not green.
- **Push** only `HEAD:dev` or `HEAD:master`, never a branch name; grep the outgoing diff and the commit messages for
  keys, addresses and site data; never force-push or rewrite pushed history; afterwards list the remote branches.
- **Security:** never write keys or passwords into the repository, memory or logs. When a permission check blocks
  something, do not work around it; ask.

## 8. Pitfalls

- An aborted guardian reads like a passed one: look for the numbers it no longer prints. A "green" build may have built
  only part of the package: compare the job count with the last full build.
- A clean merge can still break: new fields, changed arities, aggregate import files (take the union), one name
  defined on two branches. Build after every merge.
- A satisfiability repair can make another theorem false: re-check every statement over the changed definition.
- A regex edit over many files can strip indentation or break non-ASCII names (`σ`, `t₂`): read the diff.
- `pgrep -f`/`pkill -f` match their own command line: kill by PID.
- A full disk stops every check at once: keep a floor of free space.
- **Measuring:** a number names its denominator and the command that re-derives it; "not refused" is not "confirmed";
  a verdict over an empty set is no success; a catch-all `_ =>` is a silent claim about every case it swallows; when an
  analysis coarsens, check that it errs on the safe side.

## 9. Reporting

In the language of the conversation, direct: what was done, what is open, what is uncertain. Never claim more than
was measured. Estimates as ranges with the critical path.

## 10. Where things are

| What | Where |
|---|---|
| The goal, the model and the way there (binding) | `dokumente/PERFECT-MODEL.md`; its §8.8 `dokumente/MODEL-PROGRAM-PROOFS.md`, its §8.9 `dokumente/MODEL-CRYPTO.md` |
| The goal statement | `core/Core/Trusted/Goal/Statement.lean`, `StatementNonVacuous.lean` |
| The trusted base (tier 1) | `core/Core/Trusted/` without `Proofs/` |
| Architecture of the trusted base | `dokumente/PLAN-TRUSTED-BASE.md` |
| Tests against hardware and attackers (no part of any proof) | `tests/README.md` |
| The prototype of checker and compiler, for trying and planning the language; temporary, unverified, deleted when the ones of the model exist | `prototype/README.md` |
| The steps, their gates and the critical path | `dokumente/PERFECT-MODEL.md` §8 |
| Checker and compiler as programs, cryptography as a library, the kernel | `dokumente/PLAN-COMPILER-READY.md` |
| The IR and the machine layer of the end compiler | `dokumente/MACHINE-IR-PLAN.md` |
| Syntax and rules of the language; the search of the checker | `dokumente/SYNTAX.md`; `dokumente/CLAUSE-SEARCH.md` |
| The acceptance | `instrumente/abnahme.py` |
