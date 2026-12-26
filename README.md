<div align="center">

<picture> <source media="(prefers-color-scheme: dark)" srcset="dokumente/images/logo-dark.svg"> <img
src="dokumente/images/logo.svg" alt="Gabbro logo: an angular G on a faceted hexagonal stone inside a ring of six cut
stone blocks" width="128"> </picture>

# Gabbro

**A systems programming language whose safety guarantees are theorems.**

[![License: AGPL-3.0](https://img.shields.io/badge/license-AGPL--3.0%20%2B%20addendum-blue)](LICENSE-ADDENDUM.md)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-informational)](core/lean-toolchain)
[![Status](https://img.shields.io/badge/status-research%2C%20model%20under%20construction-orange)](#status)

[Idea](#the-idea) · [Status](#status) · [How it works](#how-it-works) · [Check it yourself](#check-it-yourself) ·
[Roadmap](#roadmap) · [FAQ](#faq) · [Docs](#documentation) · [Contribute](#get-involved)

</div>

## The idea

A Gabbro user writes only the logic of their own program and selects named catalogue rows about hardware and
environment. Everything else is carried by the language: memory safety, race freedom, lock discipline, declared
contracts and invariants, time and memory bounds, isolation and information flow — in concurrent runs too, on every
supported target.

Every clause that can be written goes to the checker, and it gives one of three answers: true, and the program is
accepted; false, and it is refused with a counterexample; not decided within the step limit the program states, and it
is refused by that name. The first two are right by theorem. No proof of a clause is ever asked for, and no clause is
checked at run time unless the program writes that check itself, with the path taken when it fails. There is no
`unsafe`, no integer → pointer cast and no assembly; memory from outside comes as a region, never from a number.

What acceptance means is one statement in Lean, the **goal theorem** `GabbroGoal`: for every program text the checker
accepts and every run of it, on every machine of the model, every guarantee holds. Any run of an accepted program that
breaks a guarantee is a defect of the model, the checker or the compiler — never "intended behaviour" and never the
program's own logic.

> [!IMPORTANT]
> **There is no Gabbro compiler today, and nothing here compiles or runs a Gabbro program.** The repository holds the
> Lean model of the language and its goal theorem, under construction. The goal theorem is not proved yet for the
> language as a whole; [Status](#status) says exactly what is proved.

## Status

The verified part is one Lean 4 package, [`core/`](core/), on Mathlib.

| Part | Where | State |
|---|---|---|
| **The trusted base** — everything a reader must trust | [`core/Core/Trusted/`](core/Core/Trusted/) without `Proofs/` | Capped by a size guard of the build. Machines A (a state machine with per-step guarantees), B (an event graph with happens-before, independent of A) and S (x86-64, for fuzzing and the bootstrap proof), the declaration semantics, and the goal statement `GabbroGoal`. Imports only Mathlib. |
| **The goal statement** | [`Goal/Statement.lean`](core/Core/Trusted/Goal/Statement.lean), [`Goal/StatementNonVacuous.lean`](core/Core/Trusted/Goal/StatementNonVacuous.lean) | Stated: refinement of the ideal run, the safety legs over A and B, noninterference (timed and probabilistic), progress, determinism, portability, sequential consistency, faithful effects. `NonVacuous` requires every leg to be exercised and every refusal to happen, so the goal cannot hold trivially. Open items are listed in [PERFECT-MODEL §2](dokumente/PERFECT-MODEL.md). |
| **Every leg for the first stage** | [`core/Core/Lang/M0a/`](core/Core/Lang/M0a/) | Proved: `stage_legs : GabbroLegs stage`, every leg of the goal except `NonVacuous`, for every accepted program of a small first language (arithmetic, branch, bounded loop, allocation, load and store, free, send and receive), on the three standard axioms. |
| **The whole goal** | `core/Core/Lang/` | Open: `goal_satisfiable : ∃ M, GabbroGoal M` needs a language with a form for every kind of step (M₀.0b); it is proved again as the language grows, last at M12. |
| **The language forms** | `core/Core/Lang/` | The forms of the first stage, translated into core text with a proved theorem; the rest is open (M₀.0b, M₀.1). |
| **The checker** | `core/Core/Lang/M0a/` | `accepts` of the first stage is a computed function that accepts or refuses; the checker of the whole language is open (M₀.3a, M₀.3); its program in Gabbro is step K. |
| **The compiler** | — | Not started: a translation to x86-64 with a proof per form (T1), a first compiler C1 in Gabbro (T3), then the end compiler in Gabbro through an IR and target tables (E1 to E5). |
| **The prototype** (temporary) | [`prototype/`](prototype/) | A checker and a test compiler in Rust, only for trying, testing and planning the language. Not verified, no part of the trusted base; deleted when the checker and compiler of the finished model exist. |

## How it works

**One definition.** [PERFECT-MODEL.md](dokumente/PERFECT-MODEL.md) is the only definition of the goal theorem, the
model it speaks about and the way there. Nothing else — this README, the plans, commit messages — restates or softens
it.

**Small machines that catch errors.** Machines A and B are small, safe abstractions — at most an abstract CPU:
contexts, memory cells with handles and generations, accesses and fences, locks, questions and answers to the outside,
domains, a clock, budgets, keys and their numbers. Almost every error the full machine could make — an out-of-bounds
or stale access, a race, leaked or forged authority, a downward flow, a secret left behind, a number used twice with a
key, an exceeded budget — has a visible image in A or B. Every leg of the goal is stated over A and again over B,
written independently, so one machine's blind spot is not the goal's.

**Core text and forms.** The goal fixes only the *core text* of a program: one instruction, declaration or clause per
line. The richer language forms (blocks, loops, regions, functions) live outside the trusted base and are translated
into core text with a proved theorem per form. A wrong translation can change what a program computes, never break a
guarantee: every leg holds over the core text the checker and compiler actually read.

**Four assumptions, nothing else.** The goal assumes the user's program logic, the Lean kernel, the hardware rows a
program selects, and the declared contract of the host operating system of a hosted program. Every other limit is open
work of the model, not an accepted gap.

**No witnesses, no shortcuts.** Guarantees come from theorems about all programs. There is no `sorry`, no
`native_decide`, no `axiom`; every premise bundle that could be contradictory carries a proved satisfiability lemma.

<details> <summary><b>Glossary</b></summary>

| Term | Meaning |
|---|---|
| **Goal theorem** (`GabbroGoal`) | The single statement of what the language promises, over every accepted program and every run. |
| **Leg** | One conjunct of the goal: a safety, flow, progress or refinement property over machine A, B or S. |
| **Machine A / B / S** | A: an operational state machine. B: an axiomatic event graph. S: x86-64, the target of the bootstrap translation, and fuzzing. |
| **Trusted base** | `core/Core/Trusted/` without its `Proofs/`: what a reader must trust. |
| **`NonVacuous`** | The part of the goal that forces every leg to be exercised and every refusal to occur. |
| **Catalogue row** | A named assumption about hardware or a host OS that a program selects, never writes. |
| **Core text** | One instruction, declaration or clause per line; what the goal and the checker read. |

</details>

## What is and is not claimed

| ✅ True today | ❌ Not true yet |
|---|---|
| "Every leg of the goal except `NonVacuous` is proved for every accepted program of the first stage of the language, on the standard axioms." | "The goal theorem is proved for the language." |
| "The trusted base is small, standalone and size-capped." | "Gabbro is verified." |
| | "This binary is verified." / "The compiler is verified." |

## Check it yourself

You need [elan](https://github.com/leanprover/elan) (or `nix develop` with the repository's flake), about 15 GB of
disk (Mathlib about 7 GB, the build of `core/` about 4 GB) and 16–32 GB of RAM. The build caps each Lean process at
4 GiB, the root audit at 8 GiB.

```bash
git clone -b dev https://github.com/SimonVitzethum/Gabbro && cd Gabbro/core
lake exe cache get                      # precompiled Mathlib
LEAN_NUM_THREADS=4 lake build           # the whole model, with its package guard
mkdir -p .lake/check && printf 'import Core\n#print axioms Gabbro.Core.Lang.M0a.stage_legs\n' > .lake/check/Axioms.lean
lake env lean .lake/check/Axioms.lean
```

The last command should print exactly the three standard axioms:

```text
'Gabbro.Core.Lang.M0a.stage_legs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The full acceptance — the build with its guards, the pinned elaboration budget, build times, type and axioms of the
proved goal theorems, and an independent recheck of the whole export by the verified checker con-leche — is
`./instrumente/abnahme.py`.

What the axiom list can't tell you is whether the *statement* is the right one. That is the part worth reading:
[`Goal/Statement.lean`](core/Core/Trusted/Goal/Statement.lean) and the coverage table in
[PERFECT-MODEL §2](dokumente/PERFECT-MODEL.md).

## Roadmap

The order of [PERFECT-MODEL §8](dokumente/PERFECT-MODEL.md); each step is merged on its own after a green build.

| Step | Goal | State |
|---|---|---|
| **H** Hygiene | tier 1 holds definitions and statements only | done |
| **M₀.0a** The minimal language | every leg but `NonVacuous` for every accepted program of a minimal language | done |
| **M₀.0b** Every step kind | a form for every kind of step; `goal_satisfiable : ∃ M, GabbroGoal M` | in progress |
| **P** Probe | the Lean kernel evaluates `translate f = bytes` and `confirm` for one function of about 200 lines, within its limits | open |
| **D** Duties | what platform and host owe stands in rows, in the contract of the OS, or is shown by the start code | open |
| **M₀.0c** State | calls, interrupts, sleep, address spaces and the other extensions of the machines' state; the leg on keys in its general form | open |
| **M₀.3a** Clause core | clauses, `confirm` and its theorem | open |
| **M₀.1** Forms | the forms of the language in six groups, outside the trusted base, each with its translation proved | open |
| **M₀.1L** Views | functions and invariants of a program as Lean functions, for proofs about it | open |
| **M₀.2, M₀.3** Interfaces, checker | the meaning of a function by its interface; `accepts` for the whole language | open |
| **M₀.4, M₀.5** Legs | one invariant kept by every step; noninterference, refinement, progress, determinism, probability | open |
| **G2–G6** | clause kinds, erasure and isolation in time, bounds of stack and cost, the ideal run, modules and attestation | open |
| **M12** Closing | every promise item stated and proved | open |
| **T1–T3** Bootstrap | `translate` to x86-64, `confirm` as a program, the first compiler C1, its bytes accepted once by the Lean kernel | open |
| **K** Checker | the end checker in Gabbro, proved for every input | open |
| **E1–E5** End compiler | the IR, the table of x86-64, the end compiler in Gabbro, proved for every input; its bytes; further targets | open |

After that comes a kernel written in Gabbro, with no assembly anywhere.

## FAQ

<details> <summary><b>Can I use Gabbro today?</b></summary>

No. There is no compiler and no checker you can run on a program. What you can do today is read the goal statement,
rebuild the model and check what is proved. </details>

<details> <summary><b>How does it differ from Rust, Dafny, F* or Verus?</b></summary>

Rust's type system gives memory safety but stops at `unsafe` and says nothing about contracts or cost. Dafny, F\* and
Verus can prove far more than Gabbro's checker decides, at the price of writing specifications and proofs yourself.
Gabbro sits between them: you write clauses and never a proof of one, a clause the checker cannot decide is refused, and
one theorem says what acceptance means. </details>

<details> <summary><b>What is a "named assumption"?</b></summary>

Something nobody can prove: that a CPU behaves like its model, that a host OS keeps its declared contract. Each one is a
catalogue row with a name; a program selects rows and never writes its own. </details>

<details> <summary><b>Why the name?</b></summary>

Gabbro is a dark, coarse-grained rock that forms deep in the Earth's crust, under much of the ocean floor. A language
meant to sit underneath kernels and compilers should be made of something like it. </details>

## Documentation

| Read this | To learn |
|---|---|
| [PERFECT-MODEL.md](dokumente/PERFECT-MODEL.md) | the goal theorem, the model and the way there (binding); its first part can be read by itself |
| [MODEL-CRYPTO.md](dokumente/MODEL-CRYPTO.md) | its section 8.9: what is guaranteed about keys, for any cipher |
| [MODEL-PROGRAM-PROOFS.md](dokumente/MODEL-PROGRAM-PROOFS.md) | its section 8.8: proofs in Lean about one program |
| [PLAN-TRUSTED-BASE.md](dokumente/PLAN-TRUSTED-BASE.md) | what a reader must trust, and the table of the legs |
| [PLAN-COMPILER-READY.md](dokumente/PLAN-COMPILER-READY.md) | requirements and their steps, checker and compiler as programs, cryptography as a library, the kernel |
| [LANGUAGE.md](dokumente/LANGUAGE.md) | what the language is and why (no syntax) |
| [SYNTAX.md](dokumente/SYNTAX.md) | the syntax, complete, with programs (design) |
| [CLAUSE-SEARCH.md](dokumente/CLAUSE-SEARCH.md) | how the checker may search; replaceable, no part of the language |
| [LOW-LEVEL-SYNTAX-PLAN.md](dokumente/LOW-LEVEL-SYNTAX-PLAN.md) | what model and compiler owe for kernels and accelerators |
| [MACHINE-IR-PLAN.md](dokumente/MACHINE-IR-PLAN.md) | the IR and the machine layer of the end compiler |
| [CREDITS.md](CREDITS.md) | which forms of the syntax come from which language |
| [AGENTS.md](AGENTS.md) | the rules for working on the repository |

## Get involved

- **Questions, ideas, bugs:** open an [issue](https://github.com/SimonVitzethum/Gabbro/issues).
- **Statement bugs are the most valuable thing you can report:** a leg in `Goal/Statement.lean` that says less than its
  name or comment claims, a premise bundle that can't hold together, or a way an accepted program could break a
  guarantee without the goal noticing. The smallest Lean snippet that shows it helps most.
- **Contributing code:** a change starts in the Lean model; no guarantee is ever weakened to make a build green; no
  `sorry`, `native_decide`, `axiom` or `unsafe`; Lean files stay below 500 lines; commits follow
  [Conventional Commits](https://www.conventionalcommits.org/). Work lands on `dev`; `master` moves only when the
  acceptance (`instrumente/abnahme.py`) is green. The full rules are in [AGENTS.md](AGENTS.md).

## License

[AGPL-3.0](LICENSE) with an [addendum](LICENSE-ADDENDUM.md): **programs you write in Gabbro, and everything a Gabbro
compiler makes of them, are yours under any license you like.** If you present such an artifact as formally
verified, proved or secure, that permission holds only while it carries the notice "Generated by Gabbro" with a link to
this repository, so anyone can look up what that guarantee rests on.
