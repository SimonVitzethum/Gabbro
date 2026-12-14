# PLAN-COMPILER-READY — from today's tree to a kernel written in Gabbro

*The end goal: **a kernel written entirely in Gabbro, with no assembly anywhere, that boots on x86-64, AArch64 and
RISC-V 64 from the same source, with raw addresses handled safely, where only the kernel's logic and its
environment (hardware, CPU, or an operating system below a hosted program) are left to the user.** It works
together with [PERFECT-MODEL.md](PERFECT-MODEL.md), [LOW-LEVEL-SYNTAX-PLAN.md](LOW-LEVEL-SYNTAX-PLAN.md),
[MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md), [PLAN-SELF-HOSTING.md](PLAN-SELF-HOSTING.md),
IR-COMPILATION-LANES.md (removed 2026-12-14, in git history), GABBROV.md (removed 2026-12-14, in git history) and [PLAN-LONG-RANGE.md](PLAN-LONG-RANGE.md).*

*This is a plan, not a findings log: open findings stay in gitignored scratch (AGENTS.md). Every number marked
**measured** was measured on the commit or date given; every range is an estimate. "LOC" means new or changed
lines; "full builds" means full `grammatik/` builds. A rule this plan sets is listed in §8.*

---

## 0. The end state

Five gates. Their ORDER is the phase order of §5, which is authoritative: the model with its low-level part (R4)
is built first in `core/` (phase A), then R1–R3 on it (phase B), then R5 (phase C). Nothing of a later phase
starts its trust-path work before the earlier phase is green; preparatory Lean work may run in parallel where §6
says so.

| Gate | Condition | Meaning |
|---|---|---|
| **R1 Stage 0 complete** | every form that the sources of GabbroV and of the compiler need compiles through Stage 0 with a connected generic theorem; the IR corpus is green; `accepts` is proved equal to the goal theorem's checker on the unit it builds | the compiler can be written and run |
| **R2 GabbroV ready** | the duty files are generated in Lean from the elaborated unit for every Stage-0 form; the checker is connected to `Akzeptiert` (`pruefer_korrekt`), and GabbroV carries only OPTIONAL program-logic duties a program declares beyond the decidable fragment (the goal theorem of PERFECT-MODEL has no user premise) | a program's own logic beyond the checker can be proved |
| **R3 Trusted output** | the image theorem: the goal theorem holds on every image Stage 0 emits | what Stage 0 emits carries memory safety, race freedom, contracts and time |
| **R4 Low-level model** | the neutral low-level language of LOW-LEVEL-SYNTAX-PLAN: execution states of every width with `jump`/`jump long`, raw memory as regions, device registers, address spaces with shootdown, entries including non-maskable ones, cores and per-core data, guests with single-fetch guest copies and grants, environment interfaces, images and code from data, compile-time selection, hardware virtualisation, IOMMU spaces, suspend/resume, debug and performance units, backtraces, secure worlds and the monitor, devices at any computed address, DMA with and without an IOMMU, modules loaded at run time, wide device stores, hard timing, the kernel as its own runtime — in the Lean model, with `gabbro_ziel` extended and still on the standard axioms | a kernel is a program of the language, not a foreign body |
| **R5 Kernel ready** | the compiler on GIR emits freestanding images for every construct; one witness kernel written in Gabbro boots on x86-64 from the 16-bit loader boundary and from UEFI (firmware emulator and one real machine) and, with the SAME kernel source, on AArch64 and RISC-V 64; its unit is accepted (`Akzeptiert`, through the checker), selects only catalogue rows, starts from catalogue-conformant starts, and the image theorem (B6/C9) carries the whole promise of PERFECT-MODEL §2 to its images | a kernel can be written, and what is left to its author is logic and environment |

**Binding.** The model side of every row of this plan is built in `core/` by
[PERFECT-MODEL.md](PERFECT-MODEL.md) §8, and PERFECT-MODEL §2–§8 governs wherever a row says otherwise: there is no
same-address-space `extern fn`, no program-written assumption or contract (A1, A6, L12 become catalogue rows and
outside interfaces of §3.3/§4), no user premise (a)–(d) in the goal (R2, R5), async is a form of the model with its
progress under M8 (S8), and the rows keep the name of the work item and its image side.

**The compiler starts after R1, R2, R3 AND the syntax part of R4.** All syntax is completed in the
model before the compiler starts, so the compiler can be designed for the final language from the beginning;
Stage 0 and GabbroV must be formally correct under the goal theorem, on which everything depends. That is:
- every form of the language — the low-level forms of R4 and the forms of §8.2 (O6 slices, O18 `while`,
  O19 effect groups, tuples) — is in the Lean model (syntax, machine G, `Akzeptiert`, `gabbro_ziel` on the standard
  axioms) before the compiler is designed, so that GIR and the passes are laid out for the final language;
- `async fn` and `.await` with an executor library in the style of Tokio exist from the start: row S8;
- Stage 0 is formally correct under the goal theorem: R3, the image theorem, is a START condition, not work
  beside the compiler;
- GabbroV is formally correct under the goal theorem: R2 for EVERY Stage-0 form, from the source text to premise
  (b), with nothing assumed that is not a named premise.
The compiler
is built on GIR from the start. R5 needs all gates.

**What "no assembly anywhere" means in this plan** (details in §4.1, O12 and O23): no instruction text in
any source or library, and no instruction-shaped interface either — no function per machine operation, no
context value threaded through such calls. Every machine-level concept is a
construct of the language; GIR and its cells are the compiler's and the model's business. Machine instructions
exist in exactly one place, as rows of a target table (data: a cell and its encoding template), checked by
`TargetOk` and measured by M. One assembly listing exists in the repository today, the Stage-0 runner (`stage0/runner/runner.s`), written by Lean from its proved bytes, not by hand; it is
a bootstrap tool, verified against an x86-TSO model (`runner_tso`), it is in no kernel and no compiled binary, and
it is deleted when the compiler compiles itself (K7).

---

## 1. Where the tree stands (2026-11-19)

| Fact | State |
|---|---|
| `origin/dev` | `4f671ff2a` |
| `origin/master` | `4355d5b0b` (2026-11-13); advances only on a green full gate (AGENTS.md §8) |
| full gate on `4f671ff2a` (**measured**, build server, 12 threads) | grammatik 4438 jobs, stage0 6075, runner 86, programmlogik 1023, bridge 2624, all green; `gabbro_ziel` on the standard axioms; GabbroV guardian green; Lean guardian red ONLY at `7 ir` |
| IR corpus (**measured**, `f4c70824e`, 2026-11-20) | **506 of 542**; all 36 red probes are refusals of the contract checker (§1.2) |
| full grammatik build | about 30 min at 3 threads locally, much less at 12 threads on the build server |
| low-level forms | state per item in stream L (§3) |

### 1.2 The 37 red IR probes: what each group needs (2026-11-20)

Measured on `de7e93c55`/`8801ca8af` (502 of 539). Every red probe is a refusal of the contract checker; none is a
wrong image. The groups and what closes them:

| Probes | Cause | What closes it |
|---|---|---|
| 12 (`fnptr-*`, `c06-*`, `c07-indirect-*`, `call-in-expression`) | indirect call: the checker certifies no call through a pointer | the checker DECIDES `PtrVerfeinert` (pointer pre ⇒ target requires, target ensures ⇒ pointer post) over the complete function list, and certifies an indirect call against the pointer contract; needs the completeness of the function enumeration inside `CheckedExecution` (today it is a premise of the top-level soundness only) -- a change of the checker's certificate type and of the (a)→(b) chain of the goal theorem |
| 11 (`export-result-*`, `c04-requires-ok`, `export-legacy-spec-quantifier`) and 4 (`shift*`) | postconditions and transition preconditions that hold only on the declared initial memory of an entry root | a rule of the model for which entry roots may assume the declared initial memory (single-threaded prefix before any spawn), then the checker; open question (it changes what a root's contract means) |
| 3 (`option`, `tag`, `tagged-slot-read`) | the WP compiler duplicates the continuation at every option/tagged dispatch; the work estimate exceeds the budget | DONE for `if` (`Control/Join.lean`, join mode; call-conditional-operand compiles). Joining dispatch arms was measured and dropped: under unrolled traversals it ran past the per-probe limit; needs a joined estimate that counts unrolled traversal bodies |
| 3 (`float-end-*`) | floating end bindings | an exact typed range certificate for native float results |
| 3 (`traverse-wide-*`, `c11-empty-consuming`) | wide and consuming traversals | a checked symbolic loop invariant / membership-and-measure invariant |
| 2 (`export-member-reach`, `export-tree-binder-shadow`) | expressions without a symbolic scalar encoding | encodings for the reach/tree forms |
| 1 (`c11-alloc-required`) | cross-entry relation in an invariant | per-slot local predicates |

### 1.1 How progress is measured

Progress is counted in finished, connected cases, never in lines, commits or helper lemmas. The measures, each
read from a guardian run or by a named reading, and recorded here when they move:

| Measure | Source | 2026-11-19 |
|---|---|---|
| R1: IR corpus compiled and run by the runner | Lean guardian stage `7 ir` | 506 / 542 (2026-11-20) |
| R1: refusal causes among the red probes | the same stage, grouped by message | finite observation of arrays, strings and function pointers 12; VC budget of records, tagged values, options and ranges 11; contract abstraction loses the postcondition (quantifiers, results) 11; `shift` 4; indirect call dispatch 2; floating end binding 3; wide and consuming traversals 3; symbolic scalar encoding 2; cross-entry relation 1 |
| R2: statement forms the bridge readers carry | reading of `stmtBody` (`programmlogik/bruecke/Bruecke/Pflichten.lean`) and `schrittB` (`Anweisung/Lokal/Benannt.lean`) against `UStmt` | 13 of about 31 source statement forms (stores to tables, statics and through pointers, with option and `bool` values; value calls; local bindings, `bool`/option/call bindings, mutable locals and assignment), plus value returns; the readers under `Kette/Formen` (dispatch, reasons, loops) are not yet counted as connected. |
| R3: forms the image theorem `bild_ok_u` admits | Lean guardian stage `7 senke` (1552 theorems checked) | calls, recursion and returns admitted since `4355d5b0b`; a per-form count is still to be printed by the stage |
| goal theorem | Lean guardian stage `2 axiome` | `gabbro_ziel` on `propext`, `Classical.choice`, `Quot.sound` |

**The goal theorem today** (`Spec.lean`): over the model G/GX, for every accepted unit, under user logic (b), named
hardware and foreign code (c) and runtime (d), every reachable thread machine satisfies `ZielFX`. The only
connected bridge to an image is sequential (`irBild_correct` over `bild_ok_u`); no concurrent leg reaches the
image. Stage 0 targets a hosted Linux process through the runner; it cannot emit a kernel.

---

## 2. Which document governs what

| Subject | Governing document |
|---|---|
| the goal theorem, the model and its construction in `core/` | [PERFECT-MODEL.md](PERFECT-MODEL.md) |
| the low-level constructs, their typing and the trust boundary | [LOW-LEVEL-SYNTAX-PLAN.md](LOW-LEVEL-SYNTAX-PLAN.md) |
| GIR, target tables, `TargetOk`, M and the proved passes | [MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md) |
| the compiler written in Gabbro and self-compilation | [PLAN-SELF-HOSTING.md](PLAN-SELF-HOSTING.md) |
| GabbroV | GABBROV.md (removed 2026-12-14, in git history) |
| work items, order, sizes and the rules of §8 | this plan |

Where two documents differ, the governing one decides and the other is corrected.

---

## 3. All work items

Grouped by stream. IDs are used in §5–§7. Estimates: LOC / full grammatik builds / other builds.

### S — Stage 0 complete (R1)

| ID | Item | Estimate |
|---|---|---|
| S1 | rest of the language forms: `spec fn` with typed parameters, nested records in table slots, substring (needs a language decision) | 300–800 / 1–2 / 8–15 |
| S0m | measurement before S2: DONE (2026-11-12, agent W1-M6, run by the lead). A compiler front end written in Gabbro (source buffer, lexer, recursive-descent parser with precedence, AST in tables, symbol table with scopes, one checking pass; 1 267 lines in four files, `stage0/proben-compiler/`) compiles through Stage 0 as one unit and runs: exit 87 = 52 tokens + 35 nodes. Thirteen wanted forms were refused, each with a workaround (FINDINGS.txt there): cross-module calls that write (`use`/`pub`: "public interface is not closed"); `while`; `return f(..)` inside a branch; narrowing a value by the condition that guards it (about 60 explicit `narrow` instead); `narrow` on a record field; character literals; a wildcard `match` arm; tuples; a `bool` record field as a condition; a constructor or a computed index written straight into a table slot; a `const` string; `==` on tagged values; `next` in a `traverse` after a call-derived narrowed value. Not tried: substrings, function pointers, locks, separate compilation | done |
| S2 | the forms S0m measured, in the order of what a compiler writer hits most: narrowing by the guarding condition and cross-module writes are the two large ones (a typing rule of the model; the closed-interface rule of modules); the others are sugar or small elaborator cases (`return f(..)` in a branch, character literals, wildcard arm, tuples over records, `bool` field conditions, slot writes of constructors, `const` strings, tagged equality, the `traverse` gate case, `narrow` on a field). `while` is a language decision (O18). Scoped returns (C11) hang on S3 stage 3. Shared locks (C10), invariant groups (C05) and statement-else (C07/C08) were NOT needed by the front end and leave the critical path until a later slice needs them | 3 000–10 000 / 2–4 / 25–60 |
| S2 state | 2026-11-13, built and probed (corpus 362 of 370, the eight red are the scoped returns): narrowing by the guard (immutable number locals against a literal, a constant or another local's range; the `else` block; the code after a then block that always ends) and the difference of two locals under a guard (`if a >= b { return a - b; }`), both in the total `eng` form with nothing new in machine G and behind a switch of the elaborator context that only the compiler turns on, so the read-back theorems keep their text; qualified effect places (`writes b::T.slots`); `return f(..)` in a branch; character literals; the wildcard arm; `bool` record fields; equality of tagged values; named string constants; a computed read or a bare case stored into a slot; a tagged slot field read into a local; calls in a `traverse` body (the header check discharges the callees' declared effects); one-field records; option payloads in match arms; the statement's line in diagnostics; a function declared twice, or named like a case, is refused. Added the same day after a measurement on the Gabbro front end (rewritten with the new forms: four modules with qualified write effects, 56 character literals, `bool` fields; but 0 of about 115 `narrow` sites could go, because real parser code guards with equality): equality and inequality at an end of the range narrow (`if k == 0 { return ..; }` leaves `k ≥ 1`), record-field arguments of a call returned from a branch, a computed slot index, string escapes (`\n`, `\t`, `\r`, `\0`, `\\`, `\"`; the lexer's round trip now holds for every string value). Kernel-checked source-to-IR images and poison sources on 2026-11-14 close three more forms: numeric wildcard matches reuse the existing conditional expansion; `narrow` on a local record field uses a checked snapshot through the existing local narrow, including the first write value and read-only store indices, with mutation/shadowing invalidating later facts; full-range u64 differences under a guard use the existing total `eng` and verified multiword lowering for the signed 65-bit intermediate. The generic image theorem covers all three; the new runner probes await integration, and the full corpus was not re-measured here. OPEN of S2: tuples, `while` (O18), named effect groups (O19), the relation when the read is the enclosing block's ending (`if a < b { return 0; } return a - b;` at the end of a function), the bool argument of a `spec fn` (import cycle) | — |
| S3 | ticket lock (lock stage 1–3): `AgreeW` keeps lock classes (stage 1), ticket code and `locks` theorem (stage 2), held set tied to G's trace and a real release on every exit including `return` inside `locks` (stage 3; only this stage turns the eight red probes green) | 1 500–3 000 / 0–1 / 15–30 |
| S3 state | 2026-11-13: stages 1 and 2 DONE and measured. Stage 0 emits the model's ticket lock (`nimmT ++ body ++ gibT` with a release on the normal end and on `leave`/`next`; body + 86 instructions); the old lock is deleted (13 modules). The simulation carries the held set `H`: `TicketOK` says a lock is mine iff it is in `H`, `HeldIn H Λ floor` ties `H` to the static held list and the caller's floor, and `HeldIn.frei` gives "not held at `locks L`" from the rank premise of `Stmt.locks` and a new lowering condition `ueberBodenB` (the floor rule for one lock) — the old theorem had ASSUMED free-or-mine and survived through the hold count. `locks_okT` is the lock theorem on the ticket code; `FunSpec.run` takes `TicketSync … H` and `HeldIn`; `bild_ok_u` and `irBild_correct` keep their statements. Measured: stage0 5 668 jobs, corpus 362 of 370, and 200 runs each of the two-thread probes `lock-wait-wake` and `sperre` without a deviation. OWED (named in `Sperre/Ticket/Offen.lean`): the contended paths have no theorem — the take when the ticket is not served (wait block), the `cas` retry, the give with waiters (wake-all on the serving word), and a cross-thread invariant; the theorems about the OLD wait/retry/wake code went with that code. Stage 3 (a release on `return` inside `locks`: the eight red probes) is open. To decide: wake-all (as emitted) or wake-one, with the profile binding (S7) | — Stage 3 gate OPEN (2026-11-13, built): a `return` inside `locks` is lowered as evaluate, copy, `ensures`, release innermost first, publish; the rule "no return under locks" is deleted; corpus 376 of 376. The contended paths have sequential theorems (`Sperre/Warten/**`: cas hit and miss, wait entry and retry, give with waiters) under the bound outstanding tickets < 2^32; owed: stability of the invariant across threads, "runs or is blocked at a named place", and the tie between a futex-blocked thread and the model's waiting. |
| S4 | link step (separate compilation, verified link) — not needed for the start | 2 000–5 000 / 0–1 / 10–20 |
| S5 | stack depth for finite call trees: `b.depth ≥ rufTief`, `abstieg` unreachable (B9, first half) | 500–1 500 / 0–1 / 3–6 |
| S6 | `accepts` = `akzeptiertX_pruefer.akzeptiert` as a Lean equation on the unit the goal theorem uses (ws, `E.akku`, `E.pruefungen`, `besitzB`, `akkuStartB`); until proved, Stage 0 refuses units with arenas, accumulators or checks for the certified path | 800–2 500 / 0–1 / 5–10 |
| S6 state | 2026-11-13: `accepts` judges the compiled entry `main` as a start (before, a plain `main` was judged with NO start, and the separation of `main` from `concurrent` workers was never checked); the bridge `accepts_gibt_pruefer` is on the judged `Einheit` (`einheitDer`, with the unit's real checks), its hypothesis `zertifizierbar` is used, and `Compiled.goal_checker_main` / `Emitted.goal_checker_main` state premise (a) for a plain `main` with the image's own start environment, with a joint witness. Still premises: arenas and accumulators (no exporter from the elaborated unit into the goal theorem's interfaces; `zertifizierbar` excludes them), the start lists in the general case with `concurrent`, and all of (d): the memory of the `Einheit` against the image's initial world, the thread assignment | — |
| S7 | the lock's wait strategy as a profile binding (parking needs an operating system): spin for freestanding images, futex for Linux, one ticket order | 300–1 000 / 0 / 3–6 |
| S8 | `async fn`, `.await`, `join` and a Tokio-style executor library written in Gabbro (design A of PLAN-LONG-RANGE §2: a verified transformation into a state record and a `poll` function built from existing forms; machine G and `Spec.lean` untouched). (a) bring the model of 2026-11-03 (branches `async-model`/`merge-async`, about 2 800 lines, never built, written before the module migration) onto the current tree as modules; (b) close its open wall: the representation invariant between the semantic frames and the generated records, full poll simulation, resource transfer on Ready and cancel (`ReificationDuty` has no complete G instance); (c) control flow, mutable locals and nested awaits across a suspension, awaiting a stored future, fallible and generic async bodies; (d) parser round trip, elaborator and Stage-0 lowering (async is lowered before `Akzeptiert`, so the bridge and the image theorem see only existing forms); (e) the executor library: ownership-taking `spawn`, `block_on`, task queue and wakers over atomics, timers and I/O readiness as bindings of the program (nothing OS-specific), several worker threads. Rules the checker enforces at every `.await`: no lock held, owned marks move into the saved record exactly once, bounded cost per poll. Progress, fairness and waiting bounds stay NOT CLAIMED | 8 000–20 000 / 4–8 / 20–40 |
| S9 | **Statically checked internal state.** The checker decides the bound of every index, slot, length and range access as a verification condition in the clause language (PERFECT-MODEL §2.1); a use whose bound does not follow is refused, unless an explicit `narrow … else` handles it. There are no implicit run-time bounds checks. Where outside values enter (entry arguments, foreign results and out-parameters, device answers; A6), validate them once before use. Explicit `narrow … else` can handle outcomes that arise in a correct run, such as invalid input or exhausted capacity. Express internal representation guarantees in field types, contracts or invariants and establish them at construction and update. Every exit that publishes the state, including a declared error exit, must preserve those guarantees. For example, binary AST operands in the compiler probe are stored in index fields and read directly. Model first: the static rule in `Lokal`, a theorem that lowering adds no implicit bounds check, and a report of the explicit boundary checks per unit. | 2 000–6 000 / 1–2 / — |
| S10 | **Scope regions (2026-11-14; after Goose's data stacks).** A region bound to a block: allocation advances a pointer inside its declared ceiling (refuse on full), the whole region is released by one store when the block is left (every exit: normal, `leave`/`next`, return, reason). Model first: syntax, G semantics (a region whose lifetime is the block), the memory legs (`speicherAdressen`, ownership: no reference into the region escapes the block — checked), witnesses; then checker, Stage-0 lowering, docs | 4 000–10 000 / 1–2 / — |
| P0 | **The speed criterion of Stage 0 (2026-11-13): Stage 0 may be slow.** The measure is one run: the compiler written in Gabbro (at least 500 000 lines), compiled by Stage 0 and executed by the runner on its own source, translates itself in under ONE HOUR. Both tools are formally verified, also against the goal theorem (Stage 0: the image theorem R3; the runner: `runner_tso` as the lowest piece of that theorem). Two numbers are to be measured as soon as sources of that size exist, and estimated before from generated sources: Stage 0's compile time and memory on the compiler's source, and the runner's execution time of the resulting image on the same source. No tuning of Stage 0 beyond this criterion | measurement; no Lean |
| P0 state | 2026-11-13, measured: multi-module name resolution indexed (8×1000 functions 149 s → 3.1 s); elaborator heads and scopes indexed (16 000 chained functions 47 → 36 s, 16 000 plain 13.0 → 9.5 s, byte-identical images). Open: long bodies (5 000 call statements 85 s: lowering, checker and prepare carry the term, a fix is under check); `retry` is lowered by UNROLLING its body per bound unit (bound 640: 23 s, 2 560: > 500 s, 41 KB image per pass) — must be lowered once with a counter (pure lowering, no model change); call depth: the Gabbro front end now iterates with `traverse` and runs on ≥ 19 840 bytes of input (was 1 240), the next limit is frame width (stop 105). | — |
| P1 | **Value semantics of aggregates and strings (2026-11-13: on the plan).** Extended (2026-11-14): construction IN PLACE in the caller's result area (no return copy) is covered by the same model theorem. Records, arrays, strings and tagged values with payloads are values; without a rule a compiler copies at assignment, parameter passing, return and slot access, where C passes a pointer. To settle IN THE MODEL before the compiler is designed: when a copy may be elided or an aggregate passed by reference (if nothing aliases, by-reference passing of an immutable value is unobservable: state and prove that as a theorem of machine G so that the compiler may rely on it without analysis), and whether the language needs a move form | model theorem 500–2 000; a language form only if the theorem does not suffice (decision) |
| P2 | **The lock under contention (2026-11-13: on the plan).** The emitted FIFO ticket lock with wake-all is fair and provable but convoy-prone, and each handover wakes every waiter. Wake-one is INCORRECT for the emitted code (the kernel wakes an arbitrary waiter, a waiter that is not next sleeps again and nobody wakes the next ticket): it needs a re-wake chain, i.e. new code and a new proof. To settle with S7 (the wait strategy as a profile binding): spin-then-wait, a re-wake chain, or per-ticket wait words; each variant only with its proof under the same ticket order | design; 500–2 000 per variant |
| P3 | **Forms whose absence costs speed (2026-11-13: on the plan):** `while` (O18: today recursion with a fuel parameter) and slices/views without a copy (O6: today a substring or sub-array is a copy). Both are language decisions with a model part; with the low-level plan's bounded views a slice may be the same form | see O6, O18 |

### V — GabbroV (R2)

| ID | Item | Estimate |
|---|---|---|
| V0 | measurement of what the bridge carries: DONE by reading (2026-11-12, spot-checked by the lead). `stmtBody` (programmlogik/bruecke/Bruecke/Pflichten.lean) has three arms: store through a pointer, store to a table, call; with the trailing `return` that is 4 of 34 statement forms of machine G, none of the 22 block binders, and about 15 of 64 expression forms. `Stimmig` (Lauf.lean) further demands no `requires` beside `Held`, no reason channel, no invariant, no static. The `Body` model has forms for about 12 more statements but no values for bytes, floats, references, records or linear marks | done |
| V1 | the duties as a Lean TERM computed from the source, no printed duty file (design W3-M1, checked by the lead): `Pflichten src` (programmlogik/bruecke/Bruecke/Quelle.lean) already states the duties of a source text over `zuBody`/`meetsU`, `nutzer_aus_quelle` already derives premise (b) from it for every source text, and `vorlage` (Vorlage.lean) already prints the goal stub a user fills. V1 is what is left: a term-level stub in place of the printed one, the workflow written down, one witness. A printer of duty files (the deleted Rust tool's job) is NOT rebuilt: it would be a second register beside the computed statement | 400–900 / 0–1 / 3–8 |
| V2 | bridge extended to every Stage-0 form: about 30 statement forms, the binders, the remaining expression forms, and the `Body` values they need; the three costliest are loops with exits, locks with atomics, and foreign/fallible/indirect calls with reason channels. Calibration: the existing bridge has about 7 000 lines for the 4 forms it carries  Order by what makes the 61 functions of `stage0/proben-compiler` provable first (W3-M1): local bindings and assignment, statics, `if`/`else`, value calls, `narrow`, a call returned from a branch, `bool` values, `match` on option and tagged; these eight with their shared scaffolding are about 10 000–20 000 lines. `Stimmig` is violated by that source at once in three conditions (statics, a `bool` result, record parameters); loops with exits, locks and fallible calls are not used by it | 12 000–40 000 / 3–6 / 40–120 |
| V3 | (phase C, as the Lean work of C1) GabbroV written in Gabbro with its initial Lean proof (MACHINE-IR-PLAN step 2) | see C1; after R2 |

### A — goal theorem: fewer assumptions

| ID | Item | Estimate |
|---|---|---|
| A1 | foreign software only outside the address space, as pinned catalogue rows through a channel (process or guest, socket or pipe, lent region with a protocol), selected by name; the row supplies the service contract and no program writes one; outside questions are handle-based, atomic and carry an error channel, answers are historical data; a fault in foreign code delivers only wrong answers and never breaks a guarantee; `core/` carries no program-written environment contract and none of the premises `ForeignPflicht`, `CallSitePflicht`, `GutO`, `AxVertragO`; the same-address-space `extern fn` form exists only in the frozen `grammatik/` package | 2 500–6 000 / 2–4 / — |
| A2 | lift `RegLokal`: record register answers in the local replay like foreign answers (63 of 70 readable example registers have no carriers, **measured**; refusing them is no option) | 3 000–8 000 / 2–4 / — |
| A3 | float premise conditional (`GleitHw`) and satisfiable (`hardware_satisfiable`); Stage-0 `Runner.IR.Kern` without `extends Hardware` | 100–400 left / 1–2 / 1–3 |
| A4 | `ImBereichO` and `KernPlan` into the named list (c) or derived from `GutO` | 300–1 500 / 1–2 / — |
| A5 | (d) proved for Stage-0 images: start, clone, spawn success at the checked places (today `Senke.CloneAnswers` is a premise) | 1 500–4 000 / 0–1 / 10–20 |
| A6 | **Foreign code outside the address space (2026-11-25).** There is no same-address-space `extern fn` and no program-written contract: foreign code in both directions runs only outside the address space, attached through a channel to a pinned catalogue row selected by name — Gabbro calls outside code, and outside code enters through declared entries, only as the answers and arrivals the rows admit. The selected row supplies the service contract; the program never writes one. Every outside question goes through a handle the program owns with its preconditions checked in the same question, and every answer arrives with an error channel; an old answer is historical data. A fault in foreign code delivers only wrong answers through the channel and never breaks a guarantee: memory safety, race freedom, invariants and contracts keep holding. The same-address-space `extern fn` form with its frame, extents and warning exists only in the frozen `grammatik/` package | 2 000–6 000 / 1–2 / — |

### B — goal theorem: more conclusions

| ID | Item | Estimate |
|---|---|---|
| B6 | (phase B; closes after B7 image side and the B11 image lift) **image theorem** (R3), under the image gate of PERFECT-MODEL §8: an image run exists for every catalogue-conformant start, every admissible fair hardware history lifts to an image run, EVERY image run (fair or not) has `Verfeinert` (refinement with progress under fairness and bounds) against one ideal run, erased source effects are reconstructed in the ordered source trace, and `NI` holds for images with comparison-run existence; state reachability and `ZielFX` alone do not pass this row. Pieces: (i)=S6, (ii) thread-machine simulation, (iii)=S3, (iv)=A5, (v) IR process under TSO (`runner_tso` exists) refines W/GX — first a named premise, (vi) `layU` is `LayoutOk`, (vii) every image stop is a named stop of `FortschrittFX`, (viii)=A3. Stages: lock words as state (after S3), rely/guarantee simulation of one thread, process simulation and leg transfer | 30 000–80 000 / 3–7 / 150–400 |
| B7 | (model side: PERFECT-MODEL M8, phase A; image side: phase B, before B6 closes) liveness with spawned threads and the ticket lock (model side in PERFECT-MODEL M8; the image work uses B6's simulation foundations and finishes before B6 closes) | 3 000–8 000 / 1–3 / — |
| B8 | time without exceptions: declared costs and hold bounds in `Einheit` and (a) (K001/K002 into the model), hold-time theorem from `held`, per-pass bound for `forever` (`ForeverBinding` soundness), recursion by the measure | 4 000–10 000 / 2–4 / 5–15 |
| B9 | stack depth: S5, plus a NAMED stop instead of the logic code `abstieg` for recursion beyond the bound (Spec change) | 1 000–3 000 / 2–3 / 3–6 |
| B10 | missing legs: accumulator fold (C15, run-level history), ownership marks (C09, needs A1), arenas across the link, `Q` equal only on shared axioms in `GabbroZielVerbund` | 10 000–25 000 / 4–8 / — |
| B11 | (model side: PERFECT-MODEL M9P, phase A; image distribution lift: phase B, before B6 closes) **probabilistic statements (2026-11-14: on the plan; before: out of scope).** Safety already holds for every random outcome (a random number is one more oracle answer, and the goal quantifies over all answers); B11 adds QUANTITATIVE statements as a separate statement `GabbroZielProb` beside `GabbroZielVerbund`, reusing every safety leg. (a) Semantics: machine G/GX lifted to a Markov decision process — random answers drawn from declared distributions, the scheduler and every other oracle answer stay adversarial (statements hold for every scheduler and every non-random answer); measure theory from Mathlib. (b) A named hardware assumption for the random source (`ZufallHw`: declared distribution, independence of draws) in (c), never a proof obligation. (c) Statement forms: probability bounds on events of runs (`Pr[ereignis] ≥ p`), expected cost (`E[kosten] ≤ b`, building on `ZeitAb`), almost-sure termination and progress of randomized loops (randomized backoff, lock-free retry), and the security form needed by cryptography. **Adversaries are arbitrary, not only Gabbro programs (2026-11-14):** the adversary is any probabilistic oracle strategy (a Lean function over the interaction history, of unknown origin and code), quantified universally. Two forms: information-theoretic bounds against every adversary with a bounded number of queries (`∀ A, Adv(A) ≤ ε(q)`), and reduction-based bounds `∀ A, Adv_scheme(A) ≤ c · Adv_prim(B(A)) + δ(q)` where the hardness of the primitive is a named assumption in (c), like `RootNativeFloat.Hardware`; no claim depends on the adversary being written in Gabbro or being known. (d) The checker side: which source forms draw randomness (`random` binding call with a declared distribution); **the checker decides probability and expected-cost bounds exactly whenever the relevant state is finite** (probabilistic model checking over the rationals: linear equations / a linear program, computed by the checker and certified in Lean, 2026-11-14), refuses on infinite state, and only the undecidable rest remains user logic proved through GabbroProve. (e) The image theorem and the compiler preserve distributions, not only sets of runs (an obligation on R3/C9). Order: the image work uses B6's simulation foundations and finishes before B6 closes; B11 also depends on the B8 bounds; a design before the first line | 30 000–80 000 / 2–4 / — (uncalibrated) |
| B12 | **plain payloads of `publish`/`awaits` carried by the language (2026-11-14).** Today the hand-off of an unguarded PLAIN payload (a non-atomic cell ordered only by the release/acquire pairing of an atomic flag) is refused and NOT CLAIMED, because the goal reasons under DRF-SC with lock/carrier discipline. B12 extends the memory side of the goal to happens-before race freedom: `publishes { places }` / `awaits { places }` on the same atomic is a synchronizes-with edge; a plain write before the release and a plain read after the confirming acquire are ordered; `RennfreiBis` becomes race freedom relative to happens-before (locks, payload pairings and atomics), proved over W/GX; the existing pairing rules V001–V004 and V009–V011 become the checker side of that theorem; ring buffers and DMA descriptors without locks become admitted forms with the full guarantee set. Spec.lean diff (review gate) | 15 000–40 000 / 2–4 / — (uncalibrated) |
| B13 | **waiting bounds and starvation freedom (2026-11-14).** `GabbroZielWarten` becomes a statement about the emitted lock: the ticket draw and the waiter count become wait-free (`fetch_add` rows: x86 `LOCK XADD`, AArch64 `LDADD`, RISC-V `amoadd`) instead of `cas` loops; with the hold-time bounds of B8 and a scheduler bound (every ready thread runs within k steps: a named environment assumption for a hosted program, proved logic for the kernel's own scheduler), a waiting thread enters within (threads ahead) × (hold bound + handover); starvation freedom follows from FIFO order under weak fairness. Spec.lean diff (review gate) | 6 000–15 000 / 1–3 / — |
| B14 | **invariants inside a running writer (2026-11-14).** The invariant itself may be broken inside its writer (by definition); covered instead: (a) declared intermediate invariants (`invariant … during`), a weaker statement the checker decides at every statement of the writer, like a loop invariant; (b) interrupt safety: a same-core handler can observe the broken state only if it is not masked, decided by the checker; (c) the existing guarantee that no other thread observes the broken state stays. Spec.lean diff (review gate) | 5 000–12 000 / 1–2 / — |
| B15 | **information flow / non-interference (2026-11-14).** Security levels on types and places (declared, lattice), declassification only at declared release points; a two-run statement over G/GX: runs that differ only in secret inputs produce equal public observations (outputs, public memory, trace events) up to declassification; concurrency included (the scheduler and every oracle answer are the same in both runs or adversarial). Checker decides the flow rules; the theorem is generic for every program | 15 000–40 000 / 2–4 / — |
| B16 | **constant time (2026-11-14)**, on B15: control flow, memory addresses and the cost of every step are independent of secrets (`ZeitAb`-style cost and the access trace as public observation); the only hardware part is a named per-row assumption "this instruction's latency does not depend on its operands" in the target table, so the source statement itself is hardware-independent | 8 000–20 000 / 1–2 / — |
| B17 | **speculation safety, hardware-independent (2026-11-14).** Stated over a GENERIC speculative semantics that over-approximates every CPU: an adversarial predictor may mispredict any branch, any indirect target, any store-to-load forwarding, up to a declared window; speculative non-interference (B15 observations including speculatively touched addresses) holds for every predictor; the compiler inserts fences/masking where needed and proves it. A CPU's speculation lying inside the envelope is the only hardware fact, stated once for the envelope, not per CPU model | 15 000–40 000 / 2–3 / — |
| B18 | **isolation as a language guarantee, not program logic (2026-11-14).** Declared isolation domains (guests, processes, compartments) built from the authority model (L1–L3, L8): a GENERIC theorem for every program — code of one domain neither reads nor changes another domain's state except through declared channels (integrity by authority, confidentiality by B15); no per-program proof by the user | 10 000–30 000 / 2–3 / — |
| B19 | **real time (2026-11-14).** Cycle bounds instead of step counts: a named per-row cycle bound in the target table (the CPU is an assumption anyway), worst-case execution time per function and handler from `ZeitAb`, interrupt-latency bounds (masking windows from L7), and a generic schedulability theorem for declared periodic tasks (EDF / fixed priority). **Decided:** WCET = the step-cost bound × a uniform per-row cycle bound (finer per-function row sets later); periods and deadlines in abstract ticks; the checker decides the EDF / response-time arithmetic. Both B19 and B22 come after B8 | 10 000–25 000 / 1–3 / — |
| B20 | **linearizability of lock-free structures (2026-11-14)**: declared abstract specification and linearization points; a generic theorem that every concurrent history is equivalent to a sequential one of the specification; with B12 for the payloads | 8 000–20 000 / 1–2 / — |
| B21 | **memory bounds (2026-11-14: definitely; an unbounded heap must stay possible)**: per function and per run an upper bound on region/heap/arena use and on stack, computed and checked like `ZeitAb`, with the allocator contract — wherever a bound is declared or derivable (bounded regions, arenas with a ceiling, stack), also as a bound in the size of the input; OPEN regions (`Deklaration.offen`) without a ceiling stay admitted exactly as today, and for them the statement claims no bound (only what the provider gave), never a refusal | 4 000–10 000 / 1–2 / — |
| B22 | **crash consistency, hardware-independent (2026-11-14).** An abstract persistence semantics: writes to persistent places become durable only through explicit flush/fence steps, in any order the abstraction allows (so every medium within the envelope is covered); interruption is possible at EVERY step; declared crash invariants and statements of the form "if interrupted at point x, the persistent state satisfies P_x" are checked by the checker or proved as program logic; recovery code is ordinary Gabbro verified like any other. **Decided:** a separate statement `GabbroZielAbsturz` beside the goal that reuses the safety legs; crash invariants and P_x are decided by the checker in the decidable fragment, the rest is program logic. Design: `persistent` tables/statics, `flush`/`fence` statements, a ghost durable state, one named medium envelope (design file of the lead) | 12 000–30 000 / 2–3 / — |
| B23 | **no TOCTOU** — defined in [PERFECT-MODEL.md](PERFECT-MODEL.md) §4 and built as its step M10; counted in B24 | — |
| B24 | **one theorem: no error except logic and hardware** — the theorem, the model and its construction in `core/` (steps M0–M10 and M12; there is no M11) are defined ONLY in [PERFECT-MODEL.md](PERFECT-MODEL.md); this row holds no own version. The construction takes in the model side of every model item of this plan (the L rows, S8–S10, A1–A4, A6, B7–B22, B25–B46, C11, U2, F1–F7, the §0 forms, P1); their size counts only here, from PERFECT-MODEL §8 | 849 000–2 201 000 new |
| B25 | **availability of isolation domains.** A domain (B18) declares a budget — a share of cycles per period on its cores, a memory ceiling, a device bandwidth; `Local` refuses a budget set whose sum exceeds the platform's capacity. `BudgetsMet` (PERFECT-MODEL §2.1) is a conjunct of the fair part of `Refines`: every domain receives at least its share in every period and its memory up to its ceiling, whatever every other domain does. Built from the hold bounds (B8), the dispatch obligations (§3.7) and real time (B19); model side in M8 | counted in B24 |
| B26 | **erasure of secrets.** `Erasure`, a conjunct of `gabbro_ni`: at every low event the whole architectural state without the storage of live secrets is low-equal in two compared runs, so an attacker reading the entire machine learns nothing about ended secrets. The `Impl` step that ends a high value's lifetime overwrites its storage; the program writes no erasure, and the image gate forbids a pass that removes it. Architectural state only; microarchitectural copies as far as B16/B17 cover them. On B15; model side in M9 | counted in B24 |
| B27 | **leak freedom.** `LeakFree`, the fifth property of `gabbro_safety`, stated over `Impl`: an ended context holds no linear resource it did not hand over, return or put into quarantine; at the end of a run every resource is back with its provider or in quarantine. From linearity and the typestates of L2 and L13; model side in M7S | counted in B24 |
| B28 | **the same behaviour on every target.** The corollary `gabbro_portable` (PERFECT-MODEL §2.3): for a program whose rows are target-neutral, two runs on any two targets with the same outside answers and the same resolutions of the choice points of `I` have the same ordered effects. From `gabbro_goal` and `I.Determined`; model side in M12 | counted in B24 |
| B29 | **sequential consistency for race-free programs.** The corollary `gabbro_sc` (PERFECT-MODEL §2.3): a program whose atomics are all `seq_cst` refines an ideal run whose RC11 witness is an interleaving. From race freedom and the DRF-SC theorem of M3; model side in M12 | counted in B24 |
| B30 | **live update of modules.** `update module h to bytes with migrate else kept` (LOW-LEVEL-SYNTAX-PLAN §4.9): every handle back, a grace period, the state migration `migrate` (an ordinary function whose `ensures` are the new module's invariants, decided by the checker), new code published and new handles returned in one step of `I`; on `else kept` the old module stays loaded with its handles. The linking theorem covers every load, update and unload order of genuine modules, so every guarantee holds across an update; model side in M6L | counted in B24 |
| B31 | **only hardware rows are premises of safety.** Every theorem quantifies over `HardwareCore` (PERFECT-MODEL §2.4): refinement of `I`, the legs, the six safety properties, NI, erasure and time isolation hold while every environment party (outside software, firmware services, guests, network peers, confined devices) breaks its row — answers anything, never answers, changes shared memory while it is read, enters in any order. Only progress needs the environment rows, named as the premise of its leg. The compiler's boundary code (own stack, declared arguments only, single copy of shared input, registers cleared on exit to foreign code) is the only run-time cost, at foreign boundaries only; model side in M10 and M12 | counted in B24 |
| B32 | **optional protection against hardware faults.** `fault envelope` selects a catalogue row with the platform's fault model; `protected(detect | correct | authenticated)` on types, variables, buffers (regions), heaps (allocations and allocator state), functions and blocks (redundant execution: twice compared, three times voted); every protected read and redundant comparison has an `else fault` channel, refused without one. `gabbro_faults` (PERFECT-MODEL §2.5): under every fault schedule within the envelope that hits only the protected part, every run refines an ideal run in which the program sees the written value or takes `else fault`; `authenticated` detects any corruption up to `2^-k` (with B11). Fully optional, cost only where written; storage covered by ECC hardware with synchronous reporting needs no software code. Model side in M2, M6F and M9 | counted in B24 |
| B33 | **accelerators under the goal theorem.** GPU, NPU and DSP code written in Gabbro (L19), checked by the same checker and compiled through GIR; the program drives the accelerator itself (address space, rings, dispatch, completion), the compiler only compiles kernels; tensor, ray tracing and texture units are GIR cells; every guarantee of `gabbro_goal`, `gabbro_ni` and `gabbro_safety` covers the kernels and the drivers that dispatch them; the accelerator's execution, memory spaces, scoped memory model and MMU are catalogue rows. Model side in M6A; compiler side C12 | counted in B24 |
| B34 | **protocol conformance across programs and machines (session types).** `protocol P { … }` declares the sequence of messages of a channel; endpoints `chan<P>` are linear; `send`, `recv`, `choose`, `offer`, `close`; the checker decides that each endpoint follows its protocol and that two connected endpoints are dual. `gabbro_compose` (PERFECT-MODEL §2.6): two accepted programs connected by dual endpoints, on one machine or on two, form an accepted composite, so every guarantee — deadlock freedom across both included — holds for the pair; a peer that is not a checked Gabbro program is an outside party under §2.4. Model side in M6F | counted in B24 |
| B35 | **deterministic parallelism.** `parallel for i in a..b { … }`, `parallel { … } and { … }` and `reduce(op)` with an associativity clause (decided); the checker decides that the branches write disjoint places, use no atomics and make no outside choice. `gabbro_deterministic` (PERFECT-MODEL §2.6): two runs with the same outside answers reach the same state at the end of every such block, on every schedule and every target. Model side in M6F | counted in B24 |
| B36 | **cryptographic hygiene.** Types `key<purpose>` (purposes never mix), `nonce` (linear: used at most once per key, from a counter or a random row), MAC and signature comparison in constant time (B16), keys high (B15) and released only through `wrap`, the algorithm a compile-time choice or one of a declared allow-list, never an outside answer. `CryptoHygienic` is the sixth property of `gabbro_safety`. Model side in M6F | counted in B24 |
| B37 | **remote attestation up to the goal theorem.** `measure` steps of the boot chain (L4) record the image's hash in an attestation row (TPM, DICE, SEV-SNP, TDX, CCA); `attest(nonce) else unsupported` returns a quote. `gabbro_attested` (PERFECT-MODEL §2.6): a quote that verifies against the hash of the image the verified compiler made from source `a` (C10) and an attestation row that holds imply that the attested machine runs that image, so `gabbro_goal` holds for it. Model side in M6L | counted in B24 |
| B38 | **migration of persistent data.** `persistent table T version 2 migrate from 1 with f`: the migration is crash-atomic under the persistence envelope (B22) — after any crash the durable state is the old version or the new one, each satisfying its crash invariants; `f`'s `ensures` are the new invariants, decided. Part of the crash-consistency statement. Model side in M9 | counted in B24 |
| B39 | **every configuration accepted.** `Accepted E` decides `Local` for EVERY configuration of `E`'s declared flags (L14), symbolically over the configuration space, so no configuration that is never built can hide an error; a build of any configuration has the whole promise. Model side in M5 | counted in B24 |
| B40 | **differential privacy.** A data source declares a privacy budget `ε`; a release from high data goes through `release private(ε') with noise …` with a draw from a random row; the checker decides the composition (the sum of the releases of a source stays within its budget). `gabbro_dp` (PERFECT-MODEL §2.6), over the probability semantics of M9P: the low outputs are `ε`-differentially private in each source. Model side in M9P | counted in B24 |
| B41 | **time protection between domains.** `domain a isolated in time from b { colors …; slice …; }` with core scheduling of SMT siblings (one domain per core at a time; same-domain threads use all siblings) and `switch to domain b with time protection` (LOW-LEVEL-SYNTAX-PLAN §4.21): every piece of shared microarchitectural state the rows name is partitioned (cache colours, way partitioning, bandwidth regulation) or flushed at every switch; the switch takes a fixed time; interrupts of the other domain are deferred; domains sharing unpartitioned interconnect never run at the same time. `TimeIsolation`, a conjunct of `gabbro_ni` (PERFECT-MODEL §2.1), over a timing semantics in which every unhandled shared state may change every duration: nothing `b` observes, its clock reads included, depends on `a`. Cost only for domains declared isolated in time. Model side in M2 and M9 | counted in B24 |
| B42 | **confinement of components (supply chain).** `gabbro_confined` (PERFECT-MODEL §2.6): every effect a module, library or function commits uses only authority it was passed, created itself or received through its declared imports, so a hostile dependency reaches no network, file system, device or foreign memory it was not given. Over `Impl` runs, like `gabbro_safety`; no new form. Model side in M7S | counted in B24 |
| B43 | **a small trusted language definition.** Every surface form is translated by `Elaborates` into the base calculus `Base`, a structured kernel AST of 60 to 100 primitive constructs without pcs or temporary slots, executed by one machine (PERFECT-MODEL §3.1); the pc-based runtime instruction machine of `core/` is an untrusted implementation layer below it with the proved translation `exec_refines_base`; only base constructs have `Impl` rules, error steps, unit decompositions and mover proofs, and a surface form has no semantics of its own. Every base construct is defined a second time by an independent denotational semantics `Den`, and `impl_den` proves both equal. Trusted remain the Lean kernel, the hardware rows, and the goal statements with the base calculus, the translation rules and the grammar. Model side in M4 and M6 | counted in B24 |
| B44 | **memory integrity under hammering.** A memory row states that memory holds what was written only with a named defence (LOW-LEVEL-SYNTAX-PLAN §4.22): `defence hardware` (DDR5 per-row activation counting or refresh management with a stated threshold, or ECC with reported errors and a stated hammer bound) or `defence guard rows n` with the DRAM address mapping and blast radius as rows, where the checker decides that the program's frame allocator keeps at least `n` rows between rows of different domains. DRAM without a defence has no selectable row. Cost: none with the hardware defence, the guard rows otherwise. Model side in M2 | counted in B24 |
| B45 | **checking the statements themselves** (PERFECT-MODEL §2.7): an independent reference machine `Ref` with every safety property, `LowObservation` and `Erasure` defined a second time and `properties_agree`; proved implications into the textbook definitions (spatial and temporal memory safety, C11 data-race freedom, termination-insensitive noninterference); `ConjunctNonEmpty`, a refused program violating exactly each conjunct of each property, leg and clause kind. M3 adds the axiomatic hardware memory models x86-TSO, AArch64 and RVWMO from their published definitions, the proved soundness of the RC11 lowering to each, and the published litmus outcomes as theorems. Model side in M3 and M7S | counted in B24 |
| B46 | **a trusted base of at most 8 000 lines (doc comments included, proofs excluded) for every guarantee** (PERFECT-MODEL §2.7, §7): every guarantee is defined over the small reference machine `Ref` only; `impl_refines_ref` proves every run of `Impl` to correspond at every cut to a `Ref` run through the trusted abstraction `toRef`, so `Impl`, `Base`, `Den`, the translation rules, the full grammar and the full memory model are trusted only for the functional meaning of the language (tier 2), never for a guarantee; the statement inputs from the source text are read by the small `PolicyParse`; a guard counts the trusted closure per tier and fails tier 1 (Lean kernel aside) above 2 000 lines. Hardware stays its own tier: no CPU is verified. Model side in M1 and M7S | counted in B24 |

### C11 — non-emptiness in the statement

| ID | Item | Estimate |
|---|---|---|
| C11 | part of `Spec.lean`: a non-degenerate unit meets all premises jointly and has a non-trivial run (possible without a float instance through `GleitHw` and `n1E_gabbro`) | 200–800 / 1 / — |


### L — the low-level model (R4; LOW-LEVEL-SYNTAX-PLAN)

**Low-level is built as step M6L of [PERFECT-MODEL.md](PERFECT-MODEL.md) §8, on the same level as every other
form:** every low-level form is a constructor of the reference AST (`core/Core/Ast/`, steps M1 and M6L) and of the
core inductives, with a `Bezeichnet` rule, an `I` rule, a compatibility lemma and an `_erfuellbar` lemma; there is no
separate low-level layer. The rows below give the content and the sizes; their order is PERFECT-MODEL's.

Built in the frozen model (as layers beside machine G, not connected to it): addresses and an authority ledger,
boot hand-over (`Niedrig/Authority`, `Niedrig/Boot`); first parts of L2 (register contracts), L3 (byte capabilities
with initialisation), L4 (neutral architectural state), L5 (entry frame descriptors with refusals), L6 (translation
regime: walk, map, unmap, protect, aliases), L7 (per-core masks, priority nesting). They serve as material for the
constructs of LOW-LEVEL-SYNTAX-PLAN §4; none is a finished row. Owed for each row: the simulation by machine-G steps,
the `Akzeptiert` checks and the no-bypass theorem, then parser/exporter.

Lean model, parser/exporter and checker only; never Stage 0, the runner or GabbroV, which keep refusing these forms.
The low-level forms are part of "all syntax in the model" and therefore of the compiler's start condition. No
`unsafe`, no instruction text, no instruction-shaped interface; GIR is the compiler's and the model's business;
boot code is user code from whatever boundary is chosen, down to the 16-bit reset state. The kernel proper compiles
from the same source on every target; only the platform unit (registers, addresses, environment interfaces)
differs. Authority is held, never looked up: a computed address selects inside a region or device space the code
holds. The designs are in §4 and the plan.

| ID | Item | Estimate |
|---|---|---|
| L0 | the `Spec.lean` diff that brings the low-level assumptions into premise (c): the closed LOW-LEVEL ASSUMPTION LIST of the `Spec.lean` header; the extension of G/GX by the per-core architectural state and the replay of the goal proof over it; the named assumptions `ResetState`, `BiosHandoff`, environment interfaces, non-maskable and debug/performance delivery in `IrqDelivery`, `VirtUnit`, `Iommu`, `SecureUnit`, device contracts with their DMA clause (proved where an IOMMU exists), `Hardware T` per microcode revision | 15 000–40 000 / 2–4 / — |
| L1 | canonical model of authority: `address<S>` as inert data of the space's width with free arithmetic (overflow of the width takes a failure channel); raw memory owned as regions from the arrival contract (`split_at`, `split_pages`, `merge`, `view as T`, `address()`), the device space handed over the same way; `r.at(a, n) else outside` selects inside a held region by any computed address, a number alone never yields a region; the ledger (live spans, space, permissions, class, ownership, epoch) as machine state and checker typestate, not a user value; generic preservation; `_erfuellbar` lemmas with a real write | 8 000–20 000 / 3–5 / — |
| L2 | devices: one syntax for MMIO and I/O ports (`device d at … registers { … }` in the platform unit); `device at a len n as L in io else not_owned` at any computed address, split off the held device space, so a device value never overlaps memory or another device value; every device answer validated once before use (S9, A6); access shapes `store64`, `enqueue64`, `atomic128` (with an `else` channel) and `consume` (read-to-clear, never repeated or merged); register reads, writes, fallible reads and transitions over the lifted `RegLokal` (A2); device authority as a linear value; device views a memory class that RAM views refuse; DMA: `dma_addr` layout fields writable only with a `dma<r, d>` value from `lend r to d`, `enable dma d` as a construct-managed bus-master control (group attached with an IOMMU; checked device identity and complete DMA fields without one), `take back` after a declared quiescence or into quarantine, taken-back regions without typed content until decoded, peer-to-peer DMA as a lend of a device region, generated cache maintenance by the device's declared coherence; memory shared with a running device (rings, completion queues) only through `copy from shared` with the once-per-invocation rule of B23; **driver conformance:** the device protocol is a declared contract of the device (hardware side, named in (c)); that a driver follows it is program logic, proved through GabbroProve | 12 000–30 000 / 1–3 / — |
| L3 | raw byte access below the type level, in hosted programs and in the kernel: byte capabilities with value flow (C01), grant generations (C08) and loans (C09); typed views over bytes need representation, endianness and layout proofs; uninitialised bytes are written before they are read | 6 000–15 000 / 2–4 / — |
| L4 | execution states and transfers: `state S { width 16/32/64, privilege, translation, guards }`, code items `in S`, `jump` (same state, no return), `jump long … into S with space stack` (any state change below user privilege, one atomic G step with mapped target code and stack, interrupts masked), `wait for interrupt`, `stop core`, `cpu.has(feature)`, `cpu.cycles()`; the neutral per-core state (width, privilege, active space, mask, priority, vector table, per-core base, extended state, run status); refusals for states a target lacks; suspend and resume: `suspend system resume at f`, `suspend core resume at f`, resume arrivals in `ResetState`, a system suspend protocol quiescing cores and DMA, a global resume generation, device state retained/lost/unknown per device, lost or unknown device values in the `reset` typestate after resume (§4.13); the proved transition protocol of `jump long` over every intermediate state; address width per space, separate from operand width; the capability descriptor `cpu.caps`; `cpu.update microcode` against per-revision catalogue rows | 16 000–40 000 / 3–5 / — |
| L5 | entry and exit frames generated from `entry` declarations: interrupt, exception, system call, thread switch and first entry of a thread, ONE generic theorem per frame kind; the vector table (IDT with IST stacks, VBAR table, `stvec` table) generated from the declarations; per-core base kept and swapped by the frames (`swapgs`, `tpidr_el1`, `tp`/`sscratch`); the full extended register state (XSAVE size from `cpu.has`, FP/SIMD/SVE, F/D/V) saved on thread switch; `backtrace(into buf)` from generated frame descriptors, allowed in every entry kind (§4.15) | 16 000–41 000 / 2–4 / — |
| L6 | address spaces: `space.new`, `map`, `unmap`, `protect`, `activate` with the table format as compiler knowledge; memory kinds `normal`/`device`/`write_combining`/`uncached` at `map`, large pages chosen by the compiler, `target.page_size` instead of literals; `unmap` returning a revocation token and `flush(token)` as the generated shootdown to every possible user of the space (users and mapping generation tracked, PCID/ASID and global entries handled) with the theorem "no core translates the range by an entry of an earlier generation"; only `flush(token)` returns the frames; two aliases share one physical identity; reuse and revocation under quiescence; the unit itself is the named assumption `Mmu` | 14 000–36 000 / 2–4 / — |
| L7 | interrupts beyond `KernPlan`: scoped `interrupts off { }` and `priority at least p { }` per core, re-entry, nesting, `send interrupt v to core k`; the architectural interrupt controller and the per-core timer as constructs (`route line l to core k priority p`, generated end-of-interrupt, `timer.at`/`timer.after`); `nonmaskable`, `machine_check` and `fatal` entries on their own stacks with lock-free code only (no lock, wait or allocation), not blocked by the ordinary mask and delivered as the manual specifies, blocking rules and terminal outcomes included (`IrqDelivery`); an entry kind the platform lacks is refused; debug and performance units: `watch`, breakpoints on code points, `step` of a thread, guest or vCPU, `counter.start(event …)`, their trap entries, slots saved in frames (§4.14) | 14 000–35 000 / 2–4 / — |
| L8 | user-mode guests: `enter guest g`, `entry syscall`, the isolation boundary of an unverified or separately verified guest (C12), system-call contracts PROVED by the kernel as ordinary program logic; guest memory only through `copy from guest … else fault` / `copy to guest … else fault` (each byte loaded at most once per entry invocation, enforced by an affine read capability per syscall argument (B23 T2), so a second copy of the same bytes is refused, validation on the private copy, no snapshot or cross-invocation consistency claimed; a fault returns the number of bytes copied; generated recovery table; user-access guard open only inside the copy); no guest contract, cost or termination claimed; grants: `grant device` (ports as a region of the row's `port` space), `grant cycles`, `grant register … to guest g`, a DMA-capable device only with IOMMU attachment (§4.16) | 20 000–52 000 / 3–5 / — |
| L9 | the kernel as its own runtime: premise (d) (`Laufzeit.lader/start/einmal`, spawn) derived from the kernel's proved start, `start core k at f(args) stack t` (neutral; lowered to INIT–SIPI plus the platform's 16-bit arrival code on x86-64, to PSCI `CPU_ON` or SBI `hart_start` elsewhere) and scheduler instead of assumed; stacks sized by B9. In the first kernel the threads of the goal theorem are the per-core roots and the declared interrupt handlers; the kernel spawns no Gabbro thread, user processes are guests (L8); spawning kernel threads later needs the refinement "the scheduler implements spawn and switch" | 8 000–20 000 / 1–3 / — |
| L10 | parser, exporter, checker (typestate of state, regions, devices, lent and quarantined regions, services, module handles, masks), obligations; refusals by name for everything unmodelled; no assembly bodies, instruction strings or instruction-shaped functions exist; the reserved words `asm`, `prim`, `raw` and `entrust` are refused (`N594`–`N597`) | 25 000–50 000 / 2–4 / — |
| L11 | positive and negative validation set of the low-level plan §7 (reset to kernel through `jump long`, BIOS and UEFI boundaries, RAM write/read, activate/flush, interrupt entry/return, NMI, second core, guest copy, environment exit, a device at a computed address, DMA with and without an IOMMU, quarantine, a module loaded, updated and unloaded, generated code; forged region, wraparound, stale epoch, alias, wrong state, `jump long` to unmapped code, bad stack, lock in NMI, double guest fetch, service after exit, missing flush, device through a RAM view, undeclared register, a number in a `dma_addr` field, reuse of a quarantined region, raw bytes made executable, `unload` with a live handle) | 5 000–14 000 / 1 / — |
| L12 | environment interfaces: `environment E abi A { fn … requires … ensures …; }` for firmware services (UEFI, PSCI, SBI, and BIOS services in real mode — `read_sectors`, `memory_map`, `enable_a20` — which the 16-bit loader boundary needs from the start); service values only from an arrival contract, never from an address; generated foreign calling convention; linear end of service (`exit_boot_services` consumes `uefi`, its memory becomes kernel regions); resident firmware (SMM, UEFI runtime services, EL3 or M-mode firmware) declared with a rely contract over its asynchronous entries, the memory it may touch and its time; contracts as pinned catalogue rows (A1, A6) | 6 000–17 000 / 1–2 / — |
| L13 | images and code: `image … format uefi / boot_sector / flash` with entry and placement (`place … below 0x10_0000 aligned 4096`), headers written by the compiler, loader statement and `LayoutOk` proved from the declaration; `make executable c` over a code value (region becomes read-only executable, instruction caches synchronised) whose producers are the image record and `load module`; modules at run time: interfaces, `load module bytes as I else malformed` (format and interface descriptor only) with linear handles, `unload` after all handles and a grace period, `update module` with a checked state migration (B30); `rerandomize code with seed … else busy` (optional re-arrangement of the program's own code at run time, threads switched at safe points through the stack maps, execute-only mapping where a row offers it; C14); genuineness of the bytes is program logic (`Genuine`, PERFECT-MODEL §2.1); the linking theorem (a program and any set of genuine modules accepted against one interface, in any load, update and unload order, form an accepted program); generated code loaded the same way; bytes not established as genuine run in their own domain; foreign CPU code as a guest or in a Gabbro emulator | 24 000–61 000 / 2–3 / — |
| L14 | compile-time selection: `if ( flagcond ) then { … } [else { … }]` at item, statement and expression level; declared flags (`flag n: bool = …`, closed enums) and built-in flags (`target.arch`, `target.width`, `target.page_size`, `platform`, `image`, profile entries); `configurations { … }` in the main unit; selection before `Akzeptiert` as a total function on units with the commutation lemma and `ct_select_erfuellbar`; the checker checks every declared configuration and refuses dead branches, run-time values in the condition and flags in a run-time `if`. A general form: Stage 0's front end may adopt it, as only the selected unit reaches G | 2 000–6 000 / 1 / — |
| L15 | hardware virtualisation (LOW-LEVEL-SYNTAX-PLAN §4.11): `state … privilege hypervisor`; guest-physical spaces (stage 2) with `map`/`unmap`/`protect`/`flush`; `vm.new(space, intercept { … })` with the control structure as compiler knowledge; vCPU register files as values; `enter vm v vcpu c` returning a neutral `vm_exit`; `inject interrupt` and the virtual interrupt controller; `copy from vm`/`copy to vm`; `assign device d to vm v` through the IOMMU; VMX and SVM both lowered on x86-64, chosen at `vm.new`; nested guests after the single-level case; the isolation theorem for unverified VMs under the named assumption `VirtUnit` | 26 000–65 000 / 4–6 / — |
| L16 | IOMMU (LOW-LEVEL-SYNTAX-PLAN §4.12); its configuration (which group is attached to which space, which regions are mapped) is the image's logic (b) under the language's checks, only the hardware behaviour is the assumption `Iommu`: DMA spaces with `map`/`unmap`/`protect`/`flush` (completion-waited, ATS included), `attach group g to s` for an isolation group from discovery (requester and PASID identities owned, blocking domain before attachment, ATS off unless the endpoint is declared trusted, PRI answers carry the generation), interrupt remapping, `lend` and a `take back` that revokes, invalidates and drains before it returns the region and puts it into quarantine on timeout, `entry dma_fault`; VT-d, AMD-Vi, SMMUv3 and the RISC-V IOMMU as lowerings chosen by discovery; the theorem "an attached device touches only regions mapped in its space" under the named assumption `Iommu`, which removes the DMA clause of the device contracts wherever an IOMMU exists | 12 000–31 000 / 2–4 / — |
| L17 | secure worlds and the monitor (LOW-LEVEL-SYNTAX-PLAN §4.17): `privilege machine` with a world attribute (EL3/TrustZone, M-mode with PMP, x86 SMM), `entry monitor_call`, `return to world w at f`, `protect physical r for world w`; `resume world w with saved` (checked transformation of the saved context; x86 SMM as its own 16-bit arrival state left only by RSM), `protect physical` with DMA masters covered by IOMMU, IOPMP or TZASC; `provide environment E` so that PSCI, SBI or a UEFI subset written in Gabbro proves its services and the kernel above loses those environment assumptions; named assumption `SecureUnit` | 12 000–32 000 / 2–4 / — |
| L18 | hard timing (LOW-LEVEL-SYNTAX-PLAN §4.18): `wait at least d` and `wait until t` (lower bounds under `ClockRate`), `timed core within d else late { … }` (an upper bound proved from the emitted code under `RowTiming` (B19's per-row cycle bound plus declared latencies), with the end-of-block clock check that takes `else late`, so no contract or memory guarantee depends on timing); a time semantics of G for timed blocks beside the step count `ZeitAb`; per-row cycle bounds and per-kind/per-register latencies in every target table and platform unit, measured by M | 14 000–36 000 / 2–4 / — |
| L19 | accelerators (LOW-LEVEL-SYNTAX-PLAN §4.20, MACHINE-IR-PLAN §4.4): the compiler compiles `kernel fn … over grid(…) group(…)` into `accel_code<K>` and lays out `kernel_args<K>`; everything else is driver code of the program — the accelerator address space with `map` and `accel<r>` values, rings, dispatch packets as layouts whose fields accept only matching `accel_code<K>` and `kernel_args<K>`, doorbells, completion fences as checked device answers with `else hung`, quarantine and reset; kernels with lane, group and grid indices, memory spaces `global`, `group`, `private`, `constant`, barriers only in uniform control flow, subgroup operations, scoped atomics under the accelerator's scoped memory model (a row); special units as GIR cells: `mma` (tensor and matrix cores), ray tracing (`ray.intersect_box`, `ray.intersect_triangle`, `ray.traverse` over a declared BVH layout, `hits.reorder`), texture sampling; race freedom, bounds, time, isolation, NI and erasure decided as for CPU code. Model side in M6A (B33) | 60 000–160 000 / — / — |

### C — the compiler on GIR (MACHINE-IR-PLAN §12, PLAN-SELF-HOSTING revised)

| ID | Item | Estimate |
|---|---|---|
| C1 | GabbroV in Gabbro (V3) with its initial Lean proof, including the duty rules and the generic bridge of every low-level construct (LOW-LEVEL-SYNTAX-PLAN §4.19), complete before the duty proofs of K5 and K8 | 30 000–70 000 Lean, plus Gabbro sources |
| C2 | `gir_sem`, base cells, `tile_ok`, `encode_inj` (Lean, may start after R1) | 8 000–20 000 |
| C3 | `lower_ok` for the Stage-0 fragment, then form by form | 15 000–40 000 |
| C4 | one small target table, `TargetOk`, emitter shape contract, M for the base cells, first measured CPU run | 8 000–20 000 |
| C5 | one medium pass proved with GabbroV (GVN with per-region memory) — the measurement that sizes all other passes | 3 000–10 000 |
| C6 | location assignment, scheduling, idiom cells, optimisation passes, further tables (AArch64 first), vector cells; privileged and boot cells after L | sized after C5 |
| C7 | the compiler's own Gabbro sources (front end, checker fold, lowering, passes, emitter), (comes later) | later, in Gabbro; not estimated (2026-11-23) |
| C8 | performance: ≥ 100 % of the faster of `gcc -O3`/`clang -O3` per workload class and ISA (2026-10-25) | later, in Gabbro; not estimated (2026-11-23) |
| C9 | (phase C) the image theorem for the compiler's own images, under the same image gate as B6 (PERFECT-MODEL §8): concurrent `lower_ok`/`emit_ok` (thread machine over GX, lock refinement, stop mapping, layout, start), reusing the G side of B6, with privileged and entry cells | 20 000–50 000 |
| C10 | (phase C) **no trusting-trust attack.** The compiler's output is a function of its source and its diversity seed (C13; proved, also for the concurrent passes of C9: the image is independent of the thread schedule). Stage 0 compiles the compiler's sources into B₁, B₁ compiles them into B₂, B₂ into B₃, all with one recorded seed; by C9 every Bᵢ from the second on refines that one function, so B₂ = B₃ byte for byte is a theorem, and the deployed compiler contains nothing but its compiled sources. Anyone can rebuild the chain and compare the bytes; hidden code could only sit in what runs Stage 0 (the Lean toolchain and the runner), which is the trusted base | 3 000–8 000 |
| C13 | (phase C) **diversified images, with the distribution proved** (MACHINE-IR-PLAN §5). Every image is built with a diversity seed that permutes function and block order, data placement, stack slots, location assignment and row choice among equal-cost options and inserts seeded padding, never touching a declared layout; release builds draw the seed, debug builds use seed 0. `gabbro_diverse`, over the compiler and the model, with four parts: (a) **same behaviour**: for every source and every two seeds both images refine the same `I`; (b) **the seed is the only source of variation**: the image is a function of source and seed alone (no clock, path, environment or thread schedule enters, also for the concurrent passes), so the layout's distribution is exactly the image of the seed's distribution; (c) **several sources**: the seed is the XOR of the draws of every selected random source — hardware generators read directly by the compiler (`RDSEED`/`RDRAND`, `RNDR`, the RISC-V entropy source, a TPM), each a hardware row with its draw law — plus any further input (an environment source, a seed the user supplies); the seed is uniform as soon as ONE of them is uniform and independent of the others, whatever the others are, even chosen adversarially without seeing that one; (d) **placement bound**: for every function, block, global and stack slot not fixed by a declared layout, and every fixed address or offset, the probability that the image places it there is at most `2^-k` for the declared entropy `k`, proved for the compiler's seeded choice functions (a uniform shuffle from seed bits, uniform padding) over the probability semantics of B11. C9 and C10 hold for every seed (C10: `B₂ = B₃` for equal seeds) | 12 000–30 000 |
| C14 | (phase C) **re-randomisation at run time** (MACHINE-IR-PLAN §5, LOW-LEVEL-SYNTAX-PLAN §4.9): images that carry their cells, relocation table and stack maps; the relinker that builds a new arrangement from a fresh seed; the switch of every thread at its safe point (return addresses, function values, vectors, entry tables) proved to carry each state to the corresponding state of the new arrangement, as `update module` with the identity migration; every new arrangement satisfies C13 (same behaviour, placement bound `2^-k` independent of earlier arrangements); execute-only mapping where a row offers it | 5 000–12 000 |
| C12 | accelerator targets: GIR kernel functions, SIMT as vector code, space classes and scoped events, matrix, ray tracing and texture cell families (MACHINE-IR-PLAN §4.4); `lower_ok`/`tile_ok`/`emit_ok` instantiated for GPU tables (AMD RDNA/CDNA and Intel Xe to bytes; vendor-compiler families through their named environment row); M as kernels on the accelerator | 25 000–70 000 |

### K — kernel ready (R5)

| ID | Item | Estimate |
|---|---|---|
| K1 | freestanding profile and image formats of L13: UEFI PE/COFF, 16-bit boot sector, flash image with reset vector (emulator), no host runtime, no implicit loader; the loader statement `Laufzeit.lader` proved from the image layout and `LayoutOk` | 4 000–10 000 Lean |
| K2 | GIR cells for every low-level construct and their x86-64 rows, including the 16- and 32-bit rows and the state transitions of `jump long`; `TargetOk`; M for these rows on a bare-metal measurement image (user-mode M cannot run them) | 45 000–125 000 Lean (a cell and a generic lowering theorem per construct, 86 constructs, LOW-LEVEL-SYNTAX-PLAN §4.19, plus the x86-64 rows); harness 2 000–5 000 Gabbro |
| K3 | the x86-64 lowering of the constructs, proved once (generated descriptor and interrupt tables, paging format, shootdown, guest copy, extended state, foreign UEFI calls), and the x86-64 PC platform unit in Gabbro: registers, addresses (interrupt controllers, timer, serial ports, arrival page), arrival states, the UEFI environment interface and the 16-bit further-core arrival code | 10 000–25 000 Lean; platform unit 1 000–3 000 Gabbro |
| K4 | start of further cores through `start core` (L9): on x86-64 INIT–SIPI and the platform's 16-bit arrival code, written in Gabbro, placed below 1 MiB (L13) and ending in `jump long` into the kernel state; no generated blob, no assembly text | 2 000–6 000 Lean |
| K5 | the witness kernel, written in Gabbro: boot from the 16-bit loader boundary (`BiosHandoff`, through `jump long` 16→64) and from UEFI with the SAME kernel source, memory authority, translation with shootdown, interrupts with a timer and an NMI handler, two cores, one user-mode guest, one system call with guest copies; proofs of its duties through GabbroV. A reset-vector boot (`ResetState`) runs on an emulator platform | 3 000–8 000 Gabbro; proofs 5 000–15 000 Lean |
| K6 | AArch64 and RISC-V 64: their rows, lowerings and platform units, running the SAME kernel source; the measure of neutrality: the kernel-proper diff between the three targets is zero lines, the platform units differ only in registers, addresses, arrival states and environment interfaces | 20 000–50 000 Lean; platform units 2 000–6 000 Gabbro |
| K7 | the compiler compiles itself natively; the runner and its proofs leave the trust path and the tree (history in git) | after C7 |
| K8 | the witness hypervisor and firmware: the witness kernel hosts one VM that boots from its own 16-bit reset under stage 2, with every exit kind, interrupt injection and one device passed through behind the IOMMU; DMA of the kernel's own devices through IOMMU spaces; suspend and resume once; on AArch64 or RISC-V a PSCI/SBI monitor written in Gabbro boots the same kernel. Rows: VMX, SVM, VT-d and AMD-Vi in K2; EL2, the H extension, SMMUv3 and the RISC-V IOMMU in K6 | 6 000–15 000 Lean; 3 000–8 000 Gabbro |

### E — satisfiability lemmas instead of witnesses (2026-11-19)

No witnesses anywhere; one proved satisfiability lemma `NAME_erfuellbar` per premise bundle, reused by every theorem
over it, and one for every new language form (AGENTS.md §3). Measured 2026-11-19: 444 theorems with Prop premises had
a witness (median 7 lines, but 89 % of the 118 900 witness-module lines were fixtures); theorems whose premises are only
equations or quantifiers need no lemma. Bundles, by the premise predicates they share:

| ID | Bundle | Theorems | State |
|---|---|---|---|
| E1 | goal premises (`GutO`, `StartGut`, `StartExklusiv`, `RegLokal`, `AxEnsLokal`, `AxVertragO`) | ~31 | DONE: `gabbro_ziel_erfuellbar` (`Zielsatz/Kern/Erfuellbarkeit.lean`) |
| E2 | atomic goal (GX rely, `NutzerPflichtA`) | ~10 | DONE: `gabbro_ziel_atomar_erfuellbar`, `gabbro_ziel_atomar_schwach_erfuellbar` (`Zielsatz/Atomar/Erfuellbarkeit.lean`) |
| E3 | ownership (`Owner*`, `Frame`) | ~22 | DONE: `owner_erfuellbar`, `owner_aufruf_erfuellbar` (`Marken/Owner/Erfuellbarkeit.lean`) |
| E4 | Stage-0 lowering (`FunSpec`, `W`, `Fn`, `Lay`, `WeltAt`, …) | ~40 | DONE: `senke_aufruf_erfuellbar` (`stage0/Stage0/Senke/Erfuellbarkeit/`) |
| E5 | code model (`FnOk`, `LayoutOk`, `LvOk`, `WfL`, …) | ~10 | DONE: `stmt_gx_erfuellbar` (`Code/Conc/Erfuellbarkeit.lean`) |
| E6 | reachability (`Erreicht`, `RufErreichbarG`, `RufSchrittG`, `Wohlgeformt`) | ~16 | DONE: `ruf_erreichbar_erfuellbar` (`Logik/Ruf/Maschine/Erfuellbarkeit.lean`) |
| E7 | addresses and layout (`AdressLayout`, `Space`, `DataRights`) | ~10 | DONE: `authority_erfuellbar` (`Niedrig/Erfuellbarkeit/`) |
| E8 | arenas and accumulators (`AccumulatorDecl`, `akkuZulaessig`, `DynArena`, `LinkFeld`) | ~12 | DONE for accumulators: `akku_erfuellbar` (`Kernzelle/Erfuellbarkeit.lean`); `LinkFeld` (Brainfuck/GStack) open |
| E9 | calls and contracts (`RufPasst`, `PtrVerfeinert`, `HTripel`, `Zielsemantik`) | ~15 | DONE for `PtrVerfeinert`: `ptr_verfeinert_erfuellbar` (`Korpus/Programme/Einheit104.lean`); `RufPasst` by E3; `HTripel` open |
| E10 | elaborator (`UEns`, `UIdx`, `USide`, `STyp`, `Shape`) | ~12 | open |
| E11 | locks and concurrency (`SperrInvOk`, `Nebeneinander`, events) | ~17 | the `ziel_ort_*` family by E1/E2; `Nebeneinander`/`GemeinsamerLauf` and the syscall pairing open |
| E12 | termination and async (`WellFounded`, measures) | ~7 | DONE for tables: `table_induktion_erfuellbar` (no axioms) |

Estimate: 300–1 500 lines per bundle, 5 000–15 000 in all; critical path E4 and E3 (their fixtures were deleted with
the witnesses). Removal of the remaining witness modules (58 ordinary modules still use witness fixtures; ~900
`_zeuge` theorems) runs alongside.

### U — writing comfort without weaker checks

| ID | Item | Estimate |
|---|---|---|
| U1 | (phase B, with `checker_correct`) **every refusal explained**: `checker_explains` (PERFECT-MODEL §3.2) — every refusal carries a concrete witness of the violated rule (a falsifying assignment, an out-of-range index value, a rank cycle, a flow path, an unhandled answer, a failing configuration), checked against `Local` | 3 000–8 000 |
| U2 | **index types and iteration.** `for x in xs`, `for (i, x) in xs.enumerate()`, `xs.indices()` yield values of type `idx<xs>`, an index bound to its collection and valid while the collection's length is unchanged; `xs[i]` with `i: idx<xs>` needs no fact and no `else`; slices carry their length in the type (`[T; n]` with `n` a value), and `split_at`, `chunks`, `windows`, `zip` keep the bounds. Model side in M6F; the standard library that uses them is Gabbro code (with C7, not estimated) | counted in B24 |

### F — performance without weaker checks

Every form here is decided by the checker or has no meaning a guarantee could depend on; none adds a run-time check
of a clause, and none lets a number become authority.

| ID | Item | Estimate |
|---|---|---|
| F1 | **offset arithmetic on handles.** A pointer is a handle (base, size, generation, rights) and an offset; `p + k`, `p - q` (same region only), `slice(p, a, b)` and strided views compute offsets while the handle stays the same. Every bound (`0 ≤ off + k < size`, stride times count within the region) is a clause of linear integer arithmetic decided by the checker; an offset derived from outside data is admitted only after a check, a clamp or `mod size`. No number becomes a pointer, no two regions are compared by address, no offset leaves its region and returns | counted in B24 |
| F2 | **vector lanes.** `vec<T, n>` with lane-wise operations, reductions, shuffles with constant indices and masked loads and stores whose bounds the checker decides; the meaning is lane-wise and the same on every target, a target-table row maps it to AVX, NEON or RVV and falls back to a loop | counted in B24 |
| F3 | **plain-data views.** The bytes of a region read as a type every bit pattern of which is valid (integers, float bits, arrays and records of such, no handles inside), with alignment decided; byte order explicit | counted in B24 |
| F4 | **buffers without zeroing.** An allocation that is not cleared; the checker decides write-before-read per cell range, a read of an unwritten cell is refused, a buffer filled by an outside party counts as written by it | counted in B24 |
| F5 | **arithmetic without overflow checks.** Value ranges decided by the checker let plain machine arithmetic stand where no overflow can occur; `wrapping` and `saturating` are explicit, a silent wrap is refused | counted in B24 |
| F6 | **hints without meaning.** `likely`/`unlikely`, `cold`, `inline`, `prefetch(p)` and non-temporal stores change no state a guarantee reads (at most timing and caches, which the machines already model), so they cannot weaken a leg; a constant-time region refuses a data-dependent prefetch | counted in B24 |
| F7 | **compile-time specialisation and layout.** Values and sizes known at compile time (const parameters) are specialised; `soa`/`aos` and packed records choose the layout, with the alignment of every access decided | counted in B24 |

### X — later, not on the critical path

| ID | Item | Note |
|---|---|---|
| X1 | (moved: `async fn` is S8, a start condition, 2026-11-13) | — |
| X2 | one-off corpus of all generated programs (PLAN-LONG-RANGE §1) | storage outside the repo |
| X3 | (moved: interrupts beyond `KernPlan` are L7, required for the kernel) | — |
| X4 | counting `bild_ok_u` for instruction bounds per form | blocked by AGENTS.md (no timing projects) for Stage-0 images; for timed blocks on GIR it is part of L18 |
| X5 | `bedingt` → `endet` through a user measure | language decision |
| X6 | **`restart` as a program step.** A program may return on purpose to its durable state (crash-only design) by a construct with its own model rule, a step of the program, never the hardware crash: a crash stays an outside step allowed only by a hardware or host row (`Hw.crashes`), and no program form, failed check or adversary causes one; on rows without crashes every leg keeps seeing no crash | language decision; language changes are paused |

---

**Program logic and language capabilities (2026-11-14).** What the checker proves on its own, and what a program
declares optionally for the checker to decide (contracts and invariants in the decidable fragment, `decreases`,
intermediate invariants, finite-state probability and cost bounds, flow levels), counts as a capability of the
language, not as user logic. Program logic proper — properties specific to one program that the language cannot
carry, such as a driver following its device's protocol or the functional correctness of an algorithm — is never
the checker's or the compiler's job: the user proves it through GabbroProve over the generic model. The direction
of every item is to move as much as possible from the user onto the language model.

## 4. The kernel design this plan commits to

The aim: logic and environment are left to the user, nothing else.

### 4.1 No assembly and no instruction-shaped interface

- **Sources hold no instruction and no stand-in for one.** Every machine-level concept is a construct of the
  language with a rule of machine G (LOW-LEVEL-SYNTAX-PLAN §4): `jump long kernel_main(ram) into kernel with
  space`, `activate s`, `flush s on cores all`, `interrupts off { … }`, `send interrupt v to core k`, `start core k
  at f`, `copy from guest … else fault`, `make executable c`. The kernel never writes `mov cr3`, and no function
  stands for one machine instruction.
- **GIR is the compiler's and the model's business.** The compiler lowers each construct to GIR cells; the target
  table gives their bytes (MACHINE-IR-PLAN §6–§7); `TargetOk` checks the rows' shape, M measures them on silicon,
  and that every row computes its cell is the one hardware assumption `Hardware T`. Privileged rows and the 16-
  and 32-bit rows of x86-64 are measured on a bare-metal image (K2). One generic theorem per construct covers every
  program.
- **Generated, not written:** entry and exit frames, vector tables, descriptor tables, page-table entries, the
  shootdown protocol, foreign calling conventions of firmware services, cache maintenance for code and DMA, the
  save of the extended register state. No handwritten stub exists.
- **What is refused.** Assembly bodies, instruction strings and instruction-shaped functions do not exist; the
  reserved words `asm`, `prim`, `raw` and `entrust` are refused (`N594`–`N597`). An external symbol without a proved
  contract is refused.
- **What stays architecture-specific, and where.** In the compiler: the target table rows and the proved lowering of
  each construct (K2, K3). In the source: only the platform unit — registers, addresses, arrival states,
  environment interfaces, and on x86-64 the 16-bit arrival code of further cores, itself ordinary Gabbro. The
  kernel proper is one source for x86-64, AArch64 and RISC-V 64; K6 measures its diff as zero lines.

### 4.2 Booting from any boundary, from 16 bit on

Every execution state is a declared state (width 16, 32 or 64; privilege; translation), and one statement
`jump long f(args) into S with space s stack t` moves between them; the compiler generates the whole switch
(x86-64 16→32→64 with descriptor table, protection, long mode and paging; AArch64 EL3/EL2→EL1; RISC-V M→S). Code
of any width is Gabbro, tiled by the table's rows for that width. Three boundaries are supported, each with a named
arrival contract, and the kernel proper is the same behind all of them:

- **Reset vector** (`ResetState`, hardware, per platform): the first instruction after reset — 16-bit real mode on
  x86-64, EL3/EL2 on AArch64, M-mode on RISC-V. Memory and device initialisation before RAM is usable is driver
  logic of the platform; the witness gate runs it on an emulator platform whose reset contract names usable RAM.
- **16-bit loader** (`BiosHandoff`, environment): a boot sector loaded at `0x7C00` in real mode with the declared
  registers; the boot code is Gabbro in state `real16` and reaches the kernel by `jump long`.
- **Firmware entry in 64-bit mode** (`FirmwareHandoff`, environment, UEFI): paging on, the memory map and the
  boot services alive; the services are an environment interface (L12) whose value only the arrival contract
  provides; `exit_boot_services` consumes it.

Further cores: `start core k at f(args) stack t` (L9). On x86-64 the core arrives in 16-bit mode at a page below
1 MiB; it runs the platform's arrival code (Gabbro, state `real16`, placed by L13) that ends in `jump long` into
the kernel state. On AArch64 and RISC-V the same statement is lowered to the environment call PSCI `CPU_ON` or SBI
`hart_start`. Moving a boundary back always means proving more software, never relabelling it as hardware.

### 4.3 Raw addresses, safely

- A number never grants memory, a device or code, but any number may select inside authority the code holds. An
  `address<S>` is inert data with a space and that space's width; arithmetic on it is free, only overflow of the
  width takes a failure channel; a physical and a virtual address are different types; no address becomes a
  function or a jump target.
- Raw memory is owned as regions from the first instruction: the arrival contract hands them over (reset RAM, the
  UEFI memory map, the loader's description), and with them the device space (every range not assigned to memory).
  Authority moves only by proved split, merge and transfer; `r.at(a, n) else outside` and `device at a len n as L
  in io else not_owned` select by a computed address with a run-time check against the held region, removed where
  the compiler proves it. Typed views need representation proofs (L3); a software allocator proves partition and
  freshness (the provider model). Reuse and revocation need quiescence, an epoch change and the shootdown of L6.
- Device memory and I/O ports have their own class and one syntax (L2). Addresses a device uses for DMA are
  `dma<r, d>` values of lent regions; a device's DMA is enabled only by `enable dma` after the IOMMU attachment or the
  identity check; buffers come back after a declared quiescence or go to quarantine (LOW-LEVEL-SYNTAX-PLAN §4.6).
- Code authority comes only from code values of the image record and of `load module`; that loaded bytes are a
  genuine accepted module is program logic, and the linking theorem covers every genuine module (L13).

### 4.4 What is left to the user

**Logic (b):** the contracts and invariants of the kernel's own functions, discharged through GabbroV. This
includes everything the kernel does as software: its boot code from the chosen boundary on, its allocator, its
scheduler, its page-table updates, its drivers' protocol conformance, its system-call implementations.

**Environment (c), named per unit, each with a declared contract:**

| Assumption | Says | Evidence beside the theorem |
|---|---|---|
| `Hardware T` | every table row computes its cell, per active microcode revision, privileged rows, the 16- and 32-bit rows and the float rows included (today's separate component `RootNativeFloat.Hardware`, assumed only where `GleitHw` asks for it) | M on silicon; the bare-metal harness for privileged and mode rows; `hardware_satisfiable` for the float contracts |
| hardware frame (today `GutO`, restricted to hardware items after A1) | a hardware item writes only its declared carriers, keeps the held locks and leaves its accesses in the trace | manual; tests |
| `Mmu` | the translation unit translates by the installed tables and caches as the architecture manual says, and drops entries when the generated flush says so | manual; differential tests |
| `IrqDelivery` (replaces the premise `KernPlan`) | an interrupt is delivered at an instruction boundary, to the installed handler, under the mask and priority the kernel set; non-maskable, machine-check, fatal, debug and performance events reach their declared entries as the manual specifies, including NMI blocking and the shutdown of a recursive machine check (named terminal outcomes) | manual; tests |
| `ResetState` | per processor: the state at the reset vector and at the arrival of a further core (the resume arrival is established by firmware and belongs to its service contract) (width, privilege, which RAM is usable, where execution starts) | manual; emulator and silicon runs |
| `VirtUnit` | the virtualisation unit enters and leaves guests, enforces the mandatory isolation controls, applies the requested intercepts and translates guest-physical addresses by the installed stage-2 tables as the architecture manual says | manual; differential tests |
| `Iommu` | an envelope of the IOMMU, the interconnect and the endpoints of an isolation group: every DMA path of the group passes the IOMMU, requester and PASID identities belong to the group, translation, faults, invalidation and draining behave as specified, ATS only under the declared endpoint policy | manual; tests with a misbehaving device model |
| `SecureUnit` | a platform envelope (processors, memory controllers, interconnect, DMA masters) enforces the configured world partition and enters the monitor only through its declared entry; the configuration is the driver's proved work | manual |
| the memory-model reading (Spec header, five points) | the weak-memory machine W over-approximates the target for the emitted instructions | published models |
| device contracts | when each device register and port answers (the content of every answer is checked on arrival and an answer outside the declared one takes the `else` channel; after A2 the declared answers may depend on the history); a device whose DMA is not enabled issues no DMA; and, only for a device outside the `Iommu` envelope (L16), its DMA clause: with DMA enabled it writes only at addresses from its declared `dma_addr` fields within their lengths, and no longer for a buffer after the declared completion signal (in the frozen model `ImBereichO`, which then leaves the leg). Where an address came from is never part of a contract: device windows are checked against the held device space at run time | data sheets |
| `FirmwareHandoff` | UEFI boundary: the state at entry, the truth of the memory map, and that the image and its initial memory are loaded as declared (for the kernel this replaces `Laufzeit.lader`) | firmware specification |
| `BiosHandoff` | 16-bit loader boundary: the boot sector is loaded at its declared place in real mode with the declared registers and the declared memory description | loader specification |
| environment interfaces (L12) | each firmware service (UEFI boot and runtime services, BIOS, PSCI, SBI), including the resume arrival it establishes, as a pinned catalogue row (A1): the row supplies the contract, the program selects it by name and owns a handle for every question | declared in the platform unit, visible per call |
| resident firmware (L12) | firmware that keeps running after the handoff (SMM, UEFI runtime services, EL3 or M-mode firmware) enters only where declared, touches only its reserved regions and takes at most its declared time; an image that provides it proves it instead | declared in the platform unit |
| `ClockRate`, `RowTiming` (L18, timed blocks only) | the cycle counter runs at its declared frequency and is monotonic; each target row takes at most its declared cycles in its state; each memory kind and device register answers within its declared latency | M on silicon per row and per platform; the end-of-block clock check catches every violation at run time |
| for a hosted program only: the contract of the operating system behind each system call, as a pinned catalogue row (A1): the row supplies the contract, the program selects it by name | declared in the binding, visible per call | — |
| for a hosted program only: the operating system's loader and thread creation (today `Laufzeit.lader`, `Senke.CloneAnswers`, the runner kernel class `Runner.IR.Kern`) and, where liveness or waiting bounds are claimed, its scheduler's fairness (today `Fair`, `FairF` of `GabbroZielLeben`/`GabbroZielWarten`) | declared in the profile | — |
| foreign code attached through a channel (A1, A6) | the pinned catalogue row's service contract; a fault delivers only wrong answers through the channel and never breaks a guarantee | selected by name, visible at every use |

Nothing else may remain: no loader assumption beyond the chosen boundary's handoff (K1, L9), no runtime assumption
(L9), no foreign-code assumption for software inside the image (A1), no unnamed stop (B6 piece vii, B9), no
`ImBereichO` or `KernPlan` hidden inside a leg (A4, L7). For the kernel, fairness and hold times are not assumed
either: they are properties of its own scheduler and lock code, proved as logic (b) where liveness or waiting
bounds are claimed.

Checked against the ONE ASSUMPTION LIST of the frozen `Spec.lean`: every entry has its place above
(`GutO` → hardware frame and A1; `RegLokal`, `AxVertragO` → device contracts and A1; `RootNativeFloat.Hardware` →
`Hardware T` via `GleitHw`; `Laufzeit.lader` → `ResetState`, `BiosHandoff`, `FirmwareHandoff` or the OS loader;
`Laufzeit.start/einmal` → L9 or the OS; `KernPlan` → `IrqDelivery`; `ImBereichO` → device contracts; `Fair` → the
kernel's own scheduler or the OS; the five weak-memory points → the memory-model reading). `ResetState`,
`BiosHandoff`, the environment interfaces and non-maskable delivery are new names of the L0 `Spec.lean` diff.

### 4.5 Three targets and performance

- **x86-64, AArch64 and RISC-V 64 from the start.** Source semantics, the model, GIR, every pass and every proof
  are target-neutral; a target is a table (rows for the base, privileged, mode and entry cells), the proved lowering
  of the low-level constructs and a platform unit. Adding the second and third target must change none of the
  neutral parts and none of the kernel source; K6 measures that for AArch64 and RISC-V 64.
- **Cross compilation is the normal case.** One source compiles to every target whose table, lowering and platform
  unit exist; a program names an architecture only inside a platform unit, and there only registers, addresses,
  arrival states and environment interfaces. Length-parametric vectors and the idiom cells keep sources free of
  per-target intrinsics (MACHINE-IR-PLAN §1.8, §6).
- **Performance is not traded for neutrality.** The goal stays more than optimised C on every workload class and
  ISA (AGENTS.md §1): the neutral program is tiled into the widest cells a target's table offers, so special
  instructions are used without appearing in a source. What a target lacks is ordinary GIR that tiles into
  smaller cells, never a refusal.
- **What this forbids now.** No form, model rule, Stage-0 lowering or platform interface may fix a word size,
  an endianness, a calling convention, a page size, a page-table format, an interrupt-controller shape or a
  register name outside a target's table, lowering or platform unit. A neutral construct that only one target can
  implement is a finding.

---

## 5. Phases and order

**Order (2026-11-23): the model first**, built fresh in `core/` by the steps M0–M10 and M12 of
[PERFECT-MODEL.md](PERFECT-MODEL.md) §8; `grammatik/` is frozen and stays green until the cutover at M12; Stage 0 and
GabbroV stay on `grammatik/` and are not restructured: once `core/` is complete they fall away, replaced by the seed
chain of [PLAN-SEED.md](PLAN-SEED.md) (Z0/V0 → Z1 → end compiler). This section is authoritative for the order across phases; inside phase A, PERFECT-MODEL §8 governs.

```
Phase A  the model in `core/`: PERFECT-MODEL §8, M0–M10 and M12 (there is no M11) — the model side of every model item of this plan (L rows,
         S8–S10, A1–A4, A6, B7–B22 and B25–B46 including the model side of B7 and B11, C11, the §0 forms, P1); ends with
         `gabbro_ziel : GabbroZielForm R₀` (R4 is part of it)
   │
Phase B  the seed chain on the finished model ([PLAN-SEED.md](PLAN-SEED.md) Z0/V0 → Z1 → end compiler), replacing
         Stage 0 and GabbroV, which stay on `grammatik/` and fall away; the checker connected to `Akzeptiert`; A5;
         the image theorem B6, closed only after image liveness (B7, image side) and the B11 distribution lift
         for images; then the green cutover that removes `grammatik/` (PERFECT-MODEL M12)
   │
Phase C  R5, Lean side: compiler on GIR (C1–C5 with the Lean work of C1/V3, C9 with the same image obligations
         as B6; C6 sized after C5) and kernel rows (K1–K6, K8)
   │
Later    the compiler written in Gabbro (C7, C8), K7, X1, X2, X4, X5 — not planned or estimated here
```

Builds: each PERFECT-MODEL step is merged on its own after a green build of `core/` (fast by PERFECT-MODEL §6.8);
`grammatik/` is frozen; a change of a pinned foundation of `core/` rebuilds its dependents, so such changes
are batched per step. Seed-chain builds start only in phase B; Stage 0 and GabbroV stay on `grammatik/` and are not rebuilt.

---

## 6. Critical path and parallelism

1. **The model (phase A):** M3 → M4 → M10 → M5 → M6 → M6L → M7 → M9 → M8 → M12 of PERFECT-MODEL §8; the forms (M6, M6F, M6L) run
   form by form beside M7–M9. The riskiest step is M7, the refinement to `I`.
2. **The seed chain and the image theorem (phase B):** only on the finished model; B6 is the largest single
   uncertainty there, and C9 repeats its shape for the compiler.
3. **The Lean side of compiler and kernel (phase C):** C2 → C3 → C4 → K1, K2 → K3 → K5; the kernel gate cannot be
   reached with the seed chain, which emits hosted images for the runner only; a kernel image comes from the compiler, whose image theorem (C9) reuses the G side of B6.
4. **Gated:** every change of the goal's meaning (PERFECT-MODEL), the rule changes of §8, X1, X4, X5.

---

## 7. Size of everything

| Stream | Lean LOC (estimate) |
|---|---|
| M the model, built in `core/` (PERFECT-MODEL §8; includes the model side of L0–L19, S8–S10, A1–A4, A6, B7–B22, B25–B46, C11, U2, F1–F7, the §0 forms, P1) | 849 000–2 201 000 |
| S Stage 0 complete (S1–S7) | 8 400–23 800 |
| V GabbroV to R2 | 12 400–40 900 |
| A5 (d) for Stage-0 images | 1 500–4 000 |
| B6 image theorem | 30 000–80 000 |
| C compiler on GIR, Lean side (C1–C5, C9, C10, C12, C13, C14) | 129 000–330 000 |
| K kernel ready, Lean side (K1–K6, K8) | 92 000–246 000 |
| U1 every refusal explained (checker side) | 3 000–8 000 |
| **sum** | **≈ 1 125 300–2 933 700** |

**Everything together: 1 125 300–2 933 700 new Lean lines.** Only the Lean part is estimated: the compiler written in
Gabbro (C7, C8) and the Gabbro parts of the kernel rows come later and are not counted here. Not included: C6
(location assignment, scheduling, idiom cells, optimisation passes, further tables), which is sized only after C5
has measured what one proved pass costs.

Parts of the sum by gate (each includes what the earlier gates need):

| Up to | Lean LOC |
|---|---|
| the front-end and bridge subset (S1, S2, S6, V; the compiler start itself needs R3 and R4, see §0) | 16 500–54 200 |
| R3 and R4: trusted seed-chain output on the finished model, low-level included (adds M, the rest of S, A5, B6) | 901 300–2 349 700 |
| R5 kernel ready, Lean side (adds C1–C5, C9, C10, C12, C13, C14, K, U1) | 1 125 300–2 933 700 |

Calibration (**measured**): seven Stage-0 forms took about 490 lines and 16 builds; the float satisfiability proof
about 2 100 lines; the sequential `Senke` 62 700 lines; the goal-theorem proof `ZielOrt` 72 800 lines; the C08
foundation `FremdRuf` 2 400 lines. The low ends assume the existing infrastructure carries (replay, `runner_tso`,
`Sperre/Interference`, the provider model, the `walk` and `entry` syntax); the high ends assume per-form case work as
in `Senke`. The L and K rows have no measured calibration: no privileged operation, entry frame or translation regime
exists in the model yet, so their ranges are the least certain of the table.

**The low-level rows.** Measured in the frozen `grammatik/Grammatik` (`cb58ef579`): 546 397 lines in 2 738 files;
without the generated test sets (`Gen`, 30 268), `Korpus` (5 826), the parser (93 692) and `Niedrig` (9 826) the
model and goal proof hold 406 785 lines. `Stmt`, `Block`, `Endblock` and `Expr` have 34 + 22 + 27 + 64 = 147
constructors: about 2 770 model and goal lines and 640 parser lines per constructor, about 3 400 in all. These are
scaling evidence, not the marginal cost of a new connected construct. The low-level design has 111 constructs; the 12 accelerator constructs of L19 are sized in M6A, the other 99 here
(LOW-LEVEL-SYNTAX-PLAN §4.19, with the row of each). Bottom-up per row (forms × 1 500–4 000 lines, plus the
cross-cutting theorems: goal integration of the per-core architectural state with the replay of the goal proof,
no-bypass, the isolation theorems for guests and VMs, the shootdown and transition protocols, DMA confinement with
and without an IOMMU, the linking theorem for genuine run-time modules with update, attestation, boot handoff, world partition) gives 265 000–670 000
lines; top-down (99 × 3 400 plus 60 000–150 000 for those theorems) gives 397 000–487 000, inside the range. The
compiler side of the same constructs (a GIR cell and a generic lowering theorem each, rows and formats for three
targets and two x86 vendors) is in K2, K3 and K6. Parts of `Authority`, `Bytes`, `Maske` and `Uebersetzung` in the
frozen `Niedrig` are reusable, which the low ends assume.

---

## 8. Decisions

### 8.1 Open

| # | Decision | Recommendation |
|---|---|---|
| O9 | counting simulation for instruction bounds (X4) | later |
| O10 | `bedingt` → `endet` through a measure (X5) | later |
| O11 | staffing: delegates or the lead alone, per phase | B6, L and C need several parallel workers, each in its own writing tree |

### 8.2 Settled

| # | Rule |
|---|---|
| O1 | this plan with the phases of §5 is the current work |
| O2 | foreign software only outside the address space, as pinned catalogue rows through a channel (A1, PERFECT-MODEL §3.3, §4, M2) |
| O3 | `RegLokal` is lifted (A2); carrier-less registers are not refused |
| O4 | the `Spec` diffs of A4, B8, B9 and C11 are batched in the rounds G2/G4/G1 |
| O5 | a named stop for stack depth where the derived bound does not fit |
| O6 | an array slice with a static element count has the fixed array type `[T; count]`; with a run-time count it has the model type `BoundedSlice T N` (`N` bounds the backing extent, the value carries the exact length); a substring uses the source string's capacity as its type bound and checks both offsets against the current UTF-8 byte length; slices are an offset and a length into retained backing storage, and the O20 proof shows that later updates preserve the captured value of the visible elements |
| O7 | record fields in table slots start at zero |
| O8 | authority is held, never looked up: regions, device values and code values carry it, a computed address selects inside them with a check (LOW-LEVEL-SYNTAX-PLAN §2, §4.2); the goal covers authority, lifetime and privilege preservation and raw-access traces |
| O12 | no assembly anywhere: no instruction text in sources, bindings or libraries, no function standing for one instruction; instructions exist only as target-table rows |
| O13 | the reset vector, the 16-bit loader and the UEFI entry are all boundaries of the language (§4.2); UEFI and the 16-bit loader are in the first kernel gate |
| O14 | the environment class (§4.4): software outside the verified image (an operating system below a hosted program, firmware before the entry) is a pinned catalogue row with a declared contract, reached only through a channel; software inside the image is always user logic, and in-image bindings are ordinary Gabbro functions; `core/` carries no program-written environment contract and none of the premises `ForeignPflicht`, `CallSitePflicht`, `GutO`, `AxVertragO` (PERFECT-MODEL §5) |
| O15 | interrupts with re-entry and nesting (L7) and user-mode guests (L8) are in scope |
| O16 | x86-64, AArch64 and RISC-V 64 run the same kernel source (K6) |
| O17 | further cores start through the construct `start core`; on x86-64 the arrival code is Gabbro source in a 16-bit state |
| O18 | `while c bounded N ops on_exceeded h { … }` is a model statement with `retry`'s safety and cost rule (static bound, named overrun block, no new stop kind) and no `progress` duty; `for i in lo ..< hi` is sugar over it; Stage 0 lowers `retry` and `while` once with a counter; guard facts survive inside a loop and across assignments of other locals (flow-sensitive narrowing) |
| O19 | named effect groups: a module names a set of its places, and the group unfolds to its places before `Akzeptiert` |
| O20 | by-reference passing and in-place update of aggregates are a model theorem (unobservable); no move form |
| O21 | the lock wakes all waiters; a queue lock (MCS-style) per lock class is a measured performance item; wake-one alone is incorrect |
| O22 | futures are linear: awaited, handed over (`spawn`, `join`) or cancelled explicitly, with the destructor of the saved state under the user's contract; a silent drop is refused |
| O23 | every machine-level concept is a language construct with a G rule (LOW-LEVEL-SYNTAX-PLAN §4); GIR is the compiler's and the model's business; per platform only registers, addresses, arrival states and environment interfaces |
| O24 | compile-time selection `if (flag) then { … } else { … }` (L14): conditions over declared flags only, never mixed with run-time `if`; every declared configuration checked, dead branches refused; the goal theorem per configuration on the selected unit; K6 counts architecture conditions in the kernel proper (target: none) |
| O25 | virtualisation (L15), IOMMU (L16), secure worlds, the monitor and provided firmware services (L17), suspend/resume (L4), backtraces (L5), debug and performance units (L7), guest grants (L8) and K8 are in scope; an IOMMU turns the DMA clause of device contracts into a proof; a DMA-capable device reaches an untrusted guest or VM only behind an IOMMU attachment; Intel VMX and AMD SVM (VT-d and AMD-Vi) both lowered and chosen at run time; nested virtualisation after the single-level case |
| O26 | every driver is writable and stays under the goal theorem: device values at any computed address inside the held device space; every device answer validated once; DMA only through `dma` values of lent regions and `enable dma`; buffers back after a declared quiescence or into quarantine; wide and enqueued device stores with an `else` channel instead of a torn fallback; hard timing under `ClockRate` and `RowTiming` for timed blocks only, with a run-time clock check that turns an overrun into `else late` |
| O27 | one theorem: no error except logic and hardware, fixed in [PERFECT-MODEL.md](PERFECT-MODEL.md) (catalogue rows are selected, never written by programs; relaxed atomics follow RC11 without load buffering; lock acquisition is strong-fair); it changes only as a diff of PERFECT-MODEL.md |
| O28 | modules load, update and unload at run time; the language checks only their format, and that the bytes are a genuine accepted module is program logic (L13); foreign CPU code runs as a guest or in a Gabbro emulator; microcode updates switch between per-revision catalogue rows |
| C05 | the return phase (`ensures` and every owed invariant predicate) is counted in the cost account that `ZeitAb` bounds; invariants have no own `cost`, `runs` or `by` clauses: the declared `costs` cover the epilogue |
| C03 | reason descriptors (`Option ReasonSpec`); invariants are owed for every admitted reason including unknown open codes; a closed empty reason set is refused at its declaration, "no channel" is said by omitting `or R` |
| C08 | in the frozen `grammatik/` package, `GabbroZiel` (`Spec/Fremd.lean`, proof `gabbro_ziel`) takes the call-site duty (`CallSitePflicht`), the post cover (`PostDeckt`) and the binding's proof (`ForeignVertrag`) in premise (b); (c) is the named hardware (`HardwareAnnahmenHw`); no extra run-time check |
| C17 | generics use an explicit kinded template syntax |
| tuples | elaborated to generated records, with `let (a, b) = …` destructuring |
| field narrowing | snapshot sugar (read, narrow, bind locally) |
| bit operations | `sar` and dynamic shifts whose amount is statically below the width |
| function pointers | contracts at pointer types with the conformance rule (driver callbacks, module handles) |
| hints | no inline, branch or prefetch hints in the language; the compiler decides, profile-guided later |
| `f32`/`f64` as function names | refused with a named message |
| async (S8) | `select` cancels the losers before it returns; no async in interfaces and no recursive `async fn` in the first version; `spawn` takes a future that owns all its regions; at every `.await`: no lock held, owned marks move into the saved state exactly once, no reference across it except into a region with a contract, no async in an interrupt handler, the error path is mandatory |
| low level, start gate | syntax, rules AND the connection of the low-level layer to machine G (realisation, simulation and `Akzeptiert` checks, no-bypass) are part of the compiler's start condition; per-binding hardware proofs may continue beside the compiler |
| hardware assumptions | `Mmu` and `IrqDelivery` are separate named hardware assumptions |
| entry masking | whether an entry masks interrupts is a property of the `entry` declaration |
| Spec assumption (3) | its ordering part is proved for images whose lock operations are all emitted, once the cross-thread lock theorem is built |
| C interop | no same-address-space foreign code: there is no `extern fn`; foreign code in both directions runs only outside the address space through a channel to a pinned catalogue row (A6); a fault in foreign code delivers only wrong answers and never breaks a guarantee |
| optimisations | the model has no run-time bounds checks in internal functions, checks only at the boundary (S9), scope regions (S10) and in-place construction in the P1 theorem; the compiler, each pass proved once (C6): bounds-check elimination of what the checker proved, monomorphisation, devirtualisation of statically known function values, inlining, compact layout with widths from the declared ranges |

---

## 9. Standing rules this plan relies on

- Lean model first; guarantees only from generic theorems; never weaken a check to make a case green.
- `gabbro_ziel` stays on exactly `propext`, `Classical.choice`, `Quot.sound` after every round.
- At most two Lean runs globally, slot locks, memory scopes without swap; **every `lake build` sets
  `LEAN_NUM_THREADS`** (full grammatik: 3, 13G); a job counter that stands still for 10 minutes means stop and
  restart with the table's values (AGENTS.md, 2026-11-12).
- Write in a writing tree beside the building tree (AGENTS.md, `65cc01677`). Between two pushes the compiler
  build (`lake build` of `stage0/`) and single-module checks are the test; the full `grammatik/` build runs once on
  the state that is pushed, batched into the rounds of §5.
- Every file below 500 lines, module system, English in the repository.
- Each Spec change is described in its commit and shown before merge.
- No instruction text in the repository outside the runner, and none at all after K7; a new handwritten assembly
  or C file is a finding (AGENTS.md §3, 2026-11-10 and 2026-11-12).
