# PLAN-SELF-HOSTING — checker and compiler written in Gabbro, computing in Gabbro

One architecture-neutral GIR, every pass proved in Lean over the generic model, real instructions as
cells with per-target table rows, no refinement and no translation validation; the current gates and
order are [PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md).

## 0. The rule of this plan

**Lean specifies and proves; Gabbro computes.**

* **Lean** holds the canonical model in `core/`, the checker specification, source parser/elaborator,
  semantics and generic proofs. The seed chain is built in Lean over that model; it executes no source
  program as an interpreter.
* **Gabbro** is the implementation language of the later checker and full compiler. The compiler lowers
  source to GIR, transforms it with proved passes, tiles neutral cells and emits bytes from a
  per-target table. A pass proof is a Lean statement over the generic model, as program logic of the
  compiler, independent of the measurement programs M and N
  ([MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md) §8, §10).
* **The verification route** is generic: `lower_ok`, the pass theorems, tiling, location assignment,
  scheduling and emission (MACHINE-IR-PLAN §8). M measures table rows and supplies evidence for
  `Hardware T`; it does not replace a pass proof. No per-program IR validator is part of this design.

## 1. The programs

| Program | Computes | Proved against (Lean spec) |
|---|---|---|
| `gpruef` | the checker: lex, parse, elaborate, the ten components of the acceptance predicate | the Lean checker specification in `core/` |
| `gkomp` | the compiler: shared front end, GIR, proved passes, cell tiling and table-driven emission | the generic GIR theorems of MACHINE-IR-PLAN §8, with one pass proof per pass |
| `ggen` | the test sets: M (valid), N (refused by exactly one component), R (text-level refusals), by exact size, and their printed texts | the Lean generators, with their soundness and completeness theorems, and the Lean printer specification |
| `gabdeck` | coverage: the cells and fine cells each program covers, the open cells, the greedy cover, the witness search | the coverage predicates of the Lean specification |
| `glauf` | the campaign: checker verdicts against labels; compiler M over GIR cells and target rows | checker comparison predicates (§4); emitter shape contract and `m_vollstaendig` (MACHINE-IR-PLAN §9) |

These are planned ordinary Gabbro programs, to be accepted by the checker and proved terminating,
deterministic and correct against their Lean specifications; this table is not a claim that they
already exist.

## 2. Bootstrap: the seed chain on the finished model

| Part | Written in | Does |
|---|---|---|
| `translate` | Lean, over the model in `core/` | the translation of accepted programs to x86-64, one proved rule per form (PERFECT-MODEL §8.7 item 6) |
| C1 | Gabbro, translated by `translate` | the first compiler: small, x86-64 only, no optimisation, proved to compute `translate`; the Lean kernel checks the bytes of its image |
| end compiler | Gabbro, built by C1 | `gpruef` and `gkomp` (the checker and the compiler of §1) |
| self-hosting | Gabbro | the compiled `gkomp` compiles its own source; the compiled compiler compiles itself again (fixpoint), and diverse double compilation compares C1's output with the compiled compiler's output |

The order and gates of the seed chain are those of
[PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md), phase B. A construct enters the checker and the
compiler only with a model rule in `core/`; where the model has no rule yet, the checker refuses.

* **No unproved code on the bootstrap path.** Nothing handwritten in C or Rust, no assembly and no
  unvalidated code is on that path (`AGENTS.md` §4): it would void every guarantee.
* **The whole language, form by form.** The compiler written in Gabbro needs every form it is to
  compile, each with its model rule and its generic lowering theorem.
* **Checked and certified lowering.** A lowering emits exactly the checks the model requires. A check
  whose failure the program's certificate (its program logic, proved in Lean over the generic model)
  excludes is not emitted; which stop kinds a certificate excludes is read from that certificate,
  never assumed. Budget outcomes — call depth, `forever` passes and `retry` exhaustion — are outcomes
  of the model for some budget, stay exact and are never erased.
* **Lowering is proved, not trusted.** Every lowering is proved once, for every program, and connected
  through the pipeline to the image theorem. There is no per-program validator in place of that proof.
* **Speed.** The compiled compiler must compile its own source within the performance requirement of
  §7.

## 3. What is proved, for each tool

For a tool `T`, `run_T x` is the output of its G program on input `x` (the model, any oracle that
meets the gates' contracts).

### 3.1 Termination

∀ `x`, `run_T x` returns (never by budget exhaustion) within `passes ≤ c · |x|^k`. Every loop and
recursion carries a measure accepted by the checker; the bound is a theorem.

### 3.2 Determinism

* The output is a function of the input bytes: two oracles that agree at the input gates give the
  same output; output and exit gates return nothing the program branches on.
* **Address neutrality:** the provider may answer any fresh cell; the output is invariant under every
  renaming of region cells (no reference is ordered, hashed by address or printed) — a
  noninterference statement over reference values.
* The first versions are single-threaded (no `concurrent`). A parallel version owes schedule
  independence: race freedom from the goal theorem plus deterministic joins.

### 3.3 Neutrality obligations as theorems

* **H1, syntax-directed with finite state:** the core of the tool is a fold
  `node : Ctor → List St → St` over the elaborated tree with a FINITE state type `St`. Theorem: a
  finite automaton with `m = |St|` states computes the same as the tool on every tree; at the fine
  level, the tool is an instance of the corresponding neutral fold.
* **H2, names:** renaming identifiers renames the output's symbols and changes nothing else.
* **H3, data:** constants reach the control only through their range class, otherwise they are
  copied (noninterference with the class as the public part).
* **H4, order:** reordering independent items permutes the output's items.
* **H5** is §3.2. **H6** (bounded mark multiplicity) and **H7** (whole-program conditions are bounded
  patterns: a function's verdict and code depend on its body and the signatures it uses) are theorems
  about the fold.
* The compiler's correctness follows the generic GIR pass proofs and table-driven emission of
  MACHINE-IR-PLAN §8–§9, with no per-compilation validation.

### 3.4 Logic proofs where the test route does not reach

* **The checker, `gpruef`:** besides §3.1-§3.3, Lean proofs over the generic model cover the parts
  the test sets do not decide: the lexer and the parser against the text-level specification (R),
  the elaborator against its specification, and the refusal report (the refused component). The ten
  components are written as the fold of §3.3, so their correctness comes from the test route, not
  from ten functional proofs.
* **The compiler, `gkomp`:** lowering, every pass, location assignment, scheduling and emission
  follow the generic proof route of MACHINE-IR-PLAN §8; M is evidence for the target rows, never for
  an optimisation's correctness.
* **The helpers:** `ggen` against the Lean generator (it emits exactly M, N, R with the right
  labels: soundness and completeness by exact size), `gabdeck` against the cell functions, `glauf`
  against the comparison predicates. These are functional proofs in Lean over the generic model; the
  helpers are small and loop over data, so the proofs are simulations, one per function.

## 4. Correct on every program: M, N and the adequacy theorem

* **Coverage first:** M ∪ N must cover every cell. `gabdeck` closes open cells by witnesses, or a
  Lean theorem proves a cell unreachable.
* **The campaign:** `glauf` runs `gpruef` on every program of M ∪ N (label: accept, or refuse by
  exactly one component) and of R (refuse at the text level); compiler M is over GIR cells and
  measures the emitter's rows (MACHINE-IR-PLAN §9).
* **The theorems:**
  * Checker correctness: for every source text, `run_gpruef` gives the verdict of the Lean checker
    specification — from §3.1-§3.4 and the sufficiency of the coverage over the agreement on
    M ∪ N, plus the Lean proofs for R.
  * Compiler correctness follows `lower_ok`, the pass theorems and `emit_ok` under `Hardware T`
    (MACHINE-IR-PLAN §8), with no per-compilation validation.
* **Where the computation enters the proof.** The agreement on M ∪ N is a computed fact: the verified
  `glauf` ran on the compiled checker. It enters the theorems as the named premise *campaign*, with
  the ledger as its record. It is not circular in the dangerous way: the campaign's binaries are
  produced by the fixpoint compiler, and the diverse double compilation of §2 compares the
  seed-chain compiler's output with the compiled compiler's output. Where a kernel-sized certificate
  exists for a test (the verdict of a small program), the premise is replaced by a kernel check.
  `native_decide` stays forbidden.

## 5. What the language needs first (Lean model first)

The tools read inputs of unbounded size; each need is modelled in Lean before it is used
(`AGENTS.md`):

| Need | State |
|---|---|
| storage without a ceiling: `table T from p`, `alloc T`, references, their ownership rule, the refinement to the heap model | Lean model rule in `core/` before the tools use it |
| release of region cells (a provider-side `free`, grants for references) | open |
| bounded strings `string max N` and byte buffers in G | Lean model rule before the tools use them |
| file IO as declared `syscall` gates with contracts (open, read, write, exit) | gates with their contracts, modelled in Lean first |
| loops and recursion over input-sized data with a measure accepted by the checker | Lean model rule and checker side before the tools use them |
| containers as Gabbro libraries over the open region (vector, hash map, tree), with program-logic contracts proved in Lean over the generic model | open |
| no generics: one container instance per element type, produced by a Gabbro generator (not a macro in the language) | by design |

## 6. Targets: a new ISA is a profile, not a port

x86-64, AArch64 and RISC-V 64 share source semantics, GIR, passes and proofs
([MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md) §6–§9 and
[PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) §4.5); each target supplies its table, binding
library and image profile.

## 7. Performance: at least `gcc -O3` and `clang -O3`

**Requirement:** the code `gkomp` produces is at least as fast as equivalent C compiled with
`gcc -O3` or `clang -O3`, on x86-64 and AArch64 (both measured on real hardware). A later RISC-V
target owes the same requirement when it is built.

* **Score:** per workload `100 · t_C / t_Gabbro` (fixed work) or
  `100 · throughput_Gabbro / throughput_C`, against the FASTER of `gcc -O3` and `clang -O3` (same
  machine, same ISA extensions, `-march`/`-mcpu` matched, same semantics, no `-ffast-math` on either
  side). **Minimum 100 % on every workload class; ambitious above 110 %.**
* **Why it is reachable:** GIR facts carry what the checker and the Lean pass proofs establish; every
  optimisation is proved over the generic model (MACHINE-IR-PLAN §3–§5):
  * no bounds checks, no overflow checks where the checker proves the range (they are not emitted, not
    optimised away);
  * range and non-wrapping facts from integer bounds and narrowing;
  * alignment, validity and non-aliasing from ownership, distinct carriers and region disjointness;
  * trip-count bounds from loops and measures;
  * the open region's allocator: a bump/free-list fast path inline, the provider called per chunk,
    not per cell (OOM is user logic, so no refusal path on the fast path);
  * whole-program optimisation across units (LTO) where linking allows.
  Every pass preserves `FaktenGueltig` and its cost bound, with no per-compilation check
  (MACHINE-IR-PLAN §3 and §8).
* **Measurement:** a benchmark suite of workload classes (compute kernels, pointer-chasing over
  regions, parsing and string work, the tools themselves as a workload); each Gabbro program beside a
  C version written to the same algorithm; the current work item is PLAN-COMPILER-READY C8. QEMU
  timings are no hardware performance measurement.
* **The compiler itself** is a Gabbro program compiled by itself at `-O3`, so its own speed follows
  the same requirement; compile latency (checking, optimisation and production) is measured beside
  it.

## 8. Order of work

The order is that of [PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) §3 and §5–§6: the seed chain on
the finished model in `core/`, then the compiler on the GIR route of
[MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md) §12. The compiler has no per-program validator: every pass
is proved in Lean over the generic model, and real instructions enter only as rows assigning bytes to
neutral GIR cells. Privileged and entry rows needed by the first x86-64 kernel table are K2,
measured on a bare-metal harness.

## 9. Decisions

0. The bootstrap (§2): the seed chain in Lean over the model in `core/` (`translate` → C1 → end compiler);
   the end compiler is written in Gabbro and compiles itself. No handwritten C or Rust, no assembly
   and no unvalidated code on the bootstrap path.

All decided:

1. The premise *campaign* (§4) is accepted: the agreement on M ∪ N, computed by the verified `glauf`
   run of the compiled checker, enters the correctness theorems as a named premise; where a kernel
   certificate fits, it replaces the premise.
2. The first `gpruef`/`gkomp` are single-threaded.
3. All three targets are designed in from the start, with the same kernel sources measured on the
   second binding (AArch64, K6); this is a plan, not a build claim.

First step: the seed chain on the finished model (§2). The pass-proof route of §3.4 and §4 rests on
the generic theorems of MACHINE-IR-PLAN §8.
