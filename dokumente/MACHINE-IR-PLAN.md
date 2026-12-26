# GIR: the IR and the machine layer of the end compiler

GIR is the IR of the end compiler `gkomp`, which is written in Gabbro (steps E1 to E5 of
[PERFECT-MODEL.md](PERFECT-MODEL.md) §8). The bootstrap (`translate`, C1) does not use it. How the theorems here join
those of the source language and of S is PERFECT-MODEL §8.4.

## 1. Fixed design decisions

1. **No refinement and no translation validation.** Nothing is checked per compilation and refused. Every pass,
   register allocation and scheduling included, has a logic proof.
2. **Every optimisation is proved in Lean**, once, for every program it is given.
3. **A pass proof is independent of M.** Its correctness comes from a Lean proof over the
   semantics of GIR, not from a measurement run.
4. **The emitter is proved, for every program.** M only measures on processors whether the rows of a target table are
   what the hardware does; it proves nothing about the compiler.
5. **Extreme optimisations on every CPU architecture**, special instructions included.
6. **A GIR operation is not a real instruction.** GIR is one powerful, architecture-neutral IR that expresses
   nearly every real instruction by several of its own operations. Real instructions are assigned to *cells* of
   GIR, and M is formed over the cells.
7. **An SSA IR is allowed.**
8. **Length-parametric vectors** (SVE, RVV) are in the types from the start; their cells and passes follow the
   fixed-width ones.
9. **Privileged and boot cells** use the same mechanism and are part of the first x86-64 table a kernel needs
   ([PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) §4, N1); M measures their rows on a bare machine, since a user
   program cannot run them.

## 2. The pipeline

| Stage | What happens | Who carries its correctness |
|---|---|---|
| source → core text → **GIR** | `lower` of the model, then neutral SSA micro-operations | `lower_ok`, generic over programs (Lean) |
| GIR → GIR | every optimisation | one generic pass proof per pass in Lean: `Beh(pass P) = Beh(P)` |
| GIR → **tiled GIR** | the program is cut into cells; values get abstract locations; cells get an order | `tile_ok`, `assign_ok`, `schedule_ok`, generic in the target table |
| tiled GIR → bytes | each cell is replaced by the bytes the target table assigns | `emit_ok` under the assumption `Hardware T`; M is evidence for the assumption and a premise of nothing |

There is ONE IR and ONE semantics. No operation, no pass and no proof is specific to an architecture. An
architecture is a table of data (§7) plus a run of M on its CPUs (§9).

**Three things are kept apart** and must never be mixed:

| Question | Answered by | Never by |
|---|---|---|
| Is this transformation of the program right? | a proof in Lean over `gir_sem` | tests, M, a per-compilation check |
| Are these bytes the cell they stand for? | the row, a named assumption that M tests; for x86-64 with sequential code also the proof `hardwareX86_in_S` | a check per compilation |
| Is the pass proof itself right? | the Lean kernel | M |

## 3. No undefined behaviour, facts instead

C compilers get their optimisation power from undefined behaviour (`undef`, `poison`, signed overflow, aliasing
rules). Gabbro does not need it: the source checker and the pass proofs *prove* what a C compiler *assumes*.

- **Every operation is total or has an `else` successor.** Division by zero and an out-of-bounds access are
  excluded by a decided fact or continue at the operation's `else` block, as in the source (PERFECT-MODEL §1); a
  failed check never ends the program. GIR has no `undef`, no `poison`, no `unreachable` and no trap.
- **Facts** are the optimiser's licence. A fact is a ghost annotation:

  | Fact | On | Typical source |
  |---|---|---|
  | range `lo ≤ v ≤ hi`, no wrap | a value | the checker's range analysis, `narrow` |
  | alignment, validity of an address | an address | region and table declarations |
  | non-aliasing of two accesses | a pair of accesses | region disjointness, ownership |
  | trip-count bound, measure | a loop | `decreases`, loop bounds |
  | purity, effect set | a call | `effects` clauses |
  | invariant | a region or table | invariants the checker decided |

- **`FactsHold P`** (a Lean `Prop`): every fact of `P` holds in every run of `P`. A program with a false fact
  is not ill-behaved, it is not well-formed; no pass may produce one.
- **Every pass preserves `FactsHold`.** A pass that cannot keep a fact drops it. A pass that adds a fact
  proves it.

## 4. GIR

### 4.1 Values and types

| Type | Meaning |
|---|---|
| `iN` | bit vector of any width `N ≥ 1`; `i1` is the Boolean |
| `f32`, `f64` | native floats under `RootNativeFloat.Hardware` |
| `vK×T` | fixed vector of `K` lanes |
| `mK` | mask of `K` bits, one per lane |
| `v[vl]×T`, `m[vl]` | length-parametric vector and mask; `vl` is an explicit `iN` value |
| `addr⟨R⟩` | a byte offset inside the named region `R`; never a bare integer |
| tuple | several SSA results of one operation |

Wide integers are ordinary `iN`; cutting them into machine words is a pass, not a property of the IR.

### 4.2 Micro-operations

The primitives are small and orthogonal, chosen so that a real instruction is a *term* of several of them.

| Group | Operations |
|---|---|
| bits | `and`, `or`, `xor`, `not`, `shl`, `lshr`, `ashr`, `rotl`, `rotr`, `extract hi lo`, `concat`, `zext`, `sext` |
| arithmetic | `add`, `sub`, `mul`, `udiv`, `sdiv`, `urem`, `srem` at any width (division by zero: excluded by a fact or an `else` successor) |
| comparison | `eq`, `ult`, `slt` returning `i1`; `select c a b` |
| float | `fadd`, `fsub`, `fmul`, `fdiv`, `fneg`, `fcmp`, conversions, `widen`, `narrow` |
| vector | lane-wise forms of all of the above under a mask and a length; `shuffle`, `broadcast`, `reduce` |
| memory | `load ty a`, `store a v`, each with region, alignment and access class |
| control | block parameters; `jump`, `branch`, `switch`, `call`, `tailcall`, `ret`; every partial operation with its `else` successor |

GIR has **no flags, no registers, no addressing modes, no instruction mnemonics**:

- carry is bit `N` of an `N+1`-bit sum; `x86-64 adc` is "add three values at 65 bits, extract 64 and 1";
- a widening multiply is `mul` on the doubled type followed by two `extract`s;
- an addressing mode is an address computation followed by a `load`;
- `popcnt`, `clz`, `pdep` are terms over bits (a fold, a search, a scatter).

### 4.3 Graph, memory and events

- **Graph.** Functions of basic blocks with block parameters. A call carries its contract and effect summary, so
  inlining and interprocedural passes read what the checker read.
- **Memory.** Byte-addressed; endianness from the target profile; an address is the pair (space, byte) of the goal
  theorem. Memory is in SSA form **per region**: every access threads its region's memory
  token. Accesses to different regions are independent by construction and need no alias analysis.
- **Access classes.** `plain` (race-free by the race leg, so sequential reasoning is valid), `atomic ord` (a
  barrier for reordering), `device` (never duplicated, removed or reordered), `stack`.
- **Observable events:** system calls, atomic and device accesses, stores into shared regions, `else` exits, the
  function result. `Beh(P)` is the set of event traces of `P`, stated over A and again over B. Pure computation moves
  freely between events; an `else` exit does not cross an event.
- **Cost.** Every function carries the bound the checker decided. A pass proves `cost(P') ≤ bound` in the abstract cost
  model, so the time guarantee survives optimisation.

### 4.4 Accelerators

Accelerator code (LOW-LEVEL-SYNTAX-PLAN §4.20) uses the same IR and the same semantics. The compiler only compiles
kernels and lays out their argument records; driving the accelerator (address space, rings, dispatch, completion)
is program code. The source syntax follows from what GIR needs, and GIR needs only four additions:

| Addition | GIR form | Why it is enough |
|---|---|---|
| kernel functions | a function kind `kernel` with the index operations `grid.index`, `group.index`, `lane` and the grid and group sizes as parameters | one lane is one instance of the function; everything else is ordinary GIR |
| SIMT as vectors | a subgroup is a `v[vl]×T` over its lanes; divergent control is the mask `m[vl]`; subgroup shuffles and reductions are the existing `shuffle` and `reduce` | the vector, mask and length-parametric types of §4.1 already carry it, so no second IR exists |
| space classes | `addr⟨R⟩` carries the space class of its region: `global`, `group`, `private`, `constant` | regions already separate memory; the class decides which rows may access it |
| scoped events | `barrier scope`, `atomic ord scope` with `scope ∈ {subgroup, group, device, system}` | the access classes of §4.3 with one more parameter; `memoryModel` of the table states the scoped orderings |

Special units are cell families, each a neutral computation that tiles into vector cells on a target without
the unit:

| Unit | Cell family | Neutral computation |
|---|---|---|
| matrix units (tensor and matrix cores, NPUs) | `mma m n k A B C`, structured-sparse variants | a fold of multiply-adds over tiles |
| ray tracing units (RT cores, ray accelerators) | `intersect_box`, `intersect_triangle`, `traverse` over a declared BVH layout, `reorder` by key | slab tests, the watertight ray–triangle test, a stack-based traversal loop calling the hit closures, a sort of lanes by key |
| texture units | `sample`, `gather` over a declared texture layout and sampler | address computation, filtering as a weighted sum |

A unit that is reachable only as a whole traversal behind a vendor driver (opaque BVH formats) is a row whose bytes
come from that driver, named as an environment row. A GPU target table has the wave width as the vector length, the
register files as location counts (with occupancy as part of a row's cost), the scopes in `memoryModel`, and rows for
its memory spaces. `lower_ok`, `tile_ok`, `assign_ok` and `emit_ok` are generic in the table and cover accelerator
tables without change; M runs its programs as kernels on the accelerator. Where an accelerator's bytes are produced by
a vendor compiler in its driver, the table's last step is that compiler as a named environment row.

## 5. Optimisation

**Rules proved, choice free.** A rewrite is a rule `pattern, condition, replacement`, and its soundness is one
theorem: an equation between two GIR terms under the condition. Which rule fires, where and in what order is
heuristic and needs no proof, because every step goes through the proved rule gate. Equality saturation over the
pure part of a region fits exactly: saturation and extraction are free, each rewrite is a proved equation.

| Class | What it relies on in GIR |
|---|---|
| inlining, specialisation, devirtualisation | calls with contracts and effect summaries |
| GVN, PRE, SCCP, LICM, strength reduction, dead-store elimination | SSA, per-region memory tokens, facts |
| loop unrolling, interchange, fusion, fission | trip-count and non-aliasing facts |
| loop and SLP vectorisation | vector, mask and length-parametric types |
| wide-integer and aggregate legalisation | `iN`, `extract`/`concat` |
| idiom formation (recognising a library cell in the graph) | cells are GIR terms, so recognition is matching |
| tiling, location assignment, scheduling, block layout | §6 |

**Diversity.** Every image is built with a diversity seed. Because every choice of the compiler sits behind a
proved gate (rules, tiling, location assignment, scheduling, layout), the seed may drive any of those choices
without any new proof: every image of a source, for every seed, has exactly the behaviour of that source. The seed
permutes, among choices of equal cost, the order of functions and of basic blocks, the placement of globals and
read-only data, the order and offsets of stack slots, the assignment of values to locations, the choice between
rows that implement the same cell, and inserts padding whose size the seed picks; on every target and for every
kind of image (CPU and accelerator). It never changes what a declared layout fixes: device and DMA layouts,
interface records, persistent tables, image headers, entry frames and every format that crosses the program's
boundary. Release builds draw the seed as the XOR of every selected random source — the hardware generators the
compiler reads directly (`RDSEED`/`RDRAND`, `RNDR`, the RISC-V entropy source, a TPM) and any further input — so it
is uniform as soon as one source is uniform and independent of the others; the seed is recorded OUTSIDE the image
(the build record), so the image does not reveal its own layout and the build stays reproducible from source and
seed; debug builds use the fixed seed 0. The image is a function of source and seed alone, and the probability of
every placement not fixed by a declared layout is bounded by `2^-k` (`gabbro_diverse`).

**Re-randomisation at run time.** An image can carry its cells, its relocation table and its stack maps, so that the
program re-arranges its own code while it runs (`rerandomize code`, LOW-LEVEL-SYNTAX-PLAN §4.9). A new
arrangement is one of the arrangements of the diversity above, drawn with a fresh seed, so its behaviour is the same
by the same proofs; only the switch of the running threads at their safe points needs its own theorem. Cost: the
equal-cost restriction keeps the optimiser's decisions; what remains is lost alignment and locality, measured per
workload class against the target of §13.

## 6. Cells, tiling and locations

A **cell** is a GIR term pattern with typed holes: a small subgraph of micro-operations whose inputs and outputs
are *operand classes*. Cells are defined in GIR alone. Nothing in a cell names an architecture.

**Operand classes** (neutral): a location of a class (integer, vector, mask, float), a constant of a width class
(the widths are a parameter of the class, the table picks the ones it encodes), a memory operand (region, access
class, an address shape: base, base + constant, base + scaled index).

**The cell library** is one neutral list:

- **Base cells:** one per micro-operation and operand-class combination. They suffice to cut every GIR program
  into cells, so every target that has a row for each base cell can emit every program.
- **Idiom cells:** carry chain, multiply-high, multiply-add, rotate, count leading/trailing zeros, population
  count, bit deposit/extract, byte swap, CRC step, AES round, saturating arithmetic, compare-and-branch,
  compare-and-select, load-operate-store, block copy and fill, vector shuffle, masked load/store, gather/scatter,
  fused multiply-add, compare-and-swap.
- **Cell families:** a pattern with a size parameter (an `n`-limb carry chain, a `k`-byte copy) is one family.
  Statements about it are by induction on the parameter; its tests take the parameter at class boundaries.

**How the library grows.** When an architecture has an instruction worth using, one asks which neutral
computation it performs and adds that *computation* as a GIR term. The library grows by computations, never by
instructions: `pdep` enters as "bit deposit", any target with a matching instruction may use it, and on every
other target the cell is ordinary GIR that tiles into smaller cells.

**Tiling** cuts a program into library cells whose union is the program. Every tiling is correct, because a cell
*is* the subgraph it covers. Which tiling is chosen decides speed only.

**Locations.** Values that cross cell borders live in abstract locations `L0 … Ln` per class and in stack slots.
The counts come from the target table. Location assignment maps SSA values to locations; scheduling orders the
cells of a block. Both are passes over neutral data and are proved once for every table.

**Machine state never crosses a cell border.** Flags, partial results and implicit registers exist only inside a
row's bytes. Reusing them across two computations is possible only through a larger cell or family.

## 7. The target table

```
Target = { word, endian, locations : class → count, abi, features, memoryModel, rows : List Row }
Row    = { cell        : a library cell with its operand classes,
           constraints : tie(a, b) | fixed(a, location k) | clobbers(set) | scratch(count),
           bytes       : an encoding template: fixed bits and operand fields,
           features    : ISA extensions required,
           privilege, cost }
```

- A row says: "on this target, this cell with these operand classes is these bytes". The bytes may be one
  instruction, several, or a loop. GIR does not know and no proof looks inside.
- **`TargetOk T`** is decidable: every base cell has a row; every encoding template is a well-formed field
  layout; constraints name existing locations; `clobbers` and `scratch` stay inside the location counts.
- **Examples.** `x86-64 mul` is the row of "multiply at double width" with two `fixed` constraints. `adc` appears
  inside the row of the carry-chain family. `lea` is a row of an address-computation cell. AArch64 `madd` is the
  row of multiply-add; a target without it has no such row and tiles `mul` then `add`.
- **Features.** A row names the extensions it needs. A function compiled for a feature set carries the set as a
  requirement of its profile; multi-versioning is several variants and a dispatcher written in GIR.
- **ABI.** Calls, returns and system calls are cells whose rows carry `fixed` constraints from the checked ABI
  profile; nothing about a calling convention is in GIR.
- **Oracles and atomics.** `rdtsc`, `cpuid`, `rdrand` are rows of oracle cells under a named assumption, as the row of a
  counter or of a random source at source level. `memoryModel` matters only for `atomic` cells: the table states which
  row implements which ordering.
- **Vendor neutrality.** A row may use only behaviour that every CPU of the architecture defines. M runs on
  several vendors for that reason.

**Adding an architecture** is: write the table, decide `TargetOk`, run M on its CPUs. No semantics, no pass and no
proof is added.

## 8. The generic theorems (Lean first)

| Name | Statement | Proved |
|---|---|---|
| `gir_sem` | the small-step semantics of GIR over A and over B, with `Beh` | definition, with satisfiability lemmas |
| `lower_ok` | `Beh(gir p) = Beh(p)` for every core text `p` with `Local p` | Lean, generic |
| pass theorems | `Beh(pass P) = Beh(P)`, `FactsHold` preserved, cost bound kept | Lean, one per pass; that the code in Gabbro computes the pass is proved with `gkomp_computes` |
| `tile_ok` | every tiling of `P` denotes `P` | Lean, generic |
| `assign_ok`, `schedule_ok` | location assignment and scheduling preserve `Beh` for every `T` with `TargetOk T`, respecting every row's constraints | Lean, generic in `T` |
| `encode_inj` | a well-formed field layout encodes injectively | Lean, generic |
| `emit_ok` | under `Hardware T`, the bytes of a tiled program behave as the program | Lean, generic in `T` |
| `m_complete` | M covers every row the emitter can use | Lean, generic in `T`; a premise of nothing |
| `hardwareX86_in_S` | the rows of the x86-64 table that S has instructions for hold in S | Lean (E2) |
| `gkomp_computes`, `gkomp_correct`, `compiler_deployed` | the program `gkomp` computes this pipeline; its output keeps the promise; the deployed bytes are that program | PERFECT-MODEL §8.4 (E3, E4) |

Every bundle of premises gets its satisfiability lemma (AGENTS.md §2).

## 9. M and the hardware assumption

- **M is a set of GIR programs, the same for every architecture.** For each library cell it holds programs that
  exercise the cell at the boundaries of its operand classes and of its family parameter. A target runs the part
  of M whose cells have rows in its table.
- **Expected results** come from the GIR semantics in Lean, never from another compiler or CPU.
- **Complete** (`m_complete`): every row the emitter can use occurs in M in every operand class. The emitter
  only concatenates rows, so this covers every byte sequence a user binary can contain.
- **The emitter's shape contract** (proved in Lean): the bytes of a tiled program are the
  concatenation of its rows' encodings, with branch targets as operand fields. It is the only place where a
  cell-wise shape is required, and the emitter has it by nature.
- **What M shows:** every row was measured on silicon against its cell. That the Gabbro emitter writes, for every
  program, the bytes of the Lean reference is a logic proof about the emitter, as for every other function of the
  compiler.
- **`Hardware T`, the one named assumption:** every row's bytes compute its cell for all operand values, touching
  only the locations its constraints declare, in any surrounding code. It speaks about cells in neutral GIR terms
  and contains no instruction semantics. M is its evidence, not its proof.
- **M grows with the tables, not with the optimisations.** A new pass needs a proof and no new test; a new row
  needs tests and no new proof.

## 10. Pass proofs in this route

A pass is a function in Lean with its theorem over `gir_sem`, and a function of `gkomp` in Gabbro that is proved to
compute it (PERFECT-MODEL §8.8). The second proof is one of data structures and never speaks about the meaning of
programs. How a program with a proof gets into bytes that run it is the chain of PERFECT-MODEL §8.4, for `gkomp` as for
`gpruef`.

## 11. What is hard

| Point | Why | What limits the damage |
|---|---|---|
| location assignment as a direct proof | the largest single pass proof | proved once, generic in the table |
| machine state across cells | flag or partial-result reuse needs a larger cell | idiom cells and families; measured against C before more are added |
| rule equations over bit vectors | `bv_decide` is on the guardian's forbidden list | hand proofs, or a reflective procedure with its own soundness theorem |
| long rows | a row whose bytes are a loop is a larger assumption than one instruction | long rows stay few; what short rows can build is built in GIR |
| vector and loop passes | invariants over memory | region tokens and facts keep them local; unmeasured until one is done |
| weak memory | a row that implements an ordering must allow no more than B does | x86-TSO and RVWMO are inside B; AArch64 under the stated ordering duties of its rows (E5) |
| the 100 % target against `-O3` | every optimisation costs a proof | measure pass by pass; no speed claim before measurement |

## 12. Order of work

1. **E1.** `gir_sem` with its satisfiability lemmas; the base cells; the front from core text, form by form; `tile_ok`;
   `encode_inj`. Then one medium pass (GVN with memory per region), to measure what a pass proof costs before the others
   are planned.
2. **E2.** The table of x86-64 with `TargetOk`, the emitter with its shape contract, `emit_ok`, M for the base cells
   with `m_complete` and a first measured run, and `hardwareX86_in_S`.
3. **E3.** Location assignment and scheduling, generic in the table; the passes and idiom cells, each chosen by a
   measurement against C; the program `gkomp`.
4. **E5.** AArch64 first, then RISC-V 64 with length-parametric vectors, then accelerators. The privileged rows of
   x86-64 come before them, when the kernel needs them.

## 13. Speed

The target is the minimum per workload class of [PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) §2. The classes are
integer code, floating point, loops over arrays that a vectoriser takes, code full of pointers, calls and dispatch,
atomics and locks, and whole programs, among them the compiler. For each the geometric mean of the ratios to the faster
of the two C compilers is given, with the slowest program beside it; the time a compilation takes is measured with it. A
number names its processor, its flags and the command that gives it again.
