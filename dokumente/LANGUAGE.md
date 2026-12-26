# Gabbro - the language

What the language is, why it is built this way, and what it leaves out. This document contains no syntax and no rule
of its own.

| For | Read |
|---|---|
| the syntax, the static rules, the refusals, example programs | [SYNTAX.md](SYNTAX.md) |
| the guarantees, the model and the goal theorem | [PERFECT-MODEL.md](PERFECT-MODEL.md), whose first part stands by itself |
| what the model and the compiler owe for low-level forms | [LOW-LEVEL-SYNTAX-PLAN.md](LOW-LEVEL-SYNTAX-PLAN.md) |
| the machine IR and code generation | [MACHINE-IR-PLAN.md](MACHINE-IR-PLAN.md) |
| the order of the work | [PERFECT-MODEL.md](PERFECT-MODEL.md) §8, and for programs, cryptography and kernels [PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) |

## 1. The promise

The user of Gabbro writes the logic of a program and selects named facts about hardware and environment. The language
carries everything else: memory safety, freedom from races and deadlock, declared contracts and invariants, bounds,
isolation, information flow. Every clause that can be written goes to the checker. It gives one of three answers: the
clause holds; it does not, and these are the values that show it; or it was not decided within the steps the program
allows. The first is accepted, the others are refused, each by its name. Both of the first two are right for every
program, by theorem; the third says nothing about the clause. No proof of a clause is written, and no clause runs in the
program unless its author writes that, `check p else { ... }`.

Every error that can occur in an accepted program is a defect of the model, the checker or the compiler and is
repaired there. A result that the language defines and the program handles, such as the `else` of a refused
allocation, is not an error.

The promise rests on four assumptions: the program's own logic, the Lean kernel, the selected hardware rows and the
declared contract of the system below a hosted program.

Gabbro may not be called verified before the deployed checker and compiler are the ones in the statement of the goal.

## 2. The mechanisms

Five mechanisms carry all guarantees. A form that cannot be derived from them shows that one is missing.

| Mechanism | What follows from it |
|---|---|
| **Ranges.** An integer carries the range of its values | no overflow, no index outside, counters that end, no test at run time where the range decides |
| **Single ownership.** A value that stands for a resource is consumed exactly once | no use after the end, no leak, transfer to other contexts and devices, nonces used once, sessions that finish |
| **Authority as a value.** Memory, devices, spaces and keys are held, never looked up by a number. Who cannot be stopped from outside gets a memory of his own | confinement of components, devices and guests; no forged pointer |
| **Data inside its synchronisation.** Shared data is reached only through a lock, an atomic, a published version or a handover | race freedom without lists of protected names |
| **Bounded progress.** Every loop has a measure or a bound, every wait a deadline or an order | termination, no deadlock, response times |

## 3. Reasons for the main decisions

- **Refuse, never interpret.** An unknown version, a set reserved bit or a wrong length has a named outcome. A form
  without a rule in the model is refused, so that no program rests on something nobody defined.
- **Clauses only at module boundaries.** A contract is worth its line where another module relies on it. Inside a
  module the checker sees the body and infers what it needs.
- **Checking function by function.** Every function is checked against the interfaces it uses. The cost of a program
  is the sum over its functions, and a change stays local. What only the whole program can show, such as the order of
  locks or the deepest stack, is joined from a short summary that each function leaves (section 21.3 of SYNTAX.md).
- **A header says what a caller can use.** What he owes is written in names that he can read. An item of `uses` that is
  passed up through every layer is not noise: it says that a call waits, allocates or takes a lock. A layer gives such a
  set one name, so one more item changes one line and not every header.
- **No proofs of clauses by the user.** A clause that no search settles is refused, and the program is changed: a clause
  more in between, or a check with a way out. So an accepted program needs nothing but its text and bounded time. Who
  wants to prove more about a program does so in Lean, over its exported text, and nothing waits for it.
- **What is meant can be said.** A function that nobody runs may say what a value means, in numbers without a width and
  by calling itself. So the header of a parser holds its grammar, and that of a sum its result, and the checker compares
  the code with it.
- **Tests are written.** A test at run time is a branch with an `else`. Hidden tests would hide a cost and a way to
  fail.
- **Orders of atomics are written, barriers are not.** An order states what the program relies on. Which instruction
  realises it is a matter of the target.
- **Foreign code outside the address space.** A fault in foreign code then yields wrong answers and nothing worse.
- **Exact and approximate operations have different names.** An exact operation gives the same result with and without
  a hardware unit. An approximate one gives some result within a stated error, and a program that promises to be
  deterministic cannot use it.
- **Who holds what is a type.** One verb acquires a right and returns a value that names the thing, its holder and the
  right. Wrong use then has no spelling, so there is no rule to remember.
- **Platform facts in one place.** A kernel that names roles instead of addresses is one source for all targets.

## 4. What does not exist

Null, pointer arithmetic, conversion of numbers to references, uninitialised reads, implicit conversion, exceptions and
unwinding, inheritance, garbage collection, destructors that run unseen, function values that hide a borrow or an
allocation, macros and a preprocessor, reflection, assignment as an expression, mutable globals without synchronisation,
inline assembly, foreign function declarations, a mode of the compiler that changes numerical results, and a built-in
interface of an operating system.

## 5. The checker

The checker is a program in Gabbro. It searches as it likes, and it is proved for every text that what it accepts keeps
the rules and what it calls false is false (PERFECT-MODEL §3.2). It is a sequence of passes: names and modules; types
and ranges; layouts; ownership and borrows; loops and measures; effects, lock order and waiting; clauses; handovers and
races; labels; sessions; budgets and times; and the check of a platform description. A pass has a cost bound with a
stated degree (PERFECT-MODEL §8.5), and for each refusal there is a program that shows it and one next to it that is
accepted. The list of refusals is section 27 of SYNTAX.md.

## 6. Code generation

What the checker decided is absent from the output: ranges, clauses, labels, ownership and measures cost no byte. The
same source with the same seed gives the same bytes. The end compiler, written in Gabbro, goes through a machine IR to
native code for each target; every pass has its theorem, and no single output is checked. A small first compiler for
x86-64 with one pattern of bytes per form exists only to build it.

### 6.1 Three architectures

How each form of [SYNTAX.md](SYNTAX.md) is realised. The tables are information, not part of the definition. "n" marks
a form that needs several instructions, "call" one that asks the firmware or another processor, "-" one that the
architecture lacks; there the form is refused or its result is computed by code.

| Form | x86-64 | AArch64 | RISC-V 64 |
|---|---|---|---|
| `on arrival(.kernel)` | n: from real, protected or long mode | n: from EL3, EL2 or EL1 | n: from M or S mode |
| `s.activate(q)` | `mov cr3` with tag | `msr ttbr0_el1`, `isb` | `csrw satp`, `sfence.vma` without tag |
| `take_back` from a space of this processor | `invlpg`, `invpcid` | n: `tlbi`, `dsb`, `isb` | `sfence.vma` |
| `take_back` from any other space | n, call: `.call` interrupt, or `invlpgb`, `tlbsync` where present | n: `tlbi ...is`, `dsb ish`, `isb` | call: firmware fence, or `.call` interrupt |
| translation entry: rights | P, W, U, NX | AP, UXN, PXN, AF | V, R, W, X, U |
| entry: `kind` | PAT index | MAIR index, shareability | `Svpbmt` bits, or fixed by the memory map |
| entry: accessed, dirty | hardware | hardware with `HAFDBS`, else by a fault | hardware with `Svadu`, else by a fault |
| entry: global, tag | G, PCID | nG, ASID | G, ASID |
| execute only | - without protection keys | yes | yes |
| `user.run` in | n: `swapgs`, `sysretq` or `iretq` | `eret` | n: `sret`, `sscratch` |
| `user.run` out, `.call` | `syscall` | `svc` | `ecall` |
| `user.copy_in` | `stac`, `clac` around the copy | `PAN` cleared, or unprivileged loads | `SUM` set around the copy |
| interrupts off and on | `cli`, `sti` | `msr daifset`, `daifclr` | `csrc`, `csrs sstatus` |
| `cpu.priority(p)` | `cr8` | `ICC_PMR_EL1` | threshold of the controller; `-` for local lines |
| `on interrupt`, end | n: descriptor table, `iretq`, local controller EOI | n: vector table, `IAR`, `EOIR`, `eret` | n: `stvec`, claim, complete, `sret` |
| `.unmaskable` | NMI | pseudo or real NMI where present | `Smrnmi` where present, else - |
| `nested: true` | n: task priority register, then `sti` | n: `ICC_PMR_EL1`, then `daifclr` | n: threshold of the controller, then `sstatus` |
| `period:` | n: the line masked at its controller, opened again by the timer | the same | the same |
| `x.cause()`, `x.address()`, `x.position()` | number and error code, `cr2`, saved `rip` | `ESR_EL1`, `FAR_EL1`, `ELR_EL1` | `scause`, `stval`, `sepc` |
| stack of `.fatal` | a stack of the interrupt stack table | n: the entry tests `sp`, then takes another | n: `sscratch`, then another `sp` |
| `line: .counter` | performance interrupt of the local controller | interrupt of the PMU | `Sscofpmf` |
| `.user_interrupts` | user interrupts, `uiret` | - | - |
| `interrupts.call` | local controller, ICR | SGI | firmware call or IMSIC |
| `interrupts.call_unmaskable` | local controller, ICR with delivery as NMI | SGI of the group of the unmaskable line where present | `Smrnmi` with an `IMSIC` file for it where present, else - |
| `timer.set` | deadline register or local counter | `CNTP_CVAL_EL0`; in a guest `CNTV_CVAL_EL0` | `stimecmp` or firmware call |
| `time.now` | `rdtscp`, `lfence; rdtsc` | `isb`, `CNTPCT_EL0`, the counter of `timer.set`; in a hosted program and a guest `CNTVCT_EL0` | `rdtime` |
| `from_now` in a domain above `.public` | hosted: a call of the system, `clock_gettime`; in a kernel n: an interrupt to itself whose entry, of a public domain, reads the counter | the same | the same |
| the end of a wait `until:` in a hosted program | the absolute time to `futex`, or to a `timerfd` that `ppoll` waits for together with the file | the same | the same |
| `cpu.wait_for_interrupt` | n: `sti; hlt; cli`, whose first two are not separated | n: `wfi`, then on and off | n: `wfi`, then on and off |
| `cpu.available()` | hosted: a call for the processors of the thread, `sched_getaffinity`, and the quota of its group; in a kernel the processors that were started | the same | the same |
| `cpu.relax` | `pause` | `yield`, `isb` | `pause` |
| `cpu.start` | n, call: INIT, SIPI | call: PSCI | call: SBI HSM |
| `cpu.switch` registers | n: general registers, `rsp` | n: `x19` to `x30`, `sp` | n: `s0` to `s11`, `ra`, `sp` |
| `cpu.switch` vector state | `xsave`, `xrstor` | n: `stp q...`, SVE | n: `fsd`, `vs8r.v` |
| `per_cpu` | `gs` | `TPIDR_EL1` | `tp` |
| load `.relaxed` | plain `mov` | n: `ldr` and a branch on the value | n: `ld` and a branch on the value |
| `fetch_...`, `swap`, `compare_exchange` with `.relaxed` | as below | n: the same branch behind it | n: the same branch behind it |
| load `.acquire`, store `.release` | plain `mov` | `ldar` or `ldapr`, `stlr` | n: `fence` around, or `Zalasr` |
| `load`, `store` in a loan for `.shared` without `.device_coherent` | the same; every device sees the caches | the same on memory that is not cached, where one step that reads and writes is not promised | the same on memory of the kind `NC` by `Svpbmt`, or fixed by the memory map |
| store `.sequential` | `xchg` | `stlr` | n: `fence`, `sd`, `fence` |
| `compare_exchange` | `lock cmpxchg` | `cas` | `Zacas`, else - |
| `compare_exchange_weak` | as above | as above | `Zacas`, else `lr`, `sc` once |
| `set_bit`, `clear_bit` | `lock bts`, `lock btr` | `ldset`, `ldclr` | `amoor`, `amoand` |
| `fetch_add` | `lock xadd` | `ldadd` | `amoadd` |
| `add`, `sub` | `lock add`, `lock sub` | the same with no register for the value before | the same with `x0` |
| `fetch_min`, `fetch_max`, `min`, `max` | - | `ldsmin`, `ldsmax` | `amomin`, `amomax` |
| `fetch_and`, `fetch_or`, `fetch_xor` | - | `ldclr`, `ldset`, `ldeor` | `amoand`, `amoor`, `amoxor` |
| `and`, `or`, `xor` | `lock and`, `lock or`, `lock xor` | the same | the same |
| `fetch_add`, `swap` of 1 and 2 bytes | `lock xadd`, `xchg` | `ldaddb`, `swpb` and the like | `Zabha`, else - |
| `fetch_add`, `add` of floats | - | `ldfadd` with `FEAT_LSFE`, else - | - |
| `cpu.interrupts_off` for one lock | flags saved in a register | `daif` saved in a register | `csrrci`, value kept |
| `atomic_double` | `lock cmpxchg16b` | `casp` | `Zacas`, else - |
| `wait_while` for a processor | `monitor`, `mwait` or `umwait`, else sleep | `wfe` | `Zawrs`, else sleep |
| caches at `lend` and `take_back` where the device does not see them | `clwb`, `clflushopt` | `dc cvac`, `dc civac`, each with `dsb` | `cbo.clean`, `cbo.flush` with `Zicbom`, else - |
| `code.publish` | call: a serialising instruction on each processor | n, call: `dc cvau`, `ic ivau`, `dsb`, and `isb` on each | n, call: `fence.i` on each |
| `d.r.start` | `sfence` for streamed data, else plain | `dmb oshst` | `fence w,o` |
| `loan.before_device` | nothing; `sfence` behind streamed stores | `dmb oshst` | `fence w,o` |
| the order behind a register or a value that tells what a device wrote | nothing | `dmb oshld` | `fence i,r` |
| `loan.before_reading` | `mfence` | `dmb osh` | `fence w,r` |
| ports | `in`, `out` | window of the bus | window of the bus |
| `memory.prefetch` | `prefetch` | `prfm` | `Zicbop`, else nothing |
| closing `.instruction_time` | `DOITM` and a model register for the prefetcher, only for the system below; processors without that mode and without such a prefetcher promise it | `DIT`, also in a program, where it holds the prefetcher too; else open | nothing to set: `Zkt` and no such prefetcher promise it, or the channel stays open |
| no load passes an earlier store | `SSBD`, a call of the system for a program; else `lfence` | `SSBS`, also in a program; else `ssbb` | the promise `.no_store_bypass` |
| closing `.clock_frequency` | clock without turbo steps | clock fixed by the platform | the same |
| calls `to firmware` | table of functions with the calling rules of the firmware | `smc` or `hvc` | `ecall` with extension and function number |
| `messages`, `message_target` | address of the local controllers, or an entry of the remapping unit | `ITS` or `GICv2m` frame | file of the `IMSIC` |
| `loans.room` for a device that no unit stands before | n: its second memory, the copy is a call of the program | the same | the same |
| `cpu.speculation_barrier` | `lfence` | `sb`, or `dsb; isb` | none is specified; needs the promise, else refused |
| `bits.count_ones`, `leading_zeros` | `popcnt`, `lzcnt` | `cnt`, `clz` | `Zbb`, else n |
| `bits.carryless_multiply` | `pclmulqdq` | `pmull` | `Zbc`, else n |
| `bits.deposit`, `collect` | `pdep`, `pext` | n: moved to a vector register, `bdep`, `bext` with the bit extension of SVE2, else code | n |
| `add_carry` | `adc` | `adcs` | n: `add`, `sltu` |
| `multiply_wide` | `mul` | n: `mul`, `umulh` | n: `mul`, `mulhu` |
| `a +\| b` for vectors | `padds`, `paddus` for 8 and 16 bits, else n | `sqadd`, `uqadd` | `vsadd`, `vsaddu` |
| `simd.multiply_fixed`, `average` | `pmulhrsw`, a comparison and an exclusive or; `pavgb` | `sqrdmulh`, `urhadd` | `vsmul`, `vaaddu` with the rounding mode set |
| `simd` | SSE to AVX-512 | NEON, SVE | V |
| `mask.to_bits` | `pmovmskb` | n: `shrn`, or `addv` with weights | `vmv.x.s` of the mask |
| `simd.absolute_difference`, its sum | `psadbw` for the sum of bytes | `uabd`, `uabal` | n: `vwsubu`, `vmax` |
| `cipher` rounds, also inside `crypto` | `aesenc`, `sha256rnds2` | n: `aese`, `aesmc`, `sha256h` | `aes64esm`, `sha256sum0`, else n |
| directed rounding | embedded rounding, or n: mode set and reset | n: mode set and reset | a field of the instruction |
| `shuffle`, `table_lookup` | `pshufb`, `vpermb`; for lanes outside the table a saturating addition or a mask before | `tbl` | `vrgather` |
| `fma` | `vfmadd` | `fmadd` | `fmadd.d` |
| `random` | `rdseed` | `RNDRRS` where present | `seed` where present |
| `guest.run` | `vmlaunch` or `vmrun`, by processor | `eret` to EL1 | `sret` with `hstatus` |
| `iommu` | two kinds, by platform | SMMU | IOMMU |
| `j.persist` | n: `clwb`, `sfence` | n: `dc cvap`, `dsb` | `Zicbom` where the platform promises it |
| `counters`; `debug.watch`, on every processor | PMU; call: `dr0` to `dr3` | PMU; call: `DBGWVR` | `hpmcounter`; call: `Sdtrig` |
| `power.off`, `suspend` | firmware tables | call: PSCI | call: SBI |

Differences that no neutral form removes: an unmaskable interrupt, execute-only pages, double-width atomics and a
speculation barrier are missing on some processors. A program that uses one is refused there unless it stands under
`when target.has(...)` with another body.

### 6.2 Vectors

What the vector units can do, the form for it, and what is missing. "Loop" is a loop of section 9.4 of SYNTAX.md, with
`on lanes` or without; the other names are functions of `simd`, `bits`, `cipher`, `float` and `matrix`. Every form has a
result on every target; where the instruction is missing it is computed by others.

| The processor | x86-64 | AArch64 | RISC-V 64 | Form |
|---|---|---|---|---|
| arithmetic, comparison, choice | SSE, AVX2, AVX-512, AVX10 | NEON, SVE | V | loop; operators of `vec`, `choose` |
| lanes left out, kept or zero | mask registers, merging and zeroing | predicates | `v0`, `vma` | `if` in a loop; `choose(m, a, b)` |
| the last incomplete vector | a mask; before AVX-512 single passes | `whilelo` | `vsetvli` | loop; `load_or`, `present` |
| reading ahead of an exit | loads that stay inside the slice; masked ones | the same; first-fault loads | the same; `vle8ff` | `break` or `return` in a loop |
| places named by data | `vgather`, `vscatter` | gather, scatter of SVE; else lane by lane | `vluxei`, `vsuxei` | an index in a loop; `load_at`, `store_at` |
| groups of 2 to 4 elements | shuffles | `ld2` to `ld4` | `vlseg` | fields of a record in a loop; `load_groups` |
| shuffle, table of bytes, two tables | `pshufb`, `vpermb`, `vpermi2b` | `tbl` with 1 to 4 registers | `vrgather` | `shuffle`; `table_lookup` with a longer table |
| lanes moved together, and apart | `vpcompress`, `vpexpand` | `compact`; `tbl` | `vcompress`, `viota` | `compress`, `expand`, `mask.count` |
| three bits to one | `vpternlogq` | `bsl`, `eor3` | n | operators; `bits.choose` |
| sums that stop at the ends, averages, distances | `padds`, `pavgb`, `psadbw` | `sqadd`, `urhadd`, `uabd` | `vsadd`, `vaaddu`, n | `+\|`, `average`, `sum_differences` |
| products of bytes added to words | VNNI | `sdot`, `udot`, `usdot` | `Zvqdotq`, else n | `dot`; in a loop `total += a[i] as i32 * b[i] as i32` |
| products of 52 bits | IFMA | n | n | `multiply_add_low_52`, `multiply_add_high_52` |
| counts, leading zeros, rotation in each lane | BITALG, VPOPCNTDQ, `vplzcnt`, `vprolv` | `cnt`, `clz`, `xar` | `Zvbb` | `bits.count_ones(v)`, `leading_zeros`, `rotate_left` |
| any map of the bits of a byte | GFNI | n | n | `affine_bytes` |
| rounds of ciphers in every 16 bytes | VAES | `aese`, 16 bytes | `Zvkned` | `aes_round` with `N` bytes |
| products without carry in every lane | VPCLMULQDQ | `pmull`, `pmull2` | `Zvbc` | `bits.carryless_multiply(v, w)` |
| `f16`; `bf16` | FP16; conversions of BF16 | FP16; `bfcvt` | `Zvfh`; `Zvfbfmin` | `vec[f16, N]`; `vec[bf16, N]` and `as` |
| rounding in the instruction | embedded rounding of AVX-512 | the mode set and reset | the mode set and reset | `float.add(a, b, .up)` |
| tiles | AMX | SME | - | `tile`, `matrix` |
| more registers, three operands, compares under a condition | APX | base | base | none: the compiler uses them |

*The length.* A loop has no length, `vec[T, .native]` that of the processor, `vec[T, 16]` always 16 lanes. So one text
computes 4 lanes of `f32` in 128 bits, 8 in 256 and 16 in 512; SVE and V learn the number when the program starts and go
on to 2048 bits. A fixed vector longer than the registers takes several of them, a shorter one a part. On x86-64 the
versions are those of 16, 32 and 64 bytes: the base, AVX2 with `FMA` and `BMI`, and AVX-512 or AVX10 with its masks. A
processor whose AVX10 ends at 256 bits runs that of 32 bytes. The policy `vectors:` leaves out what a program
does not need.

*What has no form of its own*, and why:

| Missing | Until then |
|---|---|
| counting into places that data names, `counts[k[i]] += 1`, with the detection of conflicts (`vpconflictd`, `histcnt`) | an ordinary loop, which the compiler may compute that way; `on lanes` refuses it, since whether it pays depends on the data; section 19.8 on accelerators |
| keeping the elements that fit, `if p { out[n] = x; n += 1; }`, and running sums | `compress` and `mask.count` for the first; both are ordinary loops, for each pass needs the number before it |
| the place of the smallest element | the smallest with `min` in one loop, its place with `break` in a second one |
| pairs of products of `bf16` in `f32` (`vdpbf16ps`, `bfdot`) | its rounding is that of no operator, so it belongs to `matrix.multiply_add_approx`, whose bound covers it |
| pairs of products held within the ends of a type (`vpdpbusds`, `pmaddubsw`) | a body with a row, `add_pairs` in section 24.1 of SYNTAX.md |
| products in the field of 256 elements by themselves (`gf2p8mulb`), and unaligned fields of 8 bits (`vpmultishiftqb`) | `affine_bytes` for a constant factor; shifts and `as u8` |
| rounds of SM3 and SM4 | ordinary code, constant in time |

### 6.3 Accelerator families

| Form | RDNA, CDNA | Xe | families behind a vendor compiler |
|---|---|---|---|
| `.checked_code` | yes | yes | no: results of kernels are outside values (section 19.7 of SYNTAX.md) |
| `lane`, `group` | wave of 32 or 64, workgroup | SIMD 16 or 32, thread group | warp of 32, block; or as the intermediate form says |
| `group.memory` | LDS | SLM | shared or workgroup memory |
| `group.barrier` | `s_barrier` | barrier message | barrier of the intermediate form |
| `atomic` in group memory | LDS atomic | SLM atomic | scoped atomic |
| `subgroup.shuffle`, `add` | `permute`, n for sums | register regions, n for sums | subgroup operations |
| `grid.barrier` | GWS where present, else - | - | cooperative groups where present |
| `matrix.multiply_add_approx`, `multiply_add` of integers | matrix instructions from RDNA3 and in CDNA, else `dot` | XMX | tensor cores by cooperative matrix |
| `matrix.multiply_add` of floats | n: `fma` lane by lane | n: `mad` lane by lane | n: ordinary code |
| `matrix.rows`, `columns`, `inner` | shape of the instruction, else 1 | shape of the instruction, else 1 | the shape that the driver names, else 1 |
| `lane.index` | n: from the group's and wave's numbers | n: from the thread's numbers | n: computed, since the numbering of subgroups is not promised |
| `place`, `appender` | loads and stores; for `reserve` one load and at most one atomic add | the same | the same |
| `.ordered_groups`: `grid.scan_add`, `reserve_in_order` | the ordered add of GWS or GDS where present, else a chain of atomics in memory: groups start in order | a chain of atomics where the row promises that a group that has begun runs on, else - | the same |
| `fold`, `scan_add` of a group | n: over the lanes of a wave, then group memory | the same | the same; for whole numbers the subgroup operation |
| `add` on floats | `global_atomic_add_f32` | atomic float message | where promised, else a loop |
| `texture` | image instructions | sampler messages | operations of the intermediate form |
| `rays` | n: `image_bvh_intersect_ray` for each node, the walk in the kernel | ray unit by its messages | ray unit where the vendor's compiler or the instructions of the family reach it, else n: a walk in the kernel |
| `lane.regroup` | - | thread sorting unit | where promised |
| `packing.unpack` | n: a kernel | n: a kernel | the copy unit where it unpacks, else n: a kernel |
| `video` | the unit for video through its rings | the unit for video through its commands | the vendor's driver as a party |
| dispatch | packet in a user queue | command in a ring or batch | queue of the vendor's driver as a party |
| `.unified_memory` | on parts with one memory | on parts with one memory | where promised |

Tensor processors and signal processors have one lane per core and their array or vector unit as `matrix` or `simd`;
what cannot run kernels at all is driven as a device with questions. A family without a public instruction set rests
on the vendor's compiler as section 19.7 of SYNTAX.md says: its code is confined like a guest, and its results are
outside values.

## 7. Reports about slow code

The compiler reports code that it knows to be slow and may not change by itself. A report never affects acceptance,
meaning or output. It appears if three things hold: the cost is known (from the inferred `costs`, from the emitted
code, or as a missed optimisation), the place is hot (in a loop, or at least a quarter of the cost of its function),
and a cheaper form exists that needs a decision of the writer.

| Report | Cheaper form |
|---|---|
| a filtered scan of a large array | an index as a second array with an invariant |
| two nested scans that compare one field | a table keyed by this field |
| a count or existence test over one array in a loop | a counter `n += 1`; the checker knows what the passes add |
| the same test in each pass of a loop | one test before the loop, or an invariant |
| an ordered sum of floats that prevents vectors | `on lanes(N)` |
| a dynamic call in a loop with one implementation | a generic parameter |
| a call through a function value in a loop | a function as a constant parameter |
| a lock taken in each pass | one lock around the loop |
| `.sequential` in a hot loop | `.acquire` and `.release` where they suffice |
| a bit field written in a hot loop | a separate field |
| a host call in each pass | an operation for several items |
| many instances of a generic declaration | `dyn` or fewer parameters |
| recursion with a large measure | a loop |
| a loop that could not use vectors, with the reason | what the reason names |

A report names its cost, for example `65536 passes of 7 steps, 93 % of close_all`. What is built from which texts says
the project file ([SYNTAX.md](SYNTAX.md), section 21.5).
