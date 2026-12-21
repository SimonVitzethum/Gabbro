# Low-level syntax: one neutral language from the reset vector to the kernel

The forms of this plan are built as steps S1b (reference AST) and S6L of [PERFECT-MODEL.md](PERFECT-MODEL.md) §8,
on the same level as every other form; the goal theorem they serve is PERFECT-MODEL §2. Where this plan speaks of
the goal statement, PERFECT-MODEL decides.

The syntax below is not accepted until its canonical Lean rules exist in `core/` (AGENTS.md §2: the model comes
first). Its implementation targets are the Lean model, the parser/exporter and the checker (rows L0–L18 of
PLAN-COMPILER-READY §3), then the compiler on GIR (C, K); until a form is modelled in `core/`, it is refused.

## 1. The rule

1. **Every machine-level concept a kernel needs is a statement or declaration of the language** with a rule of
   the model over the neutral architectural state (§3). Concepts, not instructions: "activate this address space",
   not "write CR3"; "jump into the 64-bit kernel state", not "set EFER.LME, set CR0.PG, far jump".
2. **GIR, its cells and the target table are the compiler's and the model's business.** No user source names an
   instruction, a GIR cell, a target row or a function standing for one instruction. The compiler lowers each
   construct to GIR cells, the table gives the bytes, and one generic theorem per construct covers every program.
3. **What a source may name that is specific to a platform** is exactly three kinds of data, all in a *platform
   unit* (§6): **registers** (system/model-specific registers and device registers, by number or name, width, field
   layout and access), **addresses** (device windows, I/O ports, fixed physical places such as the reset vector or
   a low-memory window) and **environment interfaces** (firmware services such as UEFI, PSCI or SBI, with declared
   contracts). The kernel proper — boot path, memory management, translation, interrupts, cores, threads, guests,
   system calls — is the same source text on x86-64, AArch64 and RISC-V 64. Device protocols are not registers:
   drivers stay per device behind a common driver interface and are chosen by compile-time selection (§4.10).
   **Registers that a construct manages are reserved** (translation roots, protection and memory-type controls,
   vector bases, privilege and interrupt state, virtualisation and IOMMU controls): the platform unit cannot declare
   them. Any other system register needs a modelled effect on the neutral state and the ledger; a register whose
   effect is not modelled is refused, and a hardware contract never stands in for the missing language rule.
4. **No assembly, no `unsafe`, no number as authority** (AGENTS.md §2). There is no assembly text, no instruction
   string, no `asm` block and no per-body certificate anywhere. A number never grants memory, a device or code.
5. **Boot starts wherever the chosen boundary is, down to the reset vector.** Code can be written for any execution
   state the hardware has, 16-bit real mode included; a transfer between states is one statement.


## 2. Authority is held, never looked up

The authority ledger (live spans, spaces, permissions, memory class, ownership, epoch, per-core execution state) is
part of machine state in the model and is tracked statically by the checker as a typestate of each code point. The
user never passes it around. Authority over memory, devices and code is a value the code holds (a region, a device
value, a code value); a number only selects inside such a value, with a check (§4.2, §4.6). Privileged operations are
constructs of the language (§4), never functions standing for one machine instruction over a threaded context.

## 3. The neutral architectural state (model)

Per core: execution state (§4.1: width, privilege, translation on/off and active space, guards), interrupt mask and
priority, installed vector table (generated), per-core base, the extended register state (float and vector
registers), the core's identity and run status (parked, started, stopped). Global: physical memory with its
ownership ledger and epochs, translation tables, device register state (A2: history-dependent), the environment
services still alive. Every construct below is one rule over this state in the model (and in machine B for its
interleavings); every intermediate observable step stays visible to the rely. Architectural nondeterminism is
covered universally, never resolved to an observed result.

## 4. The constructs

Final spelling follows the canonical Lean grammar review. Each construct lists its x86-64, AArch64 and RISC-V 64
lowering to show that the source is neutral (the lowering column is compiler work, never user code).

### 4.1 Execution states and transfers

```gabbro
// Declared once per kernel (neutral); a platform names its arrival states (reset, firmware, further core).
state kernel  { width 64, privilege kernel, translation on, guards { no_execute, user_access, user_exec } }
state flat64  { width 64, privilege kernel, translation off }

// A code item declares the state it runs in; the checker refuses a call or jump from any other state.
code reset_entry in platform.reset {            // x86: 16-bit real mode; AArch64: EL3/EL2; RISC-V: M-mode
    let ram   = platform.reset_ram();            // the RAM region the reset contract names (§4.2)
    let (boot_tables, rest) = ram.split_pages(16);
    let space = boot_space(boot_tables, image);  // identity map of the image, built with `map` (§4.3)
    jump long kernel_main(rest) into kernel with space;
}

code kernel_main(ram: region<normal, rw>) in kernel -> never { … }
```

- `state S { … }` names an execution state: operand width (16, 32, 64), privilege (`machine`, `hypervisor`, `kernel`,
  `user`), translation (`off`, `on`), guards (no-execute, kernel access to user memory only through §4.7, kernel
  execution of user pages forbidden). A platform declares which states exist and which are arrival states; a
  state a target lacks is refused by name for that target.
- `code f(…) in S { … }` compiles `f` for state `S`. Every ordinary language form is allowed in every width; the
  table's rows for that width tile it (performance in 16/32-bit code is irrelevant, correctness is not).
- `jump f(args);` transfers to a named code item in the SAME state without return (a tail transfer; the type of the
  current item is `never` there). No address becomes a destination.
- `jump long f(args) into S [with space s] [stack t];` transfers to a named code item in ANOTHER state. The
  compiler generates the complete sequence: x86-64 16→32→64 (generated descriptor table, protection enable, far
  jump, PAE, long-mode enable, translation root, paging enable, far jump), AArch64 EL3/EL2→EL1 (generated system
  register setup, exception return), RISC-V M→S (status, trap delegation, translation register, `mret`). Model
  rule: preconditions (the target code is mapped executable at its address in `s` AND in every intermediate
  translation regime the sequence passes, the stack is owned and mapped, the arguments fit the target state, the
  tables the sequence loads are owned and unchanged by other cores) and an abstract state change. That abstraction is
  admitted only through a **proved transition protocol per target**: a lowering invariant over every intermediate
  architectural state (continuity of the executing code, temporary mappings, descriptor and table accesses, stack
  establishment) and over every event the manual allows in it — maskable interrupts are masked, an NMI, fault or
  machine check in an intermediate state reaches a defined generated handler or is a named terminal outcome of the
  model, never an undefined state. Other cores observe only the declared table writes. The arguments arrive as
  ordinary parameters. Lowering to user privilege is not a `jump long`: it is `enter guest` (§4.7).
- `wait for interrupt;` and `stop core;` (`never`) are statements; `cpu.cycles()` reads the cycle counter.
- **Capabilities** come from a compiler-managed descriptor, not from a raw query: `cpu.caps` is filled by generated
  discovery code through the privileged or environment mechanism each target has (x86-64 CPUID including the
  XSAVE component enumeration; AArch64 ID registers readable at EL1; RISC-V the ISA string of devicetree or ACPI
  RHCT and SBI probing, since `misa` is readable only in M-mode). `cpu.has(f)` reads it; the extended-state
  layout and size of §4.5 are derived from it and from the enabled component set.

### 4.2 Memory authority without contexts

- `address<S>` is inert data with a space (`physical`, `virtual`, `port`, `guest_physical`, `io_virtual`) and the
  width of that SPACE, never the operand width of the state: physical addresses have the target's physical width
  even in 16-bit code (the x86-64 reset fetch at `0xFFFFFFF0` uses a hidden segment base; segmented and reset
  address formation stay inside the target model and the lowering, proved against region extents). Arithmetic on
  addresses is free (sums, products, masks, values read from tables, devices or the network); only overflow of the
  space's width takes a failure channel. Equal numbers do not imply authority; a physical and a virtual address are
  different types; no address becomes a code destination.
- **Raw memory is owned as regions from the first instruction.** An arrival state's contract hands the code its
  initial regions: `platform.reset_ram()` (the reset contract: hardware), the UEFI memory map (`FirmwareHandoff`),
  the loader's memory description (`BiosHandoff`). A region `region<normal, rw>` knows its physical extent. The
  same contract hands over the **device space**: every physical range (and on x86-64 every port) that the contract
  does not assign to memory of any kind, as one region of class `device` (§4.6).
- `r.split_at(a)`, `r.split_pages(n)`, `merge(r1, r2)` move authority by proved partition; `r.view as T` gives a
  typed view (representation, endianness and layout proofs; uninitialised bytes are written before read, L3);
  `r.address()` reads the inert start address for tables and devices.
- **A computed address selects inside held authority.** `r.at(a, n) else outside` takes any address `a`, however
  it was computed, and yields the sub-region `[a, a+n)` of `r` as a scoped borrow, or the `else` channel when the
  span is not entirely inside `r`. The check is compiled as a comparison against `r`'s extent and is removed where
  the compiler proves it. A number alone never yields a region: the authority is `r`, the number only chooses the
  place.
- Reuse and revocation follow the epochs of L1 and the quiescence rules of §4.3.

### 4.3 Address spaces and translation

```gabbro
let s = space.new(tables);                  // tables: an owned region; format is the compiler's
map(s, virt, frames, normal, rights { read, write }) else full;
protect(s, virt, n, rights { read });
let pending = unmap(s, virt, n);            // a revocation token, not yet the frames
let frames  = flush(pending);               // generated shootdown to every possible user; then the frames
activate s;                                 // installs the root on this core
```

- The table format (x86-64 4/5-level entries, AArch64 descriptors with granule, RISC-V Sv39/48/57) is target
  knowledge in the compiler; the user maps regions, never writes an entry. Large pages are chosen by the compiler
  where extent and alignment allow; a kernel never writes a page size as a literal but uses `target.page_size`
  (4 KiB, or 16/64 KiB granules).
- **Memory kinds are defined by observable properties**, not by one target's attribute names: cacheable or not,
  idempotent or not (may a load be repeated or done speculatively), gathering and reordering allowed or not,
  write combining allowed or not. `normal` = cacheable, idempotent; `uncached` = non-cacheable but idempotent
  memory; `device` = non-idempotent, no gathering, ordered; `write_combining` = non-cacheable, idempotent,
  gathering allowed. The compiler lowers them to PAT/MTRR, MAIR or Svpbmt (`NC` for `uncached`, `IO` for
  `device`). A device region can only be mapped as `device`; a kind the target or the region cannot realise is
  refused, and a fallback is written explicitly through compile-time selection (§4.10), never chosen silently.
- **Shootdown and reuse.** A space records its possible users (cores that have it active or may activate it) and a
  mapping generation. `unmap` makes the entries invalid and returns a revocation token; `flush(token)` emits the
  inter-processor interrupts, the generated flush handler and the acknowledgement wait to EVERY possible user, or
  bars a core from activating the space until it has synchronised with the new generation; only then does it
  return the frames (x86-64 IPI + `invlpg`/`invpcid` with PCID handling, AArch64 broadcast `tlbi … is` + `dsb ish`
  + `isb`, RISC-V SBI remote fence or IPI + `sfence.vma` with ASID; global mappings are flushed without ASID
  restriction because ASID-selective fences exclude them). Concurrent `map`s of the same range are serialised by the
  space's lock discipline, so no old entry can be reinstalled. Theorem: after `flush` no core translates the range
  by an entry of an earlier generation, so the frames may be reused. ASID/PCID reuse goes through the same protocol.
- Two virtual aliases share one physical identity (L6); `Mmu` (hardware) says the unit translates by the installed
  tables and caches as the architecture manual says.

### 4.4 Interrupts, exceptions and entries

```gabbro
entry timer interrupt priority 2 stack per core { … }
entry page_fault exception (f: fault_info) { … }
entry nmi nonmaskable stack own { … }            // lock-free code only, own stack
entry machine_check stack own -> never { … }
entry double_fault fatal stack own -> never { … }
interrupts off { … }                               // scoped per-core mask, restored on every exit
priority at least 3 { … }
send interrupt timer to core k;                    // inter-processor interrupt
```

- The compiler generates the vector table (IDT with gates and IST stacks, VBAR table, `stvec` table) and every
  entry/exit frame from the declarations (L5, one generic theorem per frame kind). Interrupt numbers that differ
  per platform are platform register/address data (§6), bound to the neutral names.
- The interrupt controller's architectural part and the per-core timer are constructs, not drivers, because every
  target has a different one: `route line l to core k priority p`, end-of-interrupt generated in the entry frame,
  `timer.at(t)` / `timer.after(d)` per core (x86-64 local APIC with TSC deadline, AArch64 GIC CPU interface and
  generic timer, RISC-V AIA/PLIC with Sstc or the SBI timer). The platform unit names the controller kind and its
  addresses; external interrupt sources behind it are ordinary devices.
- `nonmaskable`, `machine_check` and `fatal` entries are not blocked by the ordinary interrupt mask; their delivery
  is exactly what the manual specifies, including its blocking rules (x86-64 blocks further NMIs until the NMI
  handler's return; a machine check during a machine check shuts the processor down), which the model states as
  named terminal outcomes. The checker allows only lock-free code there (no lock, no wait, no allocation), on a
  declared own stack. A platform that lacks an event kind refuses an entry declared for it; a portable kernel
  declares such an entry under compile-time selection (§4.10).
- An entry reachable from foreign code (`entry syscall`, `vm_exit`, `monitor_call`, a module or service entry
  called from outside the image) gets boundary code from the compiler: it switches to its own stack, reads only
  its declared arguments, copies shared input once, and clears every register that its declared result does not
  contain before it returns or yields to foreign code. This carries the hardware-only premise of PERFECT-MODEL §2.4: the
  foreign side may enter with any register and stack contents, in any order and reentrantly. Entries reached only
  from Gabbro code get no boundary code.

### 4.5 Cores, per-core data, threads

- `per core` storage: the compiler keeps the per-core base in the target's register (x86 GS base with generated
  `swapgs` in entry frames, `tpidr_el1`, `tp`/`sscratch`); `core.id()` reads the identity.
- `start core k at f(args) stack t else failed;` starts a parked core in the kernel state at code item `f`. On
  every target the core arrives in a platform arrival state and runs **arrival code that is Gabbro source** in
  that state, ending in `jump long f(args) into kernel with s stack t`; the compiler generates an arrival frame (the
  arguments, the stack, the space and the per-core base, published by the starting core before the start and
  acknowledged by the new core). x86-64: INIT–SIPI through the local interrupt controller, arrival in 16-bit real
  mode at a page below 1 MiB. AArch64: PSCI `CPU_ON` with a physical entry point and a context identifier,
  arrival with translation off. RISC-V: SBI HSM `hart_start` with `satp = 0`, only `a0` (hart id) and `a1` (opaque)
  defined and no stack. A failed start (an error answer, or no acknowledgement within the declared bound) takes
  the `else` channel and the stack and arguments stay with the caller; ownership of `t` and of the arguments moves
  to the new core at its acknowledgement. The kernel's statement is the same on all three.
- Thread switch (`switch to t`) saves and restores the full extended state as part of the generated frame, with the
  layout from `cpu.caps` and the enabled component set (x86 XSAVE/XRSTOR over the enumerated components, AArch64
  FP/SIMD and SVE with its vector length, RISC-V F/D/V with `vlenb`). A thread migrates only to cores with a
  compatible component set; lazy schemes are compiler optimisations under the same theorem.

### 4.6 Devices (L2)

```gabbro
// platform unit: addresses and registers
device com1 at port 0x3F8 registers { thr: u8 @0 w, lsr: u8 @5 r { thr_empty: bit 5 } }          // 16550, x86 PC
device uart0 at 0x0900_0000 registers { dr: u32 @0x00 w, fr: u32 @0x18 r { tx_full: bit 5 } }   // PL011, virt
// drivers (one per DEVICE, the same source on every architecture), chosen by compile-time selection:
fn ns16550::put(d: com1, b: u8) else timeout { while !d.lsr.thr_empty bounded 1_000_000 ops on_exceeded timeout { } d.thr.write(b); }
fn pl011::put(d: uart0, b: u8) else timeout { while d.fr.tx_full bounded 1_000_000 ops on_exceeded timeout { } d.dr.write(b as u32); }
// kernel (identical): the common interface
console.put(byte) else timeout;
```

- Registers and addresses do not normalise device protocols: the 16550 signals "room" with a set bit, the PL011
  with a clear `TXFF`. The kernel proper calls a common driver interface; the drivers live beside the platform unit.
- MMIO and I/O ports are one syntax; the compiler emits `in`/`out` or ordered device loads/stores with the barriers
  the device class requires. A device value is linear authority over its window; the windows the platform unit
  declares are handed out once at start, taken from the device space (§4.2).
- That a driver follows its device's protocol is program logic; the device's answers are checked against its
  pinned catalogue row when they arrive, and an answer outside it takes the `else` channel (PERFECT-MODEL §4).

**Device values at any address.** Most devices are not at a fixed address: PCIe BARs, devicetree and ACPI nodes,
hot-plugged functions, windows a driver computes itself.

```gabbro
layout nvme_regs { cap: u64 @0x00 r, cc: u32 @0x14 rw, csts: u32 @0x1C r { rdy: bit 0 }, aqa: u32 @0x24 rw, asq: dma_addr @0x28 len aqa, … }
let bar  = pci.config(fn).bar(0) else absent;                    // an address and a size, plain numbers
let base = bar.base + queue * 0x1000;                            // free arithmetic
let nvme = device at base len 0x4000 as nvme_regs in io else not_owned;
```

- `device at a len n as L in io` takes any address `a` and splits the span `[a, a+n)` off the device-space region
  `io` the code holds, as a device value with register layout `L`; a span that is not entirely inside `io` takes the
  `else` channel. Because `io` never contains memory and splitting is linear, a device value can never overlap RAM,
  the image or another live device value, whatever number was computed. Ending the device value returns the span.
- A wrong address or a wrong layout makes a driver talk to the wrong device or to nothing. That is program logic and
  can never touch memory the program owns: CPU accesses stay inside the window, and a device can write memory only
  through DMA, which the rules below gate.
- **Every answer of a device is an outside value.** Register reads and bytes a device wrote are validated once before
  they are used as an index, a length, a slot, an address or a typed value (S9, A6); a wrong or hostile answer takes
  an `else` channel and never breaks a guarantee. Registers whose read changes the device (read-to-clear, FIFO pop)
  are declared with the access shape `consume`; the compiler never repeats, merges or speculates such a read.
- A platform on which a device access can fault synchronously (a PCIe error reported as an abort) gives every access
  to that device an `else fault` channel; asynchronous error reports arrive as `machine_check` or error entries (§4.4).
- A device that disappears (surprise removal) answers arbitrary values, which the rule above already covers; its
  lent regions return only through the protocols of the DMA rules below.

**DMA: device-side addresses have their own type.**

```gabbro
layout nic_desc { buf: dma_addr @0 len size, size: u32 @8, flags: u32 @12 { hw_owned: bit 31 } }
let t = lend rx to nic;                                  // t : dma<rx, nic>
d.buf.write(t.at(off, 2048)) else outside;               // address and length, inside rx only
enable dma nic else unchecked;                           // bus mastering on, after the checks below
…
let rx = take back t from nic else quarantined;          // returns rx, or keeps it out of use forever
```

- A layout declares every field the device reads as a memory address (`dma_addr … len f`, naming the field `f` that bounds its
  length). Such a field can only be written with a `dma<r, d>` value: `lend r to d` produces it for a region `r` the
  code moves to device `d`, and `t.at(off, n)` selects inside `r` with the same check as §4.2. Writing a plain number
  into a `dma_addr` field is refused; arithmetic on the offset is free.
- `enable dma d` sets the device's bus-master control, which is a construct-managed register and cannot be written
  otherwise. It requires: on a platform with an IOMMU, `d`'s isolation group attached to a DMA space (§4.12); without
  an IOMMU, the device's identity read from its configuration space (or fixed by the platform unit for a
  non-enumerable device) equals the identity of `L`'s catalogue row, and `L` declares that row's DMA fields
  completely. A device whose DMA is not enabled issues no DMA (catalogue row of the bus), so the arbitrary values a
  driver may write before `enable dma` cannot reach memory.
- `take back t from d` returns `r` only after a quiescence the model accepts: the completion signal `L`'s catalogue
  row declares for that buffer (an ownership bit, a completion entry), or bus mastering off followed by the flushing
  read the row names, or, behind an IOMMU, the revoke-invalidate-drain protocol of §4.12. Without such a quiescence
  (timeout, error, surprise removal) the region goes to **quarantine**: it stays out of use forever, or until a later
  full quiescence of `d` (device reset with DMA off, or detaching its group) releases it. Quarantine needs no
  assumption; a failure costs capacity, never safety.
- A region taken back from a device carries no typed content: a typed view of it needs a checked decoding (L3, S9).
  Payload buffers therefore travel without a copy (lend, take back, decode in place); only the control structures
  below are copied.
- Buffers lent to a device get the generated cache maintenance of the device's declared coherence (none on coherent
  x86 DMA; clean/invalidate by range on non-coherent AArch64/RISC-V devices).
- **Memory shared with a running device** (descriptor rings, completion queues) is not lent: the device may write it
  at any time. It is read only through `copy from shared (ring, slot) into r` with the same rule as guest memory
  (B23 T2): each slot at most once per handling, validation and use on the private copy. Writing the kernel's own
  entries uses `copy to shared`. The ring region is lent once as a whole, so its `dma_addr` is a `dma` value too.
- Peer-to-peer DMA is a `lend` of a region of another device's window (a device region is a region): the same type,
  the same quiescence, the same quarantine.
- Devices left with DMA running at the handoff are covered by the environment contract of the arrival state
  (`FirmwareHandoff`: no DMA into regions handed over as free memory); on a platform with an IOMMU, the generated
  arrival code puts every group into a blocking domain before any region is used, which removes that clause.

**Wide and enqueued device stores.**

```gabbro
layout dsa_portal { submit: [u8; 64] @0x0 w store64 }        // one 64-byte store, never torn
dsa.portal.submit.write(descriptor) else unsupported;        // MOVDIR64B / ST64B
let r = dsa.portal.submit.enqueue(descriptor) else unsupported;   // ENQCMD / ST64BV0: accepted or retry
let v = gpu.ring.head.read128() else unsupported;            // 16-byte single-copy access
```

- A register field may declare an access shape: `store64` (one 64-byte store), `enqueue64` (a 64-byte store whose
  device answers accepted or retry), `atomic128` (a 16-byte single-copy read or write), `consume`, and exact widths
  8–64. The compiler lowers them to `MOVDIR64B`, `ENQCMD`/`ENQCMDS`, AArch64 `ST64B`/`ST64BV`/`ST64BV0`, and to
  16-byte accesses only where the manual gives single-copy atomicity for that width and memory kind.
- Whether a core has the instruction is decided by `cpu.caps` at run time; without it the operation takes its
  `else` channel (`unsupported`), never a torn fallback. A target that never has it refuses the shape unless the
  driver selects another path through compile-time selection (§4.10).

### 4.7 Guests and system calls (L8)

- `enter guest g` leaves to user privilege with the guest's saved frame (generated `iretq`/`sysretq`, `eret`,
  `sret`); `entry syscall (args) { … }` is the generated system-call entry.
- Guest memory is reached only through `copy from guest (a, n) into r else fault(k)` and `copy to guest … else
  fault(k)`. **No TOCTOU over guest memory (B23 T2):** each syscall argument and each guest range handed to an
  entry is an affine read capability — every guest byte can be copied at most once per entry invocation, a second
  copy of overlapping bytes is refused by the checker, and validation and use operate only on the private copy in
  kernel memory. A torn structure (other guest threads changing bytes during the copy) is then harmless: the
  kernel validates exactly what it uses. A fault returns through the `else` channel with the number `k` of bytes
  copied; the first `k` destination bytes are initialised, the rest are not. The user-access guard is opened only
  inside the copy (x86 `stac`/`clac`, AArch64 PAN, RISC-V `SUM`); the fault-recovery table is generated.
- The isolation theorem of L8 protects every retained carrier against everything the guest may do; no guest
  contract, cost or termination is claimed for an unverified guest.

### 4.8 Environment interfaces (firmware services)

```gabbro
// platform unit
environment uefi abi uefi_x64 = catalogue uefi_2_10;   // selects the pinned row; the row supplies the contracts
//   get_memory_map(buf: region<normal, rw>) -> memory_map or uefi_error
//   exit_boot_services(key: map_key) consumes uefi or uefi_error
code efi_main(fw: uefi, image: image_handle) in platform.uefi_arrival { … }
```

- An environment interface selects a pinned catalogue row by name (PERFECT-MODEL §3.3); the row lists the services
  with their contracts; their software runs outside the verified image. A program never writes a service contract.
- A service value comes only from an arrival contract (the UEFI system table at entry, the PSCI/SBI conduit of the
  platform); it is never built from an address. The compiler generates the foreign calling convention (`abi`).
- A service value is linear where the firmware ends it: `exit_boot_services` consumes `uefi`, after which no boot
  service can be called and the boot-services memory becomes ordinary RAM regions of the kernel.
- The 16-bit loader boundary needs the BIOS services from the start (a boot sector has 510 bytes and must load the
  rest): `environment bios abi bios_int = catalogue bios_services` (row services `read_sectors`, `memory_map`, `enable_a20`), lowered to
  software interrupts in state `real16`. The service value is alive only in real mode and is consumed by the
  `jump long` that leaves it; enabling A20 without the service is device logic (port `0x92`) in the platform unit.
- **Resident firmware** — firmware that keeps running after the handoff (SMM handlers under UEFI or BIOS, UEFI
  runtime services, EL3 secure firmware, RISC-V M-mode firmware) — is not covered by a per-call contract: it can
  run asynchronously between calls. The platform selects a pinned resident-firmware catalogue row by name
  (`resident firmware = catalogue smm_uefi_2_10`); the row supplies the asynchronous entries, the permitted memory
  footprint (its reserved regions only) and the timing bound (PERFECT-MODEL §3.3). An image that provides that
  firmware itself (§4.17) proves those properties instead.

### 4.9 Images, placement and code from data

```gabbro
image pc_uefi format uefi { entry efi_main }
image pc_bios format boot_sector { entry boot16 at 0x7C00 }       // 16-bit loader boundary
image virt_flash format flash { entry reset_entry at platform.reset_vector }
place platform.core_arrival below 0x10_0000 aligned 4096;
```

- The compiler writes the image format and its headers (PE/COFF for UEFI, a boot sector, a flash image with the
  reset vector, ELF later); `LayoutOk` and the loader statement are proved from the declaration (K1). A format
  with a size limit refuses an item that does not fit (a boot sector beyond 510 bytes plus signature); a 16-bit
  boot is therefore two items: the sector loads the second stage through `bios.read_sectors` and jumps to it.
- `make executable c on cores K` turns a code value `c` into code authority. A code value pairs a written region
  with the accepted unit it implements; its producers are the image's own record (an item the compiler emitted for
  this image, with its relocations applied as declared) and `load module` (below). Every writable alias of the region, by a CPU mapping or a DMA space, is revoked first. The generated
  publication: the region becomes read-only and executable in every space that maps it, with the permission change
  flushed like §4.3; AArch64 cleans the data cache to the point of unification (`dc cvau`), invalidates the
  instruction cache (`ic ivau`), `dsb ish`, and every core of `K` executes `isb` before it runs the item; RISC-V
  executes `fence.i` on every hart of `K` (remote harts through IPI or the SBI remote fence); x86-64 executes a
  serialising instruction on every core of `K` that may hold stale instructions of the reused memory.

**Modules loaded at run time.** A program can load and unload Gabbro modules while it runs. The language checks
nothing at run time beyond the format of the bytes; that the bytes ARE a Gabbro module accepted against the
interface is the program's logic.

```gabbro
interface block_driver { fn submit(q: queue, r: request) -> status else busy effects { … }; … }
let drv = load module bytes as block_driver on cores all else malformed;   // format and interface descriptor
…
update module drv to bytes2 with migrate else kept;                          // live update, state migrated
unload drv else busy;                                                         // handles back, grace period, code revoked
```

- A module is a unit compiled separately against an **interface**: exported and imported functions with their
  contracts, effects, lock ranks, invariants and the regions and device values that cross it. It is shipped as the
  compiler's image of that unit, with the interface descriptor and its relocations.
- `load module` checks only what any outside data gets checked for: the image format, its relocations against the
  code region, and that the descriptor names the declared interface; anything else takes `else malformed`. It
  publishes the code (`make executable`) and returns one linear handle per exported entry; the program stores
  handles, never addresses.
- **Genuineness is program logic.** That the loaded bytes are the image the verified compiler made from a unit
  accepted against the interface (`Genuine`, PERFECT-MODEL §2.1) is not checked by the language. The program
  establishes it its own way — a hash from its own build, a signature with a key it holds, an attestation — and
  proves it in its logic. The goal theorems hold for every run in which every loaded module is genuine.
- **Linking theorem:** a program accepted against interface `I` together with any set of genuine modules each
  accepted against `I`, loaded, updated and unloaded in any order on any cores, is an accepted program, so the goal
  theorem holds for every such composition. Calls across the interface go through function values with contracts
  at their type.
- `unload` requires every handle back, then a grace period in which every core passes a quiescent point, then
  revokes the code region (unmap and flush, §4.3) before the region is reused; while a handle is out it takes
  `else busy`.
- `update module h to bytes with migrate else kept` replaces a loaded module by a genuine one built against the
  same interface without stopping the system: every handle of `h` back, the same grace period as `unload`, then
  `migrate` (an ordinary Gabbro function from the old module's state to the new one's, whose `ensures` are the new
  module's invariants, decided by the checker) and the new code and handles in one step of `I`; callers see either
  the old or the new module, never a mix. When a handle is out, the format check fails or `migrate` takes its
  `else`, the update continues on `else kept` with the old module loaded.
- **Re-randomisation at run time** (optional). `rerandomize code with seed from s else busy` builds a new
  arrangement of the program's own code from the cells and relocation table the image carries (PLAN C14), with a
  fresh seed drawn from the random sources `s`, publishes it with `make executable`, switches every thread at its
  next safe point — return addresses, function values, interrupt vectors and entry tables, all found exactly from
  the compiler's stack maps, since no integer is ever a code address — and revokes the old copy after a grace
  period, like `update module` with an identical source and the identity migration. When it runs is the program's
  logic; it never runs inside a `timed` block or a bounded handler, its cost counts against the domain's budget,
  and a thread that does not reach a safe point in time leaves it on `else busy`. Where a row offers
  execute-only memory (code executable but not readable: AArch64, RISC-V, x86 where available), the published
  code is mapped execute-only, so a leak cannot read the current arrangement.
- **Code generated at run time** (a JIT, a packet filter, a query compiler) is loaded the same way; that the
  generator produces genuine modules is the generator's program logic.
- Bytes the program does not establish as genuine run in their own domain instead: an address space of their own
  entered as a process or a guest (§4.7, §4.11), or an accelerator space (§4.20), with only the authority the
  program grants them; every guarantee holds whatever they do.
- **Foreign CPU code** (option ROMs, a firmware's video BIOS, binary drivers) runs as a guest (§4.7, §4.11) or in an
  emulator written in Gabbro, for which the bytes are data; every device access of the emulated code goes through
  the device values the emulator holds. Neither path gives the foreign code authority beyond what was granted.
- **Microcode updates** are `cpu.update microcode blob else unknown_revision`: the platform names one catalogue row
  per supported revision, and the revision field of the blob is checked against them before the update; `Hardware T`
  then holds with the row of the active revision on each core. A blob without a row is refused.

**Separate images.** Separate images including accelerator images use the fixed syntax of `SYNTAX.md`:
interfaces, images with formats (`elf`, `accel`, `module`), per-family images (`for F1, F2`), `implements`
with exact signatures, family-selected loads into a device space (`load module bytes as I for F into gs`),
kernel extraction (`k.shade` as `accel_code`), and fence-gated `update`/`unload`. Every rule above is a
decided checker predicate; the link statement covers every composition of the program with genuine modules
(CPU and accelerator) in any load, exchange and unload order on the shared dispatch machine, with no
dispatch on writable-mapped code and no dispatch of old code after `unload`.
Genuineness of the bytes and platform detection stay program logic.

### 4.10 Compile-time selection: `if (…) then { … } else { … }`

```gabbro
// main unit: flags with types and defaults; configurations the checker must accept
flag smp: bool = true;
flag trace: bool = false;
configurations { pc_uefi: target x86_64, platform pc, image pc_uefi;
                 pc_bios: target x86_64, platform pc, image pc_bios;
                 arm_virt: target aarch64, platform virt; rv_virt: target riscv64, platform virt, smp = false; }

if (smp) then { start core 1 at core_main() stack s1; }
if (target.arch == x86_64) then { use driver::i8042; } else { use driver::pl050; }
let n = if (trace) then { 4096 } else { 0 };
```

- **Form.** `if ( flagcond ) then { … } [ else { … } ]`, at item level (declarations, `use`, devices, entries),
  statement level and expression level (both branches of one type). `else if (…) then` chains. The parentheses
  and `then` mark the compile-time form; the run-time `if c { … }` never takes `then`.
- **Conditions are flags only.** Atoms are declared flags (`bool` or a closed enum) and the built-in flags
  `target.arch`, `target.width`, `target.page_size`, `platform`, `image` and the profile entries; operators `!`,
  `&&`, `||`, `==`, `!=`. A run-time value, a function call or an undeclared flag in the condition is refused, and a
  flag inside a run-time `if` is refused with the hint to use the compile-time form, so the two never mix.
- **Values**, highest precedence first: `--flag name=value` on the command line, then the selected configuration,
  then the flag's default; a flag without a value is refused. There is no implicit environment variable and no flag
  that a library sets for its user.
- **Meaning.** Per configuration, the elaborator turns the unit into an ordinary unit without flags: unselected
  branches are dropped before name resolution, so an x86-only declaration in an x86 branch never has to resolve in
  an AArch64 configuration. Machine G and the goal theorem see only that unit; the theorem holds per configuration.
  Lean: selection as a total function on parsed units with the lemma that it commutes with elaboration of the
  remaining forms, and `ct_select_erfuellbar`.
- **Checking.** Every branch is PARSED. Each branch is resolved and checked in every declared configuration that
  selects it; `gabbro check` checks the unit under EVERY declared configuration (not under all flag combinations,
  which is exponential), and a branch that no declared configuration selects is refused as dead. A build checks
  the configuration it actually builds, including `--flag` overrides: a build outside the declared set is checked
  in full before it is compiled, so no unchecked configuration is ever compiled.
- **Neutrality.** The language allows a `target.arch` condition anywhere; K6's measure counts it: the kernel proper
  carries feature flags (`smp`, `trace`) only, and architecture conditions live in the platform unit and the driver
  selection.

### 4.11 Hardware virtualisation (L15)

```gabbro
state hyp { width 64, privilege hypervisor, translation on }           // VMX root / SVM host, EL2, HS-mode

let gpa  = space.new_guest(tables);                                    // stage 2: EPT/NPT, ARM stage 2, RISC-V G-stage
map(gpa, 0x0, guest_ram, rights { read, write, execute }, kind normal) else full;
let v    = vm.new(gpa, intercept { ports 0x0 .. 0x1_0000, system_registers all, halt, hypercall })
           else unsupported;
let c    = v.vcpu(0, entry_pc = 0xFFF0, width 16);                      // the guest may start at its own reset
loop {
    match enter vm v vcpu c {
        memory_fault(addr, access) => emulate_mmio(v, c, addr, access),
        io(port, size, dir)        => emulate_port(v, c, port, size, dir),
        system_register(r, dir)    => emulate_sysreg(v, c, r, dir),
        hypercall(args)            => hypercall(v, c, args),
        external_interrupt         => { },                                // the host's own entry already ran
        halt                       => wait for interrupt,
        shutdown                   => break,
    }
}
inject interrupt 32 into vm v vcpu c;
copy from vm v (guest_addr, n) into buf else fault;                    // through stage 2, single fetch
```

- `state … privilege hypervisor` is the host state (x86-64 VMX root or SVM host in ring 0, AArch64 EL2 with or
  without VHE, RISC-V HS-mode). Enabling the unit (VMXON with its region, EFER.SVME, HCR_EL2, `hstatus`) is
  generated at the first `vm.new`; a target or core without the unit fails into the `else` channel.
- A guest-physical space is a `space` like §4.3: `map`, `unmap`, `flush(token)`, `protect`, with the same
  revocation token, generation, shootdown and quiescence rules. The generated invalidation is the complete
  protocol of each backend, applied on every core that may run a vCPU of the VM: Intel `INVEPT` (single-context);
  AMD flushing the guest's ASID through the VMCB TLB control on the next VMRUN (or assigning a fresh ASID) — not
  `INVLPGA`, which addresses guest-virtual pages; AArch64 `tlbi ipas2e1is` followed by `tlbi vmalle1is` for the
  VMID, because IPA invalidation alone need not remove combined stage-1/stage-2 entries; RISC-V `hfence.gvma` on
  every relevant hart. VMID/ASID reuse and vCPU migration to another core go through the same protocol. Memory
  kinds and execute rights apply.
- `vm.new(space, intercept { … })` builds the control structure (VMCS, VMCB, EL2 trap configuration, `hedeleg`/
  `hideleg`/`henvcfg`); its format is compiler knowledge like page tables. **Mandatory isolation controls are not
  part of the intercept set**: every access to state that the host owns or that would bypass stage-2 translation
  (translation and virtualisation controls, the host's interrupt controller, physical memory outside the space,
  ports and registers not granted) always exits or is architecturally confined; the intercept set only adds
  optional exits the hypervisor wants to see. A configuration on which the unit cannot enforce the mandatory set
  is refused by `vm.new`. `v.vcpu(i, …)` gives a vCPU whose
  register file is a value: the neutral part (pc, sp, flags, width, privilege) plus the target's registers by name
  (the register kind a platform may name, §1).
- `exit vm v vcpu c` forces the guest out from another context of the hypervisor (a preemption timer, an
  inter-processor interrupt): the guest stops between two of its instructions, whatever it runs, and the handles it
  held pass to the hypervisor. In the trusted base it is the instruction `preempt`; only the context that started
  the guest in this start may force it out, and a forced exit happens after everything the guest did and every
  handle given to it, so the hypervisor reads its state without a race.
- `enter vm v vcpu c` runs the guest until an exit and returns a neutral `vm_exit` value; the compiler generates
  entry and exit (VMLAUNCH/VMRESUME, VMRUN, `eret` to EL1 under HCR, `sret` with `hstatus.SPV`) with the saved host
  state, extended state and per-core base. On x86-64 both VMX (Intel) and SVM (AMD) are lowered; which one runs is
  chosen once at `vm.new` from the feature set, so one image runs on both (vendor neutrality, AGENTS.md §4).
- `inject interrupt` and the virtual interrupt controller (posted interrupts/APICv/AVIC, vGIC with list registers,
  AIA guest interrupt files) are constructs; exits for interrupt windows are part of `vm_exit`.
- The hypervisor reaches guest memory only through `copy from vm`/`copy to vm` (stage-2 translation, single fetch,
  fault channel). A device is handed to a VM only through its IOMMU space (§4.12): `assign device d to vm v`.
- Nested virtualisation: a vCPU created with `privilege hypervisor` runs a guest hypervisor (VMCS shadowing, AMD
  nested, ARM NV2, RISC-V nested H) after the single-level case is complete; until then it is refused by name.
- Isolation theorem (extends L8), with an explicit frame: whatever an unverified guest does, it changes only its
  vCPU values, the regions mapped into its guest-physical space with the granted rights, the devices assigned to it
  (within their IOMMU space), and the generated control state the model lists as guest-changeable (accessed and
  dirty bits of its stage-2 entries, its virtual interrupt state, exit information); every exit returns to the
  declared host code; every other program carrier of the host stays intact. No guest correctness, cost or
  termination is claimed. The unit itself is the named hardware assumption `VirtUnit` (entry, exit, mandatory
  controls, requested intercepts and stage-2 translation as the architecture manual says).

### 4.12 IOMMU: device address spaces (L16)

```gabbro
let io  = platform.iommu(0);                                          // VT-d, AMD-Vi, SMMUv3 or RISC-V IOMMU
let grp = io.group_of(nic) else not_isolated;                          // the isolation group, from discovery
let ds  = io.space.new(tables);
attach group grp to ds ats off;                                        // every requester id / stream id of the group
map(ds, 0x1000_0000, rx_ring, rights { read, write }, kind normal) else full;
lend rx_ring to nic;
…
take back rx_ring from nic else quarantined;                               // revoke, invalidate, drain; then the region
entry dma_fault (f: dma_fault_info) { … }
```

- **The configuration is logic, the unit is the hardware:** which group is attached to which space and which regions are mapped there is the image's program logic (b) under the language's checks (only owned regions can be mapped, every lent region is mapped, DMA is enabled only after attachment); the assumption `Iommu` covers only what the hardware does with that configuration.
- **The unit of attachment is an isolation group**, never a single device: all functions and devices that share a
  requester identity, sit behind a bridge without access control, or can reach each other peer-to-peer without
  passing the IOMMU. Discovery (DMAR, IVRS, IORT, devicetree, and the PCIe access-control capabilities) yields the
  groups; a device whose group cannot be established is `not_isolated`. Attaching a group consumes it: its
  requester and PASID identities are owned by one space. Before attachment every new device starts in a blocking
  domain (DMA refused), so there is no window of untranslated DMA.
- **ATS** (device-side translation caches) is off by default; `ats on` is allowed only for a group whose endpoint
  is declared trusted in the platform unit (its ATS behaviour then becomes part of the `Iommu` envelope).
  Page-request (PRI) answers carry the mapping generation, so a request of a revoked generation is answered with
  failure and never resurrects a mapping.
- A DMA space is a `space` whose users are a group: `map`/`unmap`/`protect`/`flush(token)`. The invalidation waits
  for completion (VT-d invalidation queue with a wait descriptor, AMD-Vi completion wait, SMMU `CMD_TLBI_*` +
  `CMD_SYNC`, RISC-V IOMMU `IOTINVAL` + `IOFENCE.C` with `PR`/`PW` set), device-side caches included where ATS is on.
- `take back r from d else quarantined` behind an IOMMU is the full protocol: the device's driver stops it from issuing new requests for
  `r` (program logic, proved), the mapping is revoked and made visible, the IOMMU and device-side caches are
  invalidated with completion, in-flight requests are drained (the completion ordering of the IOMMU plus the
  interconnect fence the platform declares), and only then is `r` returned. On a timeout or an error `r` stays
  revoked and goes to quarantine (§4.6): no memory is reused while a DMA may still reach it.
- The table and queue formats are compiler knowledge; the platform unit names the IOMMU kind, its registers and
  addresses; discovery chooses at run time between the lowerings of one target (VT-d or AMD-Vi on x86-64).
- Theorem: a request of an attached group reads or writes memory only inside the regions mapped in its space with
  their rights, for every DMA path covered by the `Iommu` envelope (IOMMU, interconnect and endpoints of the group).
  For those requests the DMA clause of the device contract is PROVED; devices not covered keep it
  as a declared assumption. A DMA-capable device reaches an untrusted guest or VM only behind an attached group;
  otherwise the assignment is refused.

### 4.13 Suspend and resume (L4)

- `suspend system resume at f(args) else failed;` is a system protocol, not a local statement: it first quiesces
  every other core (parked through the same mechanism as `stop core`) and every DMA (`take back` of every lent
  region or a declared device stop), requires that every live device value is held by the suspending code, then
  enters the sleep state; RAM keeps its contents. Execution resumes in the platform's resume arrival at code item
  `f`: x86-64 the ACPI waking vector in real mode, or the negotiated 64-bit waking vector where the firmware offers
  it (a profile choice); AArch64 the PSCI `SYSTEM_SUSPEND` arrival with translation off; RISC-V the SBI `SUSP`
  arrival. `suspend core resume at f` is the per-core deep idle state with the same rules for that core.
- A global resume generation advances. Regions and the ownership ledger survive. Each device declares in the
  platform unit whether its state is retained, lost or unknown across suspend; a device value of a lost or unknown
  device is in the `reset` typestate after resume and its driver must reinitialise it before use (checked). Since
  all device values are held by the suspending code, no other thread can hold a stale one. Generated state (vector
  tables, per-core base, translation) is re-established by the generated resume path before `f` runs.
- The resume arrival state is established by firmware, so it is part of the firmware service contract (an
  environment assumption), not of `ResetState`; the sleep request itself is a device (ACPI PM1 control) or an
  environment call (PSCI, SBI).

### 4.14 Debug and performance units (L7)

```gabbro
watch(addr, 8, on write) else no_slot;                                  // DR0–3/DR7, DBGWVR/WCR, Sdtrig
entry watchpoint (w: watch_info) { … }
entry breakpoint (b: break_info) { … }                                 // from a declared code point
step thread t;                                                         // single step: TF, MDSCR.SS, Sdtrig icount
let k = counter.start(event cycles) else no_counter;                   // cycles, instructions, cache_misses, branch_misses
entry perf_overflow (o: overflow_info) { … }
```

- Watchpoints, breakpoints on named code points, single step of a thread, a guest or a vCPU, and performance
  counters are constructs. Neutral events cover the common set; raw events are platform registers by number.
- Counters and watch slots belong to a thread or a core as declared; generated frames save and restore them.
- Their trap entries are delivered as `IrqDelivery` states (non-maskable when the architecture says so).

### 4.15 Backtraces (L5)

- `backtrace(into buf) -> n` fills `buf` with the code items and offsets of the current frames. The compiler emits
  frame descriptors as data and a generated walker; the walker reads only the current stack region and is proved
  to terminate on it. It is allowed in every entry kind, `fatal` included. Gabbro has no exceptions, so there is no
  unwinding. A `fatal` entry is an architectural event the hardware declares unrecoverable (a double fault); it may
  print the backtrace. No failed check of the program ever reaches it: every check continues on its `else` path.

### 4.16 Rights granted to guests (L8)

- Ports are a region of the `port` address space, which a target row has (x86-64, 16 bits) or lacks; they are
  granted like every device region. `grant device d to guest g` (its window mapped with kind `device`; a DMA-capable device only together
  with an IOMMU attachment to the guest's space), `grant cycles to guest g` and `grant register r to guest g read`
  for registers the architecture allows user access to (counter, timer and feature registers).
- For VMs the optional intercept set of §4.11 decides which granted registers and ports are passed through; the
  mandatory isolation controls of §4.11 can never be passed through.

### 4.17 Secure worlds and the monitor (L17)

```gabbro
state monitor { width 64, privilege machine, translation off }          // EL3, RISC-V M-mode
entry monitor_call (call: monitor_args) in monitor { … }                // SMC, ecall from S
return to world normal at kernel_entry(args);                           // first entry into the normal world
resume world normal with call.saved;                                    // return to the caller's saved context
provide environment psci abi smc64 { fn cpu_on(…) requires … ensures …; … }   // firmware written in Gabbro: inside the verified image, its contracts are proved, and the callers' catalogue row is the proved provider
protect physical secure_ram for world secure;                           // PMP/ePMP, TZASC device, SMRAM lock
```

- `privilege machine` with a `world` attribute (`secure`, `normal`; Realm later) models EL3 with TrustZone and
  RISC-V M-mode. `return to world w at f(args)` is the generated FIRST entry into a world (ERET with `SCR_EL3.NS`,
  `mret` with PMP reconfiguration); `resume world w with saved` returns from a monitor call into the caller's saved
  context, after a checked transformation of that context (return values, advanced pc), never to an arbitrary code
  item.
- **x86 SMM is a state of its own**, `platform.smm_arrival`: an SMI enters it with 16-bit default operand size and
  the state saved in the SMRAM save area; the generated SMI entry may `jump long` to a 64-bit monitor state, and
  the only way out is `resume world normal with saved` (lowered to `RSM`), which restores the saved context after
  the same checked transformation.
- `protect physical r for world w` partitions physical memory. PMP protects only accesses of the hart (M versus
  S/U); DMA masters need the IOMMU of §4.12 or an IOPMP/TZASC/WorldGuard controller of the platform, programmed by
  its driver with a proved configuration. Isolation between several secure domains beyond M versus S/U needs such a
  controller too; PMP alone is refused for it.
- `provide environment E` is the other side of §4.8: a firmware written in Gabbro implements PSCI, SBI or a UEFI
  subset, and as software inside the image it proves `pre → post` of every service (A1). The boundary moves back:
  a kernel booted by such a firmware has no environment assumption for those services left.
- SMM handlers need the reset boundary (SMBASE relocation and SMRAM locking happen in firmware), so they are
  written on platforms whose reset path the image owns; the emulator platform comes first.
- Named hardware assumption `SecureUnit`: a PLATFORM envelope (processors, memory controllers, interconnect, DMA
  masters) that enforces the configured world partition and enters the monitor only through its declared entry;
  the configuration of the platform controllers is the image driver's proved work, not part of the assumption.

### 4.18 Hard timing: bit-banging and timed device protocols (L18)

```gabbro
timed core within 5 us else late {                  // this core: interrupts and preemption off for the block
    pin.data.write(1);
    wait at least 1_200 ns;                         // lower bound from the clock
    pin.data.write(0);
    wait until t0 + 2_500 ns;                       // absolute point on the per-core clock
    let ack = pin.input.read();
}
```

- `wait at least d` and `wait until t` give LOWER bounds: they read the cycle counter or the per-core timer and
  spin or idle until the point has passed. Their guarantee rests on the named hardware assumption `ClockRate`
  (the counter's frequency and monotonicity as the platform declares and `cpu.caps` reports).
- `timed core within d else late { … }` gives an UPPER bound: the block runs with the core's ordinary interrupts
  masked and without preemption, contains no lock wait, allocation or unbounded loop, and the compiler proves
  from the emitted code that it takes at most `d` under the named hardware assumption `RowTiming` (per target
  row: an upper bound of cycles in the declared state; per memory kind and per device register: an upper bound
  of access latency, declared in the platform unit and measured by M). Events the mask cannot stop — an NMI, a
  machine check, a resident-firmware SMI within its declared time — are counted in the bound where the platform
  declares their worst case, and otherwise detected: the generated code reads the clock at the end of the block
  and takes the `else late` channel when `d` was exceeded, so no contract and no memory guarantee depends on
  the timing assumption; only the promise "on time" does.
- A timed block that the compiler cannot bound (an unbounded loop, a call without a cost bound, a device without
  a declared latency) is refused. Bounds are per configuration; a different target or core type needs its own
  rows and is checked by compile-time selection like everything else.
- `ClockRate` and `RowTiming` are named per platform and per row, and everything outside a timed block counts G
  steps only (`ZeitAb`), with no time claim.

### 4.19 Inventory: the constructs and their rows

The count that the estimate of PLAN-COMPILER-READY §7 uses (115 constructs; each gets a G rule, an `accepts`
rule, a parser/exporter form, an `_erfuellbar` lemma, and on the compiler side a GIR cell with its lowering theorem):

| Row | Constructs | Count |
|---|---|---|
| L1 | `split_at`, `split_pages`, `merge`, `view as`, `address()`, `at` (selection by a computed address) | 6 |
| L2 | device declaration, `device at a len n as L in io`, access shapes (`store64`, `enqueue64`, `atomic128`, `consume`), `lend` with `dma` values and `dma_addr` fields, `take back` with quarantine, `enable dma`, `copy from/to shared`, device coherence and suspend-state declaration | 8 |
| L4 | `state`, `code … in`, `jump`, `jump long`, `wait for interrupt`, `stop core`, `cpu.caps`/`cpu.has`, `cpu.cycles`, `suspend system`, `suspend core`, resume arrival, `cpu.update microcode` | 12 |
| L5 | interrupt, exception, thread-switch and first-entry frames, `per core`, `core.id`, `switch to`, `backtrace` | 8 |
| L6 | `space.new`, `map` with kinds, `unmap` (token), `protect`, `flush(token)`, `activate` | 6 |
| L7 | `nonmaskable`, `machine_check`, `fatal` entries, `interrupts off`, `priority at least`, `send interrupt`, `route line`, `timer.at`/`after`, `watch`, watch/break entries, `step`, `counter.start`, `perf_overflow` entry | 13 |
| L8 | `enter guest`, `entry syscall`, `copy from guest`, `copy to guest`, `grant device`, `grant cycles`, `grant register` | 8 |
| L9 | `start core` with its arrival frame | 1 |
| L12 | environment declaration, service call, consuming service, resident firmware declaration | 4 |
| L13 | `image`, `place`, `make executable`, module interfaces, `load module`/`unload`, `update module`, `rerandomize code` | 7 |
| L14 | `flag`, `configurations`, `if … then` at item/statement level, at expression level | 4 |
| L15 | `space.new_guest`, `vm.new` with mandatory controls and intercepts, `vcpu`, `enter vm`, `vm_exit`, `inject interrupt`, `copy from/to vm`, `assign device`, nested vCPU | 9 |
| L16 | `io.space.new`, `group_of`, `attach group` (PASID, ATS policy), `dma_fault` entry | 4 |
| L17 | monitor state with worlds, `monitor_call` entry, `return to world`, `resume world`, `protect physical`, `provide environment` | 6 |
| L18 | `wait at least`, `wait until`, `timed core within … else late` | 3 |
| L19 | accelerator declaration, `kernel fn … over grid(…) group(…)`, `grid`/`group`/`lane` indices, `in group` memory, `group.barrier`, subgroup operations, scoped atomics, `mma … by` matrix cells, kernel code values `accel_code<K>` and argument records `kernel_args<K>`, accelerator address space with `map` and `accel<r>`, ray tracing cells (`ray.intersect_*`, `ray.traverse`, `hits.reorder`), texture cells, `uniform` types, partitioned borrows (`lane()`, `group_tile()`), texture, sampler and storage-image types, bindless resource arrays | 16 |
| **sum** | | **115** |

### 4.20 Accelerators: GPUs, NPUs, DSPs (L19)

An accelerator is a device (§4.6) that runs Gabbro code. The compiler does two things only: it compiles a
`kernel fn` into a code value for the accelerator's ISA, and it lays out the kernel's argument record. Everything
else — the accelerator's address space, its queues and rings, dispatch packets, doorbells, completion fences,
interrupts, power and clock state, reset — is driver code the program writes, with the same held authority as
every other driver; the compiler generates no runtime and no launch path. Every guarantee of the goal theorem holds
for the kernels and for the driver.

```gabbro
// the kernel: checked like every function, compiled for the accelerator's table
kernel fn saxpy(a: f32, x: &[f32] in global, y: &mut [f32] in global) over grid(y.len()) group(256)
    requires x.len() == y.len() cost <= 4 ops
{
    let yi = y.lane();                               // &mut f32: this lane's element, disjoint by construction
    *yi = a * x.lane() + *yi;                        // x.lane(): in bounds by the requires clause
}

// the driver: written by the program
let gpu  = device at bar0 len 16 MiB as amd_rdna3 in io else not_owned;
let gs   = gpu.space.new(tables) else no_memory;                  // the accelerator's page tables, format from the row
let code = image.kernel(saxpy for amd_rdna3);                     // accel_code<saxpy>, compiled into the image
let xa   = gs.map(lend xs for gpu, read) else no_space;           // accel<xs>: an address only the accelerator sees
let ya   = gs.map(lend ys for gpu, read_write) else no_space;
let args = saxpy.args(a: 2.0, x: xa, y: ya) into arg_region;      // kernel_args<saxpy>: a typed record
ring.write(dispatch { code: code, args: args, grid: args.grid(), group: 256, fence: f + 1 });   // a layout (§4.6)
gpu.doorbell.store64(ring.tail);
await fence.read() >= f + 1 within budget else hung { … };  // completion: a device answer, checked
gs.unmap(xa); gs.flush(); take back xs else quarantined;  // as for every lent region
```

- **One record syntax.** Every record, block of settings and call with named arguments is written `name: value`,
  separated by commas: dispatch packets, `raster`, `depth`, `targets`, `draw`, `raytrace` and argument records alike.
  A failure channel is never a field of a record; it follows the statement that can fail (`… else hung;`).
- **Every kernel has a full signature.** `kernel fn NAME(params) over SOURCE group(g) [subgroup(w)] [-> OUTPUT]
  cost <= n ops { body }`: parameters in parentheses (possibly empty), the iteration source, the group size, the
  subgroup width when the kernel uses subgroup operations, the output type,
  the clauses of every function (`requires`, SYNTAX.md §6) and the cost bound in `ops` (the unit of `costs` in
  SYNTAX.md). The grid of `over grid(e)` is computed from the argument record (`args.grid()`), and a dispatch
  packet's grid field accepts only that value. **A dispatch is a call:** the kernel's `requires` clauses, over the
  argument record and the grid, are decided where the dispatch packet is built, exactly as at a call site, and the
  kernel's cost bound times the grid enters the budget of the dispatching code. A declaration has no `else`: what can fail at run time
  fails at the statement that does it (`emit … else`, `draw … else`, `await … else`). A kernel without a cost bound
  is refused. Another kernel is named exactly by its name (`launch<shade_mesh, …>`).
- **What the types carry.** `accel_code<K>` is the compiled code of kernel `K` for one accelerator ISA;
  it comes from the image record (compiled ahead of time) or from a genuine module loaded at run time (§4.9);
  `kernel_args<K>` is a record whose fields have exactly `K`'s parameter names and types, with accelerator addresses
  as `accel<r>` values of regions mapped into the accelerator's space with the rights `K` needs. A dispatch packet is
  a layout (§4.6) whose code field accepts only an `accel_code<K>` and whose argument field only a `kernel_args<K>`
  of the same `K`, so a packet cannot pair a kernel with arguments of another type, an unmapped region or a wider
  right. Grid and group sizes are plain integers; the kernel's own bounds decide what each lane touches, and its
  cost bound is a function of them.
- **Kernels.** A kernel runs as one context per lane, grouped into workgroups and subgroups (waves, warps). Memory
  spaces are regions with a space class: `global` (mapped lent regions), `group` (per workgroup, `let t: [f32; 256]
  in group;`), `private` (per lane), `constant`, `bindless` (below).
- **Grid and partial groups.** `over grid(e) group(g)` runs exactly `e` lanes, `grid.index()` ranging over
  `0 .. e`; when `g` does not divide `e`, the last group is partial and has only its existing lanes, which are the
  lanes its barriers and group operations count. No lane with `grid.index() ≥ e` exists.
- **Disjoint accesses by construction.** The rule covers every access form in one phase (the code between two
  barriers of the scope that orders it): plain reads and writes through slices, partitioned borrows, indices,
  texture and storage-image stores and bindless entries alike. Within a phase, a place one lane writes plainly is
  neither written nor read plainly by another lane, and a place is accessed either only atomically or only plainly;
  mixing both on one place in one phase is refused. A lane writes a place another lane may access only in one of
  three ways, in this order of preference:
  - **partitioned borrows:** `v.lane()` is the element of `v` at `grid.index()` and `v.group_tile()` the contiguous
    slice `[group.index() * g, min(group.index() * g + g, e))`, so a partial group gets a shortened tile; through a
    `&mut` slice they are `&mut` borrows that no other lane holds. When the source is `over grid(v.len())` (or a
    `requires` clause of the kernel bounds `e` by `v.len()`, as for `x` in `saxpy`) they need no check; otherwise
    they take `else outside`;
  - **decided indices:** an access `y[i]` whose index expressions the checker decides pairwise distinct across lanes
    (affine in the lane and group indices); any other plain write by index is refused with the pair of lanes that
    may collide;
  - **scoped atomics**, or writes separated by a barrier of the right scope. `scope device | system` atomics are
    ordinary RC11 atomics. `scope subgroup | group` atomics run on the hardware's scoped atomics under a
    scoped-RC11 row. It needs that row and its form theorem in `core/`, with B's `Sw` carrying the scope
    (accelerator model work, below).
- **Uniformity is a type.** `uniform<grid> T`, `uniform<cluster> T`, `uniform T` (the group), `uniform<subgroup> T`
  and `uniform<quad> T` are values that are the same for every lane of the grid, cluster, group, subgroup or quad.
  The scopes nest, so the types form a chain: `uniform<grid> T` is a `uniform<cluster> T`, which is a `uniform T`,
  which is a `uniform<subgroup> T`, which is a `uniform<quad> T`, which is a `T`; each converts implicitly to the
  next and never back.
  - **Sources.** `uniform<grid>` are: the argument record of a dispatch or draw (the parameters of a compute kernel,
    and the parameters of a geometry or fragment kernel that are not stage inputs), constants, and the grid,
    cluster and group sizes. `uniform<cluster>` are `cluster.index()` and the results of cluster reductions;
    `uniform` (the group) are `group.index()`, `view.index()` and the results of group reductions. A load at an
    index of some scope from a `&` region that no lane of the same dispatch writes has the scope of its index.
    Results of subgroup reductions and `subgroup.broadcast` are `uniform<subgroup>`. **Stage inputs are never uniform:** the vertex record `v: V` of a fragment kernel, the
    per-vertex index of an `indexed` source and the lane's own indices (`grid.index()`, `lane`,
    `lane.vertex()`) are plain values. An operation on values of one scope has that scope; a value that depends
    on a plain value is plain.
  - **Control.** A statement is under scope `s` when every enclosing condition, loop bound and `match` scrutinee has
    type `uniform<s>` or a wider scope. **Divergent exits:** the predicate of a `return`, `break`, `continue` or taken
    `else`/`inactive` channel has the scope of the values deciding it, and its handler is under that scope. A
    channel taken under a condition narrower than `s` makes the handler, the rest of the enclosing body, every later
    iteration of the enclosing loop **including its head**, and all code after the loop join narrower than `s` (the
    meet over lanes that can still arrive). A scoped operation under `s` is admitted only if every lane of `s` can
    still arrive at it in that iteration. **Joins:** a variable assigned in the branches of a condition of
    scope `s` has at most scope `s` after the join.
  - **Calls.** A function that contains a scoped operation states the scope it needs as `fn f(…) under uniform<s>`;
    it may be called only from a statement under that scope, and its parameters keep their declared uniform types.
  - **Uses.** `grid.barrier()` needs `uniform<grid>`, `cluster.barrier()` `uniform<cluster>`, `group.barrier()`
    `uniform`, subgroup operations
    `uniform<subgroup>`, and derivatives and implicit mip levels `uniform<quad>`. In a fragment kernel, quads are
    completed by **helper lanes**: they run the code so that derivatives are defined, their writes and atomics
    have no effect, and `discard` turns a lane into a helper lane instead of ending it, so a quad stays complete
    after `discard`.
  Uniformity is therefore checked by types at the point of each scoped operation, and no barrier can hang.
- **Textures, samplers and storage images are types.** `texture2d<F>`, `texture3d<F>`, `texture_cube<F>`,
  `texture2d_array<F>` and `storage2d<F, rw>` carry their format `F` (`rgba8_unorm`, `rgba8_srgb`, `rgba16f`,
  `r32f`, `d32f`, …, the formats the row lists); `sampler<filter, address>` carries filtering and addressing.
  `t.sample(s, uv)`, `t.sample_level(s, uv, lod)` and `t.gather(s, uv)` read through a sampler; `t.load(xy) else
  outside` and `img.store(xy, v) else outside` read and write texels by integer coordinates. A format the selected
  row does not list is refused by name for that target.
- **Bindless resources.** A parameter `ts: &[texture2d<rgba8_srgb>] in bindless` (likewise for buffers, storage
  images and samplers) is a typed array of resources indexed by any value, uniform or not: `ts.at(i) else outside`
  yields the resource, and `ts.at_or(i, d)` yields it or the resource `d` without a channel (and so without a
  divergent exit). The array is a region whose entries the driver writes from `accel<r>` values of mapped
  regions with the rights of the element type, so an entry can never name an unmapped region or a wider right;
  the compiler lowers non-uniform indexing to what the row's table gives.
- **Special units are cells of GIR, reachable from Gabbro** (MACHINE-IR-PLAN §4.4):
  - matrix units (tensor cores, matrix cores, NPUs): `mma<m, n, k>(a, b, acc) by subgroup | group | cluster` over
    tiles, under `uniform<subgroup>`, `uniform` or `uniform<cluster>` control respectively and with `m`, `n`, `k`
    and the tile descriptors uniform in that scope; the per-lane operand fragments are the distinct values the cell
    assigns to the lanes. The element types are read from the operand types (`f16`, `bf16`, `f8` as OCP E4M3,
    `f8e5m2`, `f4` as OCP E2M1, `i8`, `i4`, `tf32`), structured-sparse variants as their own family (`mma_sparse<…>`);
  - ray tracing units (RT cores, ray accelerators): `ray.intersect_box(node, ray)`, `ray.intersect_triangle(tri,
    ray)` and `ray.traverse(bvh, ray, query) -> hit` over a BVH in a declared layout, the any-hit and closest-hit
    logic as Gabbro closures the traversal calls; `hits.reorder(key)` reorders lanes by a key (shader execution
    reordering); opacity and displacement micro-maps as layouts the traversal reads;
  - texture units: the texture methods above over textures in a declared layout.
  On a target without such a unit the cell is ordinary GIR and tiles into vector cells, so the same source runs
everywhere and the unit only changes speed. A BVH or texture layout the vendor keeps undocumented can be built
only by the vendor's driver code: written in Gabbro it is program logic like any driver; outside the image its
answers are unbounded outside events, checked at arrival, and no leg rests on them; a documented layout (AMD's
BVH nodes,
linear and tiled texture formats) is built by the program.
- **Every guarantee holds for kernels.** Kernels are forms of the language and their lanes are contexts of A and
  B (PERFECT-MODEL §2.6), so `gabbro_goal`, `gabbro_safety` and `gabbro_ni` cover them with no exception and no
  weaker variant. What each guarantee needs on an accelerator, and the rule that provides it:
  - **Refinement and faithful effects.** Every lane step is a reference step; a kernel's effects are its writes to
    the regions of its argument record, nothing else, and they become visible to the driving code only at the
    completion fence.
  - **Memory safety and authority.** A lane accesses only the regions of its argument record, its `group` and
    `private` memory and bindless entries, each through a held, typed handle with the needed right; there is no
    number-to-address conversion, no allocation and no release inside a kernel. The accelerator reaches only what
    its page tables map; the tables are written by `gs.map` under the row's format, with rights no wider than the
    lent region's. Without a trusted accelerator MMU the IOMMU (§4.12) confines it. `take back` requires the unmap
    and the flush of the accelerator's translation caches; a completion that does not arrive takes `else hung`,
    and the regions go to quarantine.
  - **Contracts and invariants.** A dispatch decides the kernel's `requires` (above); its `ensures`, over the
    regions it was given `&mut`, are known to the driving code after the completion fence has been awaited.
    Invariants of types written by lanes (`draw_args<P>`, `Meshlets<…>`, every user type) are established by the
    writing lane and hold at every barrier and at the fence.
  - **Race freedom.** Disjointness per phase (above); a barrier, a completion fence and an atomic pair are the only
    synchronisation. A release–acquire pair synchronises two lanes only when both lie in the pair's scope (a
    `scope group` atomic synchronises nothing across groups); a pair whose scope does not contain both lanes, or
    synchronisation only by a fence or a release sequence, is refused, as on the CPU (§2.2 `RaceFree`).
  - **TOCTOU freedom.** A kernel reads only regions lent to its accelerator, which no other party writes while the
    lend lasts; memory shared with a running device or the host is read only through `copy from shared` (§4.6).
  - **Leak freedom.** Tokens of `copy_async`, `tensor.load_async` and `mma_async` are linear and lane-local: every
    token is waited on by its lane before that lane, its group or the kernel ends, or the kernel is refused. `group` and `private` memory end with their group and lane.
  - **Deadlock freedom and progress.** A lane never waits on another lane except at the barrier forms of this
    section (group and cluster barriers under uniform control, `grid.barrier() else not_resident`,
    `group.split` pipelines and `token.wait()`). Spinning on a value another lane or group writes, and locks
    inside kernels, are refused, because no family guarantees that a waiting group lets another group run. Every
    kernel terminates within its cost bound, and the driving code waits only `within budget else hung`.
  - **Bounds and budgets.** The cost bound per lane, the grid and the row's per-op durations bound a dispatch's
    time; `group` memory per kernel and `private` memory per lane are decided below the row's capacity (kernels have
    no recursion, so their stack depth is at most the decided per-lane cost bound); the dispatch's time is charged to the budget of the domain that
    issues it.
  - **Information flow and timing.** Flow rules apply in kernels as on the CPU: a branch, loop bound, index,
    texture coordinate or bindless index that depends on a high value runs on the accelerator under the family's
    timing row (data-independent timing of its units, the per-accelerator counterpart of row kind 5), and
    divergence is such a branch. The model is extended for this (accelerator model work below). Kernels of different isolation domains on one accelerator are isolated in time only with the
    time protection of §4.21 for the accelerator: its shared caches and translation caches partitioned by colour,
    or flushed by the family's flush unit at every switch between domains, and no concurrent execution of two
    domains' kernels on shared units unless the row partitions them.
  - **Erasure.** Storage that held a secret is overwritten before reuse: `group` memory at the end of its group,
    `private` memory and the lane's registers at the end of its lane (the compiler emits the clearing, so a later
    dispatch of any domain finds no trace), and global regions as on the CPU.
  - **Cryptographic hygiene.** `key<purpose>` values, nonces and MAC comparisons follow the same rules in kernels;
    a comparison of a MAC or signature in a kernel takes the same steps for every secret value, which the family's
    timing row provides.
  - **Determinism.** In a program with `declare deterministic`, every kernel result is a function of its inputs:
    reductions fold in fixed lane order, no fast-math, and atomics are admitted only when the final value is
    independent of their order (integer `add`, `min`, `max`, `and`, `or`, `xor` whose returned old values are
    not used); floating-point atomics and atomics whose returned values are used are refused there.
  - **Portability.** The same accepted kernel computes the same results on every admitted family:
    - a kernel that uses subgroup operations declares its width, `over grid(n) group(g) subgroup(32)`; a family
      that cannot run that width is refused by name for that kernel, and `subgroup.size()` is that constant. A
      kernel using subgroup operations requires `w` to divide every group size and the grid extent — for
      `over grid(n) group(g)`, `w ∣ g` and `w ∣ n`, decided where the packet is built; for another source the
      checker decides the same where that source's extent is decided (the draw packet for `indexed`), and a
      subgroup form whose source admits no such decision is refused; a partial subgroup is refused;
    - every special unit and every fixed-function stage (rasterization coverage and the top-left rule, attribute
      interpolation, texture filtering and addressing, format conversion, blending, depth and stencil tests,
      matrix and transcendental operations) has one exact meaning in the language, its GIR form, and runs on the
      family's hardware unit: the unit's catalogue row promises exactly that meaning, and its libAB program is that
      meaning. What a vendor leaves undefined (raster tie rules, orders) is fixed by the language's meaning and
      measured against the silicon like every row; a catalogue row never widens the meaning to "every result the
      row allows".
  - **Fault protection** (PERFECT-MODEL §2.5). Protected types, variables and blocks keep their meaning in kernels;
    the fault envelope of the accelerator's memory, caches and registers is the family's `FaultEnvelope` row.
  - **Persistence.** Persistent places are not reachable from kernels; a kernel argument of a persistent region is
    refused.
- **Accelerator model work.** The hardware units are used; the model is extended so that every guarantee above
  holds over them (AGENTS: the model first, then checker, compiler and this plan). What `core/` gains:
  - **Per-accelerator rows in the one catalogue, as arguments of the existing kinds.** The kind space is full
    (`32 * arg + kind`, `kind < 32`), so no kind is added: for kinds 2 (partitioned), 5 (data-independent timing),
    14 (timing flush), 3 (reliable memory and caches) and 7 (reliable registers and execution units), argument
    `0` stays the CPU and argument `a ≥ 1` reads the field of accelerator `a` in `Hw` (new fields as functions
    over the accelerator id): data-independent timing of its units, its shared timing state (caches, translation
    caches, scheduler) partitioned per domain or erased by its flush unit at every domain switch, and its fault
    envelope. The rule that an argument-less kind is selected only with argument zero is widened for these kinds,
    and `declare … N` selects them like every row; `rowsHold` reads them.
  - **`AcceleratorRow` carries them** (`Katalog/Rows/Form.lean`): its timing promise, its flush unit, its
    `FaultEnvelope`, the units it promises exact, and the command processor's indirect-count clamp.
  - **One libAB program per unit with the language's exact meaning** (PERFECT-MODEL §8.6 item 2): rasterizer
    (coverage, top-left rule, sub-pixel precision), attribute interpolation, texture filtering and addressing
    (point, linear, mip), format conversion, blending, depth and stencil, transcendental functions, and the
    command processor's indirect draw with `min(*n, max)`; each with its profile, and each proved equal to the GIR
    form of the same operation. The command-processor program (today `core/Core/Trusted/Platform/DevicesAccel.lean`,
    without a bound word or `min`) gains the bound word and the `min`.
  - **Scoped atomics:** a scoped-RC11 row for `scope subgroup | group` and its form theorem, with B's `Sw`
    carrying the scope.
  - **The legs over accelerator contexts:** time isolation and timed noninterference using the accelerator's
    flush unit, erasure of its registers and `group` memory, and masked faults under its envelope.
  - **Non-vacuity:** a satisfiability lemma per new row (`_erfuellbar`), an accepted kernel program that uses each
    unit, and a refused program per row that breaks it without the row.
- **Targets.** An accelerator family is a target table of GIR (wave width as vector length, register files as
  location counts, scopes, matrix, ray and texture cells) with rows measured by M on the accelerator. Families with
   a documented ISA (AMD RDNA/CDNA, Intel Xe) are compiled to their bytes. A family whose ISA is reachable only
through a vendor compiler (NVIDIA PTX, SPIR-V drivers) has that compiler as the last step of its table, named as
an outside-software row: its output is checked like every module load (genuine by the program's own hash or
attestation, §2.1), and no guarantee rests on the row itself.
- **Separate accelerator images.** Accelerator images are declared per family
(`image kernels format accel for amd_rdna3, intel_xe2 implements render_kernels { kernel shade; }`) and loaded
per family into a device space (`load module bytes as render_kernels for amd_rdna3 into gs`); `k.shade` is typed
accelerator code and dispatches only with an argument record of the same kernel signature, interchangeably
whether the code comes from the image record or a loaded module. Retirement waits for every dispatch fence
before unmap and flush of the device translation caches; the shared dispatch machine is reused, no second
machine exists for this.
- **Ray tracing pipelines.** The declaration
  `raytrace NAME { geometry: […], miss: M, payload: P, attributes: A, max_depth: n }` names no family, like a
  pipeline (§4.20.1), and binds one
  hit-program body per geometry kind and role (`closest` writes the payload and releases it before the next bounce,
  `any` only reads, `intersection` produces the hit with attributes); `NAME.trace(tlas, ray, payload, mask: m)`
  runs one traversal over the shared dispatch machine, `hits.reorder(key)` reorders lanes by key, and `accel.build`
  / `accel.refit` manage BLAS/TLAS structures with motion blur and masks (refit only on the recorded build
  topology). Trace, build and refit are commands over `AccelDispatchState` with fence completion and the shared
  budget; BVH and payload authority are held regions. The compiler generates the typed shader-binding table from
  the declaration; there is no surface form for a handwritten table. The checker derives the recursion depth,
  payload writers, cost and release discipline from the hit bodies, the geometry kinds per body, instances from
  built structures only, and refuses the NVIDIA family as an accelerator selection (vendor component as
  environment row); AMD and Intel rows grant the ray units, and without a unit the same cells run as vector
   code. Callables are ordinary functions.

### 4.20.1 Rendering: geometry, fragment, pipeline, draw

The vertex type names how each field reaches the fragment stage. `position` is the one `clip` field and is
mandatory; every other field is `smooth` (perspective-correct interpolation) or `flat` (taken from the provoking
vertex):

```gabbro
struct V { clip position: vec4<f32>, smooth uv: vec2<f32>, smooth normal: vec3<f32>, flat material: u32 }
```

One geometry form covers mesh and amplification outputs over `grid(n) group(g)` and
`indexed(idx, topology) group(g)` sources, one lane per referenced vertex. The output is produced by exactly one
`emit` in tail position, so "exactly once" is a property of the syntax:

```gabbro
kernel fn shade_mesh(m: &Meshlets<max 256 vertices, max 256 primitives> in global) over grid(64) group(8)
    -> mesh<V, P, max 256 vertices, max 256 primitives> cost <= 100 ops
{
    let (nv, np) = m.counts(grid.group());           // uniform: a load at a uniform index from a read-only region
    emit mesh(nv, np) else too_many {
        vertex i    => m.vertex(i),
        primitive j => triangle(m.index(j, 0), m.index(j, 1), m.index(j, 2)),
    }
}

kernel fn shade_vert(vs: &[Vertex] in global, idx: &indices<N> in global) over indexed(idx, triangle) group(8)
    -> mesh<V, P, max 256 vertices, max 128 primitives> cost <= 100 ops { … }

kernel fn shade_amp(objs: &[Object] in global) over grid(16) group(4)
    -> launch<shade_mesh, Payload, max 64 groups> cost <= 60 ops { … }
```

`emit mesh(nv, np) else too_many { vertex i => …, primitive j => … }` requires `nv` and `np` to be `uniform`; counts
above the declared maxima take `else too_many`. Every path of a geometry kernel reaches its one `emit`: a `return`,
`discard` or unhandled `else` channel before it is refused, so every channel taken earlier ends in the body itself.
The primitive arm's indices must lie below `nv`; in the example this follows from the invariant of
`Meshlets<max …>`, a type whose values carry, per meshlet, counts within the maxima and primitive indices below
the meshlet's vertex count (an invariant established where the meshlets are written, like every invariant of the
language). `emit launch(groups, payload) else too_many` is its counterpart for
amplification. Inside the arms, `lane.vertex()`, `group.lane()` and `grid.group()` are available. No tessellation or
geometry shaders.

The `indexed` source likewise carries an invariant: `idx` has a buffer type `indices<N>` (every value `< N`),
established where it is written like every invariant; the pipeline declaration pairs it with the vertex source, and
the checker decides `N` equals that source's length at the kernel's implicit clause where the draw packet is built,
not at the pipeline declaration alone. A plain `&[u32]` indexed source without the invariant is
refused.

The fragment stage returns its render targets by name and format; `depth` is a target like the others:

```gabbro
kernel fn shade_frag(v: V, ts: &[texture2d<rgba8_srgb>] in bindless, missing: texture2d<rgba8_srgb>,
                     s: sampler<linear, repeat>) over fragments
    -> (albedo: rgba8_srgb, normal: rgb10a2) cost <= 50 ops
{
    let t = ts.at_or(v.material, missing);        // no channel, so the quad stays complete for the derivatives
    (albedo: t.sample(s, v.uv), normal: encode(v.normal))
}
```

Input is exactly the vertex type `V` of the geometry, and it is a stage input: plain, never uniform. Derivatives
and implicit mip levels are allowed only under `uniform<quad>` control; `discard` is allowed anywhere and turns the
lane into a helper lane (§4.20, uniformity).

```gabbro
pipeline shade_pipe {
    geometry: shade_mesh,
    raster:   { cull: back, front: ccw, samples: 4, views: 1 },
    depth:    { test: less, write: true, format: d32f },
    fragment: shade_frag,
    targets:  { albedo: { blend: alpha, resolve: true }, normal: { blend: replace } },
}

draw(shade_pipe, groups: 3, args: shade_args, targets: shade_targets) else hung;
draw_indirect(shade_pipe, from: cmds, count: n, max: cmds.len(), args: shade_args, targets: shade_targets) else hung;
```

- **Targets are typed.** The fragment's output record and the pipeline's `targets` name the same targets, and their
  formats must agree with the target images bound at `draw` (`shade_targets: targets<shade_pipe>`); a mismatch is
  a type error at the declaration or at the `draw`. `resolve: true` adds a single-sample resolve image of the same
  format to that target; `samples: 1` with `resolve: true` is refused.
- **Multiview.** `views: n` renders `n` views in one pass; `view.index()` is `uniform` in geometry and fragment.
- **Indirect draws.** `cmds: &[draw_args<shade_pipe>] in global` is an array of typed draw records that a kernel
  wrote, and `n: &u32 in global` the count it wrote. `draw_indirect(…, from: cmds, count: n, max: m, …)` is driver
  code like every draw:
  - **the bound is the program's:** `m` is a value of the driving code, and the checker decides `m ≤ cmds.len()`
    where the packet is built;
  - **the clamp is the hardware's:** that the command processor reads `*n` once and draws `min(*n, m)` records is
    the behaviour of the family's command-processor program, with `m` as its parameter (no leg rests on `*n`
    itself, which is an answer of the device memory). A device-written count needs the bound word and the `min`
    in the family's command-processor program in `core/` (accelerator model work, §4.20). A count the driver
    writes and the checker decides `≤ m` needs no clamp;
  - **records are valid by type:** `draw_args<P>` carries as type parameters the lengths of the buffers it was
    validated against; its group/vertex and instance counts lie within the row's limits and the pipeline's declared
    maxima, and its index range, vertex offset and first instance lie within buffers of those lengths. A kernel
    creates one only through `draw_args<P>::new(…) else outside` against the buffers of its own dispatch.
    `draw_indirect` accepts the record array only when each carried buffer length is ≤ the corresponding length
    bound in its `args`, decided from region metadata where the packet is built;
  - **order and disjointness:** the writing dispatch holds `cmds` and `n` as `&mut` until its completion fence; a
    `draw_indirect` takes them as `&`, which is available only after that fence has been awaited, and no dispatch
    may hold them as `&mut` until the draw's own fence has been awaited.

A pipeline names no family, like a kernel: the image that contains it lists the families
(`image kernels format accel for amd_rdna3, intel_xe2 …`), and the pipeline is typed and compiled ahead of time
for each of them (`image.pipeline(shade_pipe for amd_rdna3)` yields `accel_pipeline<shade_pipe>`, as
`image.kernel(saxpy for amd_rdna3)` yields `accel_code<saxpy>`; `raytrace` declarations likewise); the draw
packet is its typed layout for that family. Neither the pipeline nor the image has a failure channel: a feature
that a listed family's row lacks is refused at the image declaration, naming the pipeline, the feature and the
family. There is no run-time, no start path and no
Vulkan interface in the compiler; the driver is program code. Fixed function (vertex fetch, primitive
assembly, mesh hardware, rasterizer/MSAA/Hi-Z, depth/stencil, blending, texture filter) is catalogue rows
per family (AMD RDNA/CDNA, Intel Xe documented; NVIDIA only through a vendor component as an environment
row); pipeline state is typed parameters of these rows. Stage meaning: lanes per source, and interpolation,
raster coverage, blending, depth and stencil with the one exact meaning of the language (portability above), so a
family's row describes how its units realise that meaning, never a range of results; Early-Z is an optimisation
without meaning change. Checker: geometry output equals fragment input per field, counts under maxima, primitive indices
under vertex count, `indices<N>` with `N` the vertex source's length, one `emit` in tail position with uniform
counts and no exit before it, derivatives under `uniform<quad>`, `max ≤ cmds.len()` and the carried buffer lengths
at every `draw_indirect`, fragments write only bound targets in declared format, cost bound per stage; memory, isolation, NI and erasure as for
compute kernels.

### 4.20a Performance cells

The following performance cells are admitted; the checker
decides each of them, the compiler has no per-program work beyond tiling them into GIR cells:

- **Subgroups.** `subgroup.reduce(op, x)` and `subgroup.scan(op, x, inclusive | exclusive)` with
  `op ∈ {add, mul, min, max, and, or, xor}`; `subgroup.ballot(p)`, `subgroup.all(p)`, `subgroup.any(p)`,
  `subgroup.match(x)`, `subgroup.broadcast(x, from: l)` and `subgroup.shuffle(x, from: l)`. They are admitted only
  under `uniform<subgroup>` control and only in a kernel that declares its width (`subgroup(w)`, with `w` dividing
  the group size and the grid extent, §4.20); anything
  else is a type error, so a subgroup can never split at an operation and its result never depends on the family.
  - **`where: p`** (optional on each) makes only the lanes with `p` true participate: they contribute to reductions,
    scans, `ballot`, `all`, `any` and `match`, and the others receive the result without contributing (the identity
    of `op` for an empty set).
  - **`broadcast(x, from: l)`** needs `l: uniform<subgroup>`, `l < subgroup.size()` decided and lane `l`
    participating (decided from `p`, or `else inactive`); its result is `uniform<subgroup>`.
  - **`shuffle(x, from: l)`** allows a different `l` per lane; `l < subgroup.size()` must be decided for every lane
    (or the shuffle takes `else outside`), and a source lane that does not participate takes `else inactive`. Its
    result is a plain value.
  Reductions fold lane values in lane order; the order is fixed, never a fast-math variant.
- **Asynchronous copies.** `group.copy_async(src -> dst)` and `tensor.load_async(desc, coords -> tile)` issue a
  linear token and guard the destination; the destination is unreadable and unwritable until `token.wait()` after
  the device answer. An unissued token takes the `else` channel; before the answer the queue stays pending.
- **Cluster.** `over grid(n) group(g) cluster(c)` requires `g*c` to divide `n`, decided where the packet is built;
  a partial cluster is refused, and a family that cannot co-schedule `c` groups is refused by name for that kernel. `cluster.barrier()`, `cluster.rank()`, `cluster.shared(…)`: the barrier needs
  `uniform<cluster>` conditions, the rank lies below the cluster size, a shared buffer is held
  with its rank in range.
- **Grid-wide barrier.** `grid.barrier() else not_resident` in a `cooperative` kernel needs `uniform<grid>`
  control and advances only when every group is resident within the row capacity; otherwise the `else` channel is
  taken and no lane hangs. On the `not_resident` path no synchronisation happens: code after the barrier continues
  the phase before it, and disjointness/ordering are decided on that path as in the pre-barrier phase;
  synchronisation is credited only on the fall-through path.
- **Asynchronous matrix operations.** `mma_async<m, n, k>(a_tile, b, acc) by group else unsupported` issues
  asynchronously with a token and a wait like a copy. Admitted only under `uniform` control, with `m`, `n`, `k` and
  the descriptors uniform; the wait follows the same rule. The element types come from the operands, and a format
  the row does not name takes `else unsupported`.
  Named gap: the `f4` format has no catalogue constructor (`MmaFormat` ends at `tf32`);
  the model reads the row's format list, so adding the constructor needs no model change beyond the row.
- **Producer–consumer groups.** `group.split(producers: p, consumers: c, stages: s)` is hang-free exactly for
  positive fixed roles, a positive stage count within the row limit and roles that fit one group; anything else is
  refused.
- **Floating point.** No fast-math: a kernel with fast-math is refused, `fma` is explicit and exact
  (`a * b + c`), reductions over one lane are that lane.
- **Rows.** Every cell reads its formats, residency capacity and pipe limits from the selected catalogue row;
  without the named unit the same source evaluates identically over vector cells.

Joint satisfiability is required over three kernel programs (GEMM with cluster and `mma_async`, subgroup reduction,
copy pipeline with arrival and wait) and refused counterprograms for every accelerator rule: shuffle under a
non-uniform condition, read before wait, non-resident grid barrier, hanging producer–consumer pipeline, two lanes
writing one place in one phase, plain and atomic access to one place in one phase, a release–acquire pair across
groups at `scope group`, a spin wait on another group, an unwaited token, a high-dependent branch without the
timing row, a floating-point atomic under `declare deterministic`, a subgroup operation without a declared width,
a `draw_indirect` with `max` above `cmds.len()`, a barrier in a loop after a loop-carried divergent `break`,
a `grid.barrier()` under `group.index() == 0`, `mma` with lane-dependent `m`, `n`, `k` or descriptors,
an `indexed` source over a plain `&[u32]`, a `draw_indirect` whose records were validated against longer
buffers than those bound, a partial cluster, a protected form in a kernel without the family's fault-envelope
row, a persistent region reached by a kernel (as an argument, through a bindless entry or through a mapping), a
MAC comparison in a kernel without the family's timing row, an unwaited `tensor.load_async` token, a read in
another group after `grid.barrier() else not_resident` of a place written before it, a subgroup operation over a
grid extent or group size its width does not divide, a `scope group` atomic without the scoped-RC11 row, an image listing a family whose
row lacks a feature of a pipeline it contains (accepted with the same pipeline in an image listing only families
whose rows grant it), and a `draw_indirect` with a device-written count without the family's command-processor row selected. Each guarantee above is exercised
by an accepted kernel program and broken by a refused one; for timing/flow, fault protection, scoped atomics and
device-written counts the accepted program selects the row the accelerator model work of §4.20 adds to `core/`, and
the refused counterprogram is the same program without that row selected.

### 4.21 Time protection between domains (B41)

Two isolation domains (B18) may be declared isolated in time; then no timing channel remains between them
(`TimeIsolation`, PERFECT-MODEL §2.1). The kernel that schedules them is program code; the language checks it.

```gabbro
domain guest_a isolated in time from guest_b {
    colors 0..7;                                     // cache colours of its frames (row: cache geometry)
    slice 2 ms;                                      // fixed time slices
}
let f = frames.take(colour in guest_a.colors) else none;    // the frame allocator is program code
switch to domain guest_b with time protection;              // flush per row, fixed switch time, deferred interrupts
```

- Every piece of shared microarchitectural state the platform's rows name is handled one of two ways: PARTITIONED
  (cache colours from physical frame bits, way partitioning, bandwidth regulation where the row offers them) or
  FLUSHED at every switch between the two domains (L1 caches, TLBs, branch predictors, by the instructions the
  row names). The checker decides that every frame mapped into `guest_a` has one of its colours, that every switch
  between the two goes through `with time protection`, and that two domains sharing unpartitioned interconnect
  are never scheduled at the same time on different cores.
- `switch to … with time protection` performs the flushes of the rows, pads the switch to the fixed time the row
  states, and defers the interrupts of the other domain until its own slice. In the trusted base the flush is the
  instruction `flushTiming`; the hardware row `timingFlush` (kind 14) states that the timing state it leaves and
  the time it takes depend on nothing before it. Its cost, and the cache share lost to
  colouring, are paid only by domains declared isolated in time.
- Hardware without a flush or partitioning for a shared piece of state cannot host such a pair, and the checker
  refuses it there; the rows name what exists.
- **SMT stays usable.** Hardware threads of one core (SMT siblings) share ports, L1 caches, TLBs and predictors,
  which no flush separates while both run. The rule is core scheduling: at every moment the siblings of a core run
  contexts of ONE domain, or idle. Threads of the same domain use all siblings freely; a pair isolated in time
  never shares a core at the same moment; domains not declared isolated in time are not restricted. The checker
  decides it from the scheduler's dispatch code (program logic) and the core topology row, so SMT costs only the
  sibling slots a domain cannot fill.

### 4.22 Memory integrity under hammering (B44)

DRAM can flip bits in a row when its neighbouring rows are activated often (Rowhammer). Code of one domain can
then change memory of another domain without any access to it, and every guarantee that rests on memory holding
what was written would fail. The platform row that states memory integrity therefore names one of three defences,
and without one of them no row of that memory is selectable:

```gabbro
memory dram0 defence hardware;                         // PRAC or RFM with a certified threshold, or ECC with
                                                       // reported uncorrectable errors and a stated hammer bound
memory dram1 defence guard rows 2;                     // the program's frame allocator keeps 2 rows between domains
let f = frames.take(rows of guest_a) else none;        // frames come from the rows of their domain
```

- `defence hardware`: the row cites the DRAM generation's mechanism (DDR5 per-row activation counting, refresh
  management) and its stated activation threshold; memory holds what was written under every access pattern.
- `defence guard rows n`: the row states the DRAM address mapping (physical address to channel, rank, bank, row)
  and the blast radius `n` of the part. The frame allocator is program code; the checker decides that every frame
  mapped into a domain lies in rows owned by that domain and that between rows of two different domains (the
  kernel counts as one) lie at least `n` rows owned by nobody or by one of them alone. Hammering can then only flip
  bits in the hammering domain's own rows, which the language already treats as that domain's own behaviour.
- Data a domain wants protected against its OWN hammering, or on DRAM without a defence row, can use
  `protected(authenticated)` (PERFECT-MODEL §2.5).
- Cost: with `defence hardware` none; with guard rows the memory of the guard rows, only between domains.

## 5. Typing, acceptance and the trust boundary

- The checker tracks the execution state, held regions, device values, lent regions and their quarantine,
  environment services, loaded-module handles and mask/priority facts at every code point (a typestate). It refuses:
  a construct in a state that lacks it, a jump into another state without `jump long`, a `jump long` whose target
  code or stack is not mapped in the target space, a region used after it was moved, a lock or wait in a nonmaskable
  entry, a guest access outside §4.7, a service used after it was consumed, a device through a RAM view, an unmapped
  or unflushed reuse, a device lent or assigned without its IOMMU mapping where the platform has an IOMMU, a
  DMA-capable device granted to an untrusted guest or VM without an attached isolation group, a device value used
  after resume before reinitialisation, a world switch with memory not partitioned, a declared register that a
  construct manages, a memory kind the region or target cannot realise, an entry kind the platform lacks, a
  `dma_addr` field written with anything but a `dma` value of a region lent to that device, `enable dma` without
  the attached group (IOMMU) or without the checked identity and complete DMA fields (no IOMMU), reuse of a
  quarantined region, a typed use of a taken-back region without decoding, a store shape the target never has
  (outside compile-time selection), a code value from any producer but the image record and `load module`, `unload` with a handle still out, a timed block whose bound is not proved, a second copy of guest or
  shared-device bytes within one invocation, a fact about shared state used after a release point without
  re-establishing it (B23), a run-time check without an `else` channel, unsupported targets by name. A failed run-time
  check always continues on its `else` channel, never stops or ends the program. A computed address is never refused
  for its origin: it
  is checked against the authority it selects in.
- Every construct and generated frame accounts for all architectural effects: register and flag state, hidden stack
  traffic, privilege, translation, masks, faults and their exits, interleavings and the atomic rely. A generated
  construct is not implicitly atomic; masking is not a multicore lock.
- Trusted base: Lean's kernel and `propext`, `Classical.choice`, `Quot.sound`. Below the model: `Hardware T` (every
  row computes its cell, the 16- and 32-bit rows and the privileged rows included, per active microcode revision),
  the hardware frame, `Mmu`, `IrqDelivery` (non-maskable, debug and performance events as the manual specifies,
  blocking rules and terminal outcomes included), `VirtUnit`, `Iommu` (an envelope of IOMMU, interconnect and
  endpoints), `SecureUnit` (a platform envelope), `ResetState` (per processor: the state at the reset vector and at
  the arrival of a further core), device contracts, the memory-model reading. A device contract states when the
  device answers (the CONTENT of every answer is checked, §4.6) and, only for a device outside the `Iommu` envelope,
  its DMA: no DMA while DMA is not
  enabled, with DMA enabled only at addresses from its declared `dma_addr` fields within their lengths, and no DMA
  for a buffer after the declared completion signal. Where an address came from (a configuration read, a firmware
  table, arithmetic) is never an assumption.
  Environment: `FirmwareHandoff` (UEFI), `BiosHandoff` (16-bit loader), the firmware services of §4.8 including
  the resume arrivals they establish, resident firmware as a selected catalogue row. For timed blocks only:
  `ClockRate` and `RowTiming` (§4.18). Everything else — boot, allocators, page-table code, schedulers, drivers,
  loaded modules, run-time generated code, emulators, hypervisors, monitors and provided firmware services — is
  software inside the image and the user's logic (b).

| What can go wrong in a driver | What carries safety | Assumption left |
|---|---|---|
| a computed address is wrong | `r.at`, `device at … in io` check against held authority | none |
| a device answers garbage or vanishes | every answer validated once before use (S9, A6) | none |
| a device writes memory by DMA | IOMMU space of its group | `Iommu` |
| the same, without an IOMMU | `dma_addr` typing, `enable dma` identity check | the DMA clause of the device contract |
| a device never signals completion | quarantine | none |
| modules loaded at run time | linking theorem for genuine modules; genuineness is program logic | that the bytes are genuine (program logic) |
| foreign CPU code | guest or Gabbro emulator | none |
| a microcode update | per-revision catalogue rows | `Hardware T` for the new revision |

## 6. The platform unit

A platform unit contains data and the arrival code of its arrival states, and it is the only per-target source; the drivers of
the devices a platform has are chosen by compile-time selection (§4.10), and a driver for the same device is the
same source on every architecture:

| Kind | x86-64 PC | AArch64 virt/board | RISC-V 64 virt/board |
|---|---|---|---|
| registers | MSRs by number (PAT, …), device registers | system registers by name, device registers | CSRs by number, device registers |
| addresses | device windows, I/O ports, reset vector, the < 1 MiB arrival page, interrupt vector numbers | device windows, interrupt IDs | device windows, interrupt IDs |
| arrival states | reset (16-bit), BIOS loader (16-bit), UEFI (64-bit), further core (16-bit) | reset (EL3/EL2), UEFI (EL2/EL1), PSCI core start | reset (M), SBI (S), SBI hart start |
| environment interfaces | UEFI, BIOS | UEFI, PSCI | SBI, UEFI |
| arrival code (Gabbro) | 16-bit further-core arrival (and resume from the real-mode waking vector) ending in `jump long` | PSCI arrival with translation off, from the context identifier to `jump long` | SBI arrival with `satp = 0`, from `a0`/`a1` to `jump long` |
| interrupt controller, timer | local APIC + I/O APIC, TSC deadline | GICv3, generic timer | AIA or PLIC, Sstc or SBI timer |
| page size, discovery | 4 KiB; ACPI | 4/16/64 KiB granule; devicetree or ACPI | 4 KiB; devicetree |
| virtualisation, IOMMU | VMX and SVM; VT-d and AMD-Vi | EL2 (VHE); SMMUv3 | H extension; RISC-V IOMMU |
| secure world, monitor | SMM as its own arrival state, SMRAM locking | EL3, TrustZone (TZASC a device) | M-mode, PMP/ePMP, IOPMP or WorldGuard for DMA |
| resident firmware | SMM, UEFI runtime services | EL3 firmware, UEFI runtime services | M-mode SBI firmware |
| driver selection | `if (platform == pc) then { use … }` (§4.10) | same form | same form |

The arrival code is ordinary Gabbro in a declared state; it uses only the constructs of §4. The kernel proper
does not change between targets; K6 measures that its diff between the three targets is zero lines. Drivers are
per device (the same 16550 driver on every architecture), selected per platform behind common driver interfaces;
they are not part of that measure, and neither is the choice of the discovery parser (ACPI or devicetree).

## 7. Implementation and validation order

1. Model first (PLAN-COMPILER-READY L0–L18): the neutral state of §3 and one G rule per construct, typestate
   acceptance in `accepts`, generic preservation and an `_erfuellbar` lemma per construct (AGENTS.md §3), the
   linking theorem of §4.9. `GabbroGoal` stays on the standard axioms; the low-level assumptions (`ResetState`,
   `BiosHandoff`, `VirtUnit`, `Iommu`, `SecureUnit`, device contracts with their DMA clause, the firmware services,
   resident firmware, non-maskable delivery) are the closed LOW-LEVEL ASSUMPTION LIST of the goal statement in `core/`;
   each enters premise (c) with its construct.
2. Connection to the model and the no-bypass theorem: no path reaches privileged state except through these constructs.
3. Parser/exporter/checker (L10): the constructs above; refusals by name for everything unmodelled. Assembly
   bodies, instruction strings and functions standing for one machine instruction do not exist; the reserved words
   `asm`, `prim`, `raw` and `entrust` are refused (`N594`–`N597`). The duty rules of every construct and their
   generic bridge are in `core/` (C1), complete before the duty proofs of K5 and K8.
4. Compiler (C6, K2, K3): GIR cells and rows per construct, width-16/32 rows on x86-64, generic lowering theorems.
5. Validation (L11): positive — reset to kernel through `jump long`, BIOS and UEFI boundaries, RAM write/read,
   activate/flush, interrupt entry/return, NMI, second core, guest copy, environment exit; a device value at a
   computed address, a DMA round trip with and without an IOMMU, a quarantine after a timeout, a module loaded,
   called, updated and unloaded; generated code. Negative — forged region, wraparound, stale epoch, alias, wrong
   state, `jump long` to unmapped code, bad stack, lock in NMI, double guest fetch, service after exit, missing
   flush, device through RAM view, undeclared register, a computed address outside the held region, a plain number
   in a `dma_addr` field, `enable dma` with a wrong identity, reuse of a quarantined region, a typed read of a
   taken-back buffer, raw bytes made executable without `load module`, `unload` with a live handle. Virtualisation: a VM booting from its
   own 16-bit reset with stage 2, every exit kind, interrupt injection, a passed-through device behind the IOMMU;
   negative: guest-physical alias into host memory, device DMA outside its space, unflushed IOTLB on take back,
   untrusted guest with a DMA device and no IOMMU, nested guest before it is modelled. Further: suspend/resume with
   device reinitialisation, a watchpoint, a counter overflow, a backtrace from a fatal entry, a port grant, a world
   switch to a normal-world kernel by a Gabbro PSCI/SBI monitor; negative: NMI or fault in an intermediate state of
   `jump long` without a handler, reuse of frames before `flush(token)`, a core outside the flushed set activating
   a revoked space, a group with a peer-to-peer path attached as isolated, `take back` on timeout returning the
   region, `make executable` with a remaining writable alias, an intercept set that drops a mandatory control, a
   stale device value after resume, a managed register declared in a platform unit, `resume world` to an arbitrary
   code item, a `--flag` build outside the checked configurations.

Totality claims name their domain: parsing/refusal is total over source input; certified lowering covers the
modelled states, constructs and targets. Unsupported forms refuse; they are never silently erased.

## 8. Coverage

Checked against what a general-purpose kernel, a hypervisor and a firmware do. Writable with §4: boot from reset,
BIOS loader or UEFI; memory management, demand paging, copy-on-write; translation with shootdown; interrupts, NMI,
timers, IPIs; SMP start and stop; threads, extended state, async; user processes, system calls, signals; drivers
for MMIO, ports and DMA at any address, with or without an IOMMU, zero-copy included; PCIe through ECAM or ports;
ACPI tables and devicetree as data (an AML interpreter is program logic); reboot and power-off; modules loaded,
updated and unloaded at run time and generated code (genuineness is program logic); option ROMs and binary drivers as guests or emulated;
microcode updates; hardware virtualisation with stage-2 translation, virtual interrupts and nested guests (§4.11);
IOMMU spaces with PASID and interrupt remapping (§4.12); suspend and resume (§4.13); debug and performance units
(§4.14); backtraces (§4.15); rights granted to guests (§4.16); secure worlds, the monitor and firmware services
provided in Gabbro (§4.17); wide or enqueued device stores (§4.6); bit-banging and other hard timing with proved
lower and upper bounds (§4.18).

Not a construct of the language:

| Item | Where it lives |
|---|---|
| DRAM initialisation on real boards | driver logic under the reset boundary; vendor details are not public on most platforms, so the reset gate runs on emulator platforms |
| speculation mitigations, retpolines, fences | compiler work under B17 |
