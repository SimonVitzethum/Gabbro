# Low-level forms: what the model and the compiler owe

The syntax of kernels, drivers, guests and accelerators is defined in [SYNTAX.md](SYNTAX.md), sections 16 to 20, with
platforms and portability in section 21. This document holds what that definition does
not contain: the neutral state behind the forms, the theorem or protocol each form owes, the hardware facts they rest
on, and the order in which they are built and tested. Section numbers are referred to by other documents and by the
inventory in `core/`.

## 1. The rule

1. Every machine-level concept is a form with a rule in the model over the neutral state of section 3. Forms name
   concepts, not instructions.
2. The machine IR and the target tables belong to the compiler. One generic theorem per form covers every program.
3. What is specific to a platform is data of the platform description. The kernel is the same source on x86-64,
   AArch64 and RISC-V 64; that its difference is zero lines is measured (PLAN-COMPILER-READY.md §4, N4).
4. A register that a form manages cannot be declared. Another register needs a modelled effect; a hardware contract
   does not replace a missing rule.
5. Execution may begin at the reset vector, in any state the hardware has.

## 2. Authority

Authority over memory, devices and code is a value. The checker tracks it as a typestate of each point of the code; a
number only selects inside a held value.

## 3. The neutral state

Per processor: width, privilege, translation and active space, interrupt mask and priority, vectors, base of the
per-processor data, extended registers, identity, whether it is parked, started or stopped. Global: physical memory
with owner and generation, translation tables, device registers with their history, live firmware services. Every
intermediate step that another party can observe stays visible in the model. What an architecture leaves undefined
stays free.

## 4. Obligations by form

### 4.1 Execution states and transfers

A change of state has a proved protocol per target: an invariant over every intermediate architectural state. The
executing code stays mapped in each translation regime on the way; tables and stack are owned and unchanged by
others; arguments fit the target state. Maskable interrupts are off; an unmaskable event in between reaches a defined
handler or a named terminal outcome.

### 4.2 Memory authority

Regions come from the contract of the arrival state. Physical addresses have the physical width in every operand
width. The device space of a handoff is everything the contract does not assign to memory.

### 4.3 Translation

After an invalidation no processor translates the range by an entry of an earlier generation. A processor that may
activate the space later synchronises first. Concurrent changes of one range are serialised. The reuse of tags
follows the same protocol. Two virtual names of one frame have one physical identity.

### 4.4 Interrupts and exceptions

One theorem per kind of frame: exact saving and restoring, hidden stack traffic included. Delivery of unmaskable
events follows the manual with its blocking rules; a processor shutdown is a named terminal outcome. Boundary code is
emitted exactly at entries that foreign code reaches.

### 4.5 Processors and threads

The starting processor publishes stack, space and arguments; ownership moves at the acknowledgement of the new one. A
failed start returns them. The extended state is saved by the components that are enabled; a thread moves only
between processors with compatible components.

### 4.6 Devices

- The value of every answer is free. No theorem rests on a device keeping its protocol, and progress rests on no
  action of a device (PERFECT-MODEL §8.6 item 2).
- A device reaches memory only through lent or shared pages. The return needs one of: the revoke, invalidate and
  drain protocol of 4.12; transfers off and a flushing read; the completion the catalogue row declares. Without it
  the pages stay in quarantine, which needs no assumption.
- Without a translation unit the device is identified and confined by its row, or refused.
- Transfers still running at a handoff are excluded by its contract, or by blocking every group before memory is
  used.
- An access to a device that can fault synchronously has an `else`; asynchronous reports arrive as exceptions.
- A store of 16 to 64 bytes is indivisible, or refused; it is never split.

### 4.7 User programs

The isolation theorem protects everything the kernel holds against everything a user program may do. Nothing is
claimed about the program. A copy that faults reports the number of bytes copied.

### 4.8 Firmware services

A service is a party with a catalogue row. A service value comes only from the arrival state and is consumed where
the firmware ends it. Firmware that stays resident has a row with its asynchronous entries, its memory and its time.

### 4.9 Images, loaded code, re-randomisation

- The layout of an image and the statement about its loader are proved from its declaration.
- Publishing code: every writable alias is revoked first, by processors and devices; then the target's protocol for
  data and instruction caches runs on every processor that may execute the code.
- **Linking.** A program accepted against an interface, together with genuine modules accepted against it and loaded,
  replaced and unloaded in any order, is an accepted program. `Genuine` is established by the program.
- Replacement takes effect in one step after a grace period; the state migration ensures the invariants of the new
  module.
- The program's own code can be rearranged at run time from the relocation table of its image: a new arrangement is
  published, every thread changes at its next safe point, the old one is revoked after a grace period. Code addresses
  are found from the compiler's maps, since no integer is one.
- Microcode is accepted by revision; each revision has a row.
- Images for accelerators are built per family; retirement waits for every ticket before the mapping ends.

### 4.10 Selection at compile time

Every branch is checked under its condition; no configuration that is not built can hide an error.

### 4.11 Virtual processors

Accesses to state of the host always leave the guest and cannot be excluded from the traps. The isolation theorem
names what a guest changes: its registers, its pages with their rights, the devices assigned to it, and the control
state the hardware writes. Invalidation of a guest's translation follows the complete protocol of each kind of
hardware, on every processor that may run the guest.

### 4.12 Translation for devices

The unit of attachment is the group of devices that the hardware cannot tell apart. Before attachment a group is
blocked. Theorem: a request of an attached group reaches only what is mapped in its space, with its rights. The
return of pages: the driver stops new requests, the mapping is revoked, caches are invalidated with completion,
requests under way are drained; a time-out leads to quarantine. Caches inside devices are used only for trusted
devices.

### 4.13 Suspend and resume

Every other processor is parked and every transfer ended. Memory survives; a generation advances. Devices state in
the platform description whether they retain their state; otherwise the driver initialises them again before use.

### 4.14 Debugging and counters

Counters and watchpoints belong to a thread or a processor and are part of its saved state.

### 4.15 Backtraces

The walker reads only the current stack and ends on it, in every handler.

### 4.16 Rights of guests

A device goes to a guest only with its group. Mandatory isolation controls are never passed through.

### 4.17 Worlds and the monitor

Protection by the processor covers only its own accesses; transfers of devices need a controller of the platform. A
return to a world restores its saved context after a checked change. Firmware written in Gabbro proves its services;
callers then need no assumption about them.

### 4.18 Hard timing

Lower bounds rest on the rate of the clock. Upper bounds are computed from the emitted code and the duration rows of
the target and its device registers. An event that cannot be held off is counted with its declared time or detected
at the end.

### 4.19 Inventory

The constructs and their counts, by the rows of PLAN-COMPILER-READY.md §1, which gives their steps. Each needs a rule of
the model, a rule of the checker, a satisfiability lemma and its case of `lower_correct`.

| Row | Area | Count |
|---|---|---|
| L1 | selection and views of raw memory | 6 |
| L2 | device windows, access shapes, lending, shared memory | 8 |
| L4 | states, transfers, idle, capabilities, suspend, microcode | 12 |
| L5 | frames, data per processor, thread switch, backtrace | 8 |
| L6 | address spaces | 6 |
| L7 | exceptions, masks, timers, debugging | 13 |
| L8 | user programs, copies, rights | 8 |
| L9 | processor start | 1 |
| L12 | firmware services | 4 |
| L13 | images, modules, re-randomisation | 7 |
| L14 | configurations | 4 |
| L15 | virtual processors | 9 |
| L16 | translation for devices | 4 |
| L17 | worlds | 6 |
| L18 | timing | 3 |
| L19 | accelerators | 16 |
| sum | | 115 |

### 4.20 Accelerators

Every guarantee of the goal holds for kernels: lanes are contexts of A and B. What the model gains:

- **Rows per accelerator** as arguments of the existing kinds: for kinds 2, 5, 14, 3 and 7 argument 0 is the
  processor and argument `a >= 1` accelerator `a`, with fields of `Hw` as functions of the accelerator.
- **`AcceleratorRow`** carries timing, flush unit, fault envelope, the units it promises exact, and the bound of
  indirect counts of the command processor.
- **One libAB program per unit** with the exact meaning: coverage, interpolation, filtering, format conversion,
  blending, depth, transcendental functions, command processor with `min(count, limit)`; each proved equal to the
  ordinary code for the same operation.
- **Scoped atomics:** a scoped memory-model row and B's synchronisation relation with the scope.
- **Legs over lanes:** isolation in time with the accelerator's flush unit, erasure of registers and group memory at
  the end of a lane or group, masked faults under its envelope.
- **Non-vacuity:** a satisfiability lemma per row, an accepted kernel per unit, and the same kernel refused without
  the row.

Flow: a branch, index or texture coordinate that depends on a secret needs the timing row of the family. A program
declared deterministic admits an atomic only if its final value does not depend on the order. Persistent memory is
not reachable from kernels. Families with a documented instruction set are compiled to bytes; others have the
vendor's compiler as a named outside step on which no guarantee rests.

#### 4.20.1 Graphics

One lane per vertex, pixel or grid element. The primitive indices lie below the vertex count, counts below the
declared maximum. A count that a kernel wrote is cut by the command processor. Early depth tests do not change the
meaning.

#### 4.20a Speed cells

Asynchronous copies and matrix operations have linear tokens. A grid-wide barrier that cannot be satisfied
synchronises nothing on its `else`. The `f4` format has no constructor in the catalogue yet.

### 4.21 Isolation in time

Every shared part of the hardware that the rows name is divided or cleared at each switch. A switch takes a fixed
time and defers interrupts of the other domain. Hardware threads of one core run one domain at a time. The cost falls
only on domains declared isolated.

### 4.22 Disturbance of memory

A memory row names a defence: counting of activations in the memory with a stated threshold, error correction with
reported errors and a stated bound, or guard rows with the address mapping and the blast radius. Memory without one
has no selectable row.

## 5. Trust boundary

Below the model: the rows of instructions, the translation unit, delivery of interrupts, the virtualisation unit, the
translation unit for devices with interconnect, the secure unit of the platform, the reset state and the reading of
the memory model. Where an address came from is never an assumption.

| What can go wrong in a driver | What carries safety | Assumption left |
|---|---|---|
| a wrong address is computed | selection inside held authority | none |
| a device answers wrongly or vanishes | plain types, checks, deadlines | none |
| a device writes memory | the translation of its group | that unit |
| the same without such a unit | confinement by the device's row | the row |
| a device never completes | quarantine | none |
| a module is loaded | the linking theorem | the bytes are genuine, established by the program |
| foreign code runs | user program or guest | none |

## 6. What a platform supplies

| Kind | x86-64 | AArch64 | RISC-V 64 |
|---|---|---|---|
| arrival | reset and loader in 16 bits, firmware in 64 bits, further processor in 16 bits | reset in EL3 or EL2, firmware, further processor by service | reset in M, firmware in S, further processor by service |
| services | firmware tables and calls | power service, firmware | supervisor services, firmware |
| interrupts, timer | local and shared controller, deadline | split controller, generic timer | platform-level or message controller, supervisor timer |
| pages, discovery | 4 KiB, configuration tables | 4, 16 or 64 KiB, device tree or tables | 4 KiB, device tree |
| guests, device translation | two kinds each | hypervisor level, one kind | hypervisor extension, one kind |
| monitor | system management state | secure monitor | machine mode |

## 7. Order and validation

The order is that of PERFECT-MODEL §8: what changes the state of the machine enters in M₀.0c, the forms in group 4 of
M₀.1, accelerators in group 5. With group 4 goes the theorem that no path reaches privileged state without a form.
Validation runs for each form a program that uses it and one that must be refused: start from reset and firmware,
translation with invalidation, interrupts, a second processor, copies from user memory, a transfer with and without a
translation unit, quarantine after a time-out, a module loaded, replaced and unloaded, a guest from its own reset,
suspend with a new start of the devices, a world switch.

## 8. Limits

Initialising main memory on real boards is driver logic under the reset boundary; its details are mostly not public.
Everything else named here is a form.
