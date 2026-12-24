module

public import Core.Trusted.Instr

/-
  Device programs of the trusted base (DevicesAccel); the declaration assumption is stated in `Devices`.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The barrier unit of a lane group. -/
def barrierProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2,
    .pick 0 0,
    .load 3 0 0 .afterDevice 0 1,
    .load 4 0 1 .rlx 0 1,
    .arith .eq 5 3 4,
    .branch 5 9,
    .jump 4,
    .rmw .swap 6 0 0 0 .afterDevice 0 1,
    .load 7 0 2 .rlx 0 1,
    .arith .add 7 7 1,
    .store 0 2 7 .beforeDevice 0 1 none,
    .jump 4 ]

/-- A ray-tracing core. -/
def rayTracingProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .afterDevice 0 1,
    .branch 3 9,
    .jump 6,
    .load 4 0 1 .rlx 0 1,
    .load 5 0 2 .rlx 0 1,
    .const 6 0,
    .arith .lt 7 6 4,
    .branch 7 15,
    .jump 27,
    .arith .mul 8 6 2,
    .load 9 1 8 .rlx 0 1,
    .arith .add 10 8 1,
    .load 11 1 10 .rlx 0 1,
    .arith .lt 12 5 9,
    .branch 12 25,
    .arith .lt 12 11 5,
    .branch 12 25,
    .arith .add 13 6 1,
    .jump 28,
    .arith .add 6 6 1,
    .jump 12,
    .const 13 0,
    .store 2 0 13 .rlx 0 1 none,
    .store 2 1 5 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 6 ]

/-- A texture unit. -/
def textureProgram (width : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 9 width,
    .pick 0 0, .pick 1 1,
    .load 4 0 0 .afterDevice 0 1,
    .branch 4 9,
    .jump 6,
    .load 5 0 1 .rlx 0 1,
    .arith .lt 6 5 9,
    .branch 6 13,
    .arith .sub 5 9 1,
    .load 7 1 5 .rlx 0 1,
    .store 0 2 7 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 6 ]

/-- The command processor of an accelerator: on a request it starts the number of work contexts word `1` names,
    the contexts from word `2` on, as a dispatch launches its work groups; a context starts at most once per start
    of the machine, so each dispatch names fresh contexts. A start may fail: then it starts no further one, waits
    for those it started, and reports their number in word `1`. -/
def commandProcessorProgram (dom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3,
    .pick 0 0,
    .load 4 0 0 .afterDevice 0 1,
    .branch 4 8,
    .jump 5,
    .load 5 0 1 .rlx 0 1,
    .load 6 0 2 .rlx 0 1,
    .const 7 0,
    .arith .lt 8 7 5,
    .branch 8 14,
    .jump 21,
    .arith .add 9 6 7,
    .spawn 10 9 dom,
    .branch 10 19,
    .arith .add 5 7 0,
    .jump 21,
    .arith .add 7 7 1,
    .jump 11,
    .const 7 0,
    .arith .lt 8 7 5,
    .branch 8 25,
    .jump 29,
    .arith .add 9 6 7,
    .join 9,
    .arith .add 7 7 1,
    .jump 22,
    .store 0 1 5 .rlx 0 1 none,
    .store 0 3 1 .beforeDevice 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 5 ]

/-- A matrix unit (multiply-accumulate). -/
def matrixProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3,
    .pick 0 0, .pick 1 1, .pick 2 2, .pick 3 3,
    .load 10 0 0 .afterDevice 0 1,
    .branch 10 11,
    .jump 8,
    .load 4 0 1 .rlx 0 1,
    .const 5 0,
    .arith .lt 10 5 4,
    .branch 10 16,
    .jump 42,
    .const 6 0,
    .arith .lt 10 6 4,
    .branch 10 20,
    .jump 40,
    .arith .mul 9 5 4,
    .arith .add 9 9 6,
    .load 8 3 9 .rlx 0 1,
    .const 7 0,
    .arith .lt 10 7 4,
    .branch 10 27,
    .jump 37,
    .arith .mul 11 5 4,
    .arith .add 11 11 7,
    .load 12 1 11 .rlx 0 1,
    .arith .mul 13 7 4,
    .arith .add 13 13 6,
    .load 14 2 13 .rlx 0 1,
    .arith .mul 12 12 14,
    .arith .add 8 8 12,
    .arith .add 7 7 1,
    .jump 24,
    .store 3 9 8 .rlx 0 1 none,
    .arith .add 6 6 1,
    .jump 17,
    .arith .add 5 5 1,
    .jump 13,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 8 ]

/-- The secure monitor that switches worlds. A change of domain clears every register (`switchDomain`), so after
    each switch the monitor takes its constants and handles again. It loses its handles with them, so it is kept only
    where a driver grants them again before it takes them, which no driver can time: its row is open work. It reads the
    secure world's result only after returning to the normal domain. Erasure leaves the normal world only
    results of label zero: every secret the secure domain wrote is erased before the monitor leaves it. -/
def monitorProgram (normalDom secureDom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .afterDevice 0 1,
    .branch 3 9,
    .jump 6,
    .switchDomain secureDom,
    .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 4 0 1 .rlx 0 1,
    .store 2 0 4 .rlx 0 1 none,
    .store 1 1 4 .rlx 0 1 none,
    .store 1 0 1 .beforeDevice 0 1 none,
    .load 5 1 0 .afterDevice 0 1,
    .branch 5 19,
    .erase 2,
    .switchDomain normalDom,
    .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 6 1 2 .rlx 0 1,
    .store 0 2 6 .rlx 0 1 none,
    .store 0 0 0 .beforeDevice 0 1 none,
    .jump 6 ]

/-- The entry and exit of a virtual CPU: on a request (word `0` set to one) it starts the guest context the driver names
    (word `2`), waits for an exit request (word `3` nonzero, set by a preemption timer or an external interrupt, read
    with acquire order), clears it, forces the guest out (`preempt`: the guest ends between two of its instructions,
    whatever it runs, and its handles pass to this unit), waits for the exit to complete, grants every handle it took
    back to the driver's context (word `1`), so no cell of the guest is parked in a unit that never ends, and reports
    the exit (word `0` set to three; to four when the guest did not start). A guest that ended by itself is forced out
    as well, which changes nothing. A context starts at most once per start of the machine, so each entry starts a fresh
    context the driver names, which resumes from the guest state saved in memory, as an entry loads the guest state a
    hypervisor saved. The unit holds one handle of its own, its descriptor (index `0`): the row of the unit is kept only
    by a driver that gives it nothing else, as a hypervisor programs a VMCS and nothing more, and with a second cell the
    unit would hand that one to the driver and keep the last of the guest's. -/
def vcpuProgram (dom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3,
    .pick 0 0,
    .load 4 0 0 .afterDevice 0 1,
    .arith .eq 5 4 1,
    .branch 5 9,
    .jump 5,
    .load 6 0 2 .rlx 0 1,
    .store 0 0 2 .beforeDevice 0 1 none,
    .spawn 12 6 dom,
    .branch 12 16,
    .const 12 4,
    .store 0 0 12 .beforeDevice 0 1 none,
    .jump 5,
    .load 7 0 3 .afterDevice 0 1,
    .branch 7 19,
    .jump 16,
    .store 0 3 0 .beforeDevice 0 1 none,
    .arith .add 8 6 0,
    .preempt 6,
    .join 8,
    .load 10 0 1 .rlx 0 1,
    .arith .lt 11 0 6,
    .branch 11 27,
    .jump 31,
    .pick 9 1,
    .grant 9 10 none,
    .arith .sub 6 6 1,
    .jump 24,
    .store 0 0 3 .beforeDevice 0 1 none,
    .jump 5 ]

end Gabbro.Core.LibAB
