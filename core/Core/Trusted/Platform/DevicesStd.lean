module

public import Core.Trusted.Instr

/-
  Device programs of the trusted base for standard device classes that need a program of their own: a
  real-time clock, a watchdog and a display that scans out a frame buffer. The other standard classes run
  the program of the class they share their protocol with (`Device.program`).
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A real-time clock: it keeps the current time in word `0` of its cell. Registers: `0` zero, `1` one,
    `2` the time. Handle register `0`: the time cell. -/
def rtcProgram : List Instr :=
  [ .const 0 0,
    .const 1 1,
    .pick 0 0,
    .clock 2,
    .store 0 0 2 .beforeDevice 0 1 none,
    .jump 3 ]

/-- A watchdog with period `period`: within each period the program must set word `0` of its cell (the
    kick); if a period ends without a kick, the watchdog tells the host, which may restart the machine. It
    takes the kick atomically (`swap` with zero), so no kick the driver makes is lost.
    Registers: `0` zero, `1` one, `2` the kick, `3` the start of the period, `4` now, `5` elapsed, `6` a
    test, `7` the period. Handle register `0`: the control cell. -/
def watchdogProgram (period : Nat) : List Instr :=
  [ .const 0 0,
    .const 1 1,
    .const 7 period,
    .pick 0 0,
    .clock 3,
    .clock 4,
    .arith .sub 5 4 3,
    .arith .lt 6 5 7,
    .branch 6 5,
    .rmw .swap 2 0 0 0 .afterDevice 0 1,
    .branch 2 4,
    .send 0 1 0 0 false none,
    .jump 4 ]

/-- A display that scans out a frame buffer of `size` words again and again: it sends word `i` of the
    buffer, normal memory, to the screen as message `i`. Registers: `0` zero, `1` one, `2` the index, `4` a test, `5`
    the word, `7` the size. Handle register `0`: the frame buffer. -/
def scanoutProgram (size : Nat) : List Instr :=
  [ .const 0 0,
    .const 1 1,
    .const 7 size,
    .pick 0 0,
    .const 2 0,
    .arith .lt 4 2 7,
    .branch 4 8,
    .jump 4,
    .load 5 0 2 .acq 0 1,
    .send 2 5 0 0 false none,
    .arith .add 2 2 1,
    .jump 5 ]

end Gabbro.Core.LibAB
