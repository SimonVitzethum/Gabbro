module

public import Core.Trusted.Instr

/-
  Device programs of the trusted base (DevicesSoc). A device is a program of the shared instruction set that runs as
  a context of its own; declaring a device in the program text (`declare device`) is the named assumption that
  the real device acts like its program here. The properties of each device are theorems in libAB.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A measurement and attestation unit (TPM-like). A quote is the keyed hash, under the attestation key, of
    the hash of the measurement register and the caller's nonce (word `3`), as a TPM quote signs the register
    together with the caller's qualifying data: the quote names the nonce it answers and the key never leaves
    the unit; that an old quote cannot pass for a new one is the hardware's keyed hash being unforgeable
    (`Hw.mac`, a named assumption of the rows that select it). -/
def tpmProgram (purpose : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 5 4,
    .pick 0 0, .pick 1 1,
    .load 6 0 0 .acq 0 1,
    .branch 6 10,
    .jump 7,
    .arith .eq 7 6 1,
    .branch 7 19,
    .load 8 0 2 .na 0 1,
    .load 9 0 3 .na 0 1,
    .hash 8 8 9,
    .mac 8 1 8 purpose,
    .store 0 5 8 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 7,
    .load 8 0 2 .na 0 1,
    .load 9 0 1 .na 0 1,
    .hash 8 8 9,
    .store 0 2 8 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 7 ]

/-- A memory scrubber (ECC). -/
def eccScrubberProgram (size : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 9 size,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .const 3 0,
    .arith .lt 4 3 9,
    .branch 4 10,
    .jump 6,
    .load 5 0 3 .rlx 0 1,
    .load 6 1 3 .rlx 0 1,
    .arith .eq 7 5 6,
    .branch 7 19,
    .store 2 1 3 .na 0 1 none,
    .load 8 2 0 .na 0 1,
    .arith .add 8 8 1,
    .store 2 0 8 .rel 0 1 none,
    .jump 19,
    .arith .add 3 3 1,
    .jump 7 ]

/-- The translation engine of the IOMMU and the MMU. -/
def translationProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 4 4,
    .pick 0 0, .pick 1 1, .pick 2 2, .pick 4 3,
    .load 6 0 0 .acq 0 1,
    .branch 6 12,
    .jump 9,
    .load 10 0 3 .na 0 1,
    .arith .eq 13 10 2,
    .branch 13 41,
    .load 7 0 1 .na 0 1,
    .arith .add 14 7 1,
    .load 15 4 0 .na 0 1,
    .arith .eq 13 15 14,
    .branch 13 23,
    .load 8 1 7 .na 0 1,
    .store 4 0 14 .na 0 1 none,
    .store 4 1 8 .na 0 1 none,
    .load 8 4 1 .na 0 1,
    .branch 8 31,
    .store 2 1 7 .na 0 1 none,
    .load 12 2 0 .na 0 1,
    .arith .add 12 12 1,
    .store 2 0 12 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 9,
    .pick 3 8,
    .load 9 0 2 .na 0 1,
    .branch 10 37,
    .load 11 3 9 .na 0 1,
    .store 0 4 11 .na 0 1 none,
    .jump 39,
    .load 11 0 4 .na 0 1,
    .store 3 9 11 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 9,
    .store 4 0 0 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 9 ]

/-- A flush unit for shared timing state (time protection). -/
def timingFlushProgram (point : Nat) : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .acq 0 1,
    .branch 2 7,
    .jump 4,
    .erase 1,
    .mark point,
    .store 0 0 0 .rel 0 1 none,
    .jump 4 ]

/-- An interrupt controller. -/
def interruptControllerProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1,
    .load 3 0 0 .acq 0 1,
    .load 4 0 1 .na 0 1,
    .arith .land 5 3 4,
    .branch 5 10,
    .jump 5,
    .arith .sub 6 3 5,
    .store 0 0 6 .rel 0 1 none,
    .store 1 0 5 .na 0 1 none,
    .store 1 1 1 .rel 0 1 none,
    .jump 5 ]

/-- A performance counter. -/
def perfCounterProgram (bit : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 bit,
    .pick 0 0, .pick 1 1,
    .load 3 0 0 .acq 0 1,
    .branch 3 9,
    .jump 6,
    .clock 4,
    .store 0 1 4 .na 0 1 none,
    .load 5 0 2 .na 0 1,
    .arith .lt 6 4 5,
    .branch 6 6,
    .load 8 1 0 .na 0 1,
    .arith .lor 8 8 7,
    .store 1 0 8 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 6 ]

/-- A microcode update unit. -/
def microcodeProgram (purpose : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .acq 0 1,
    .branch 3 9,
    .jump 6,
    .crypto 2 none purpose none,
    .load 4 1 0 .na 0 1,
    .store 0 1 4 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 6 ]

/-- A persistence unit. -/
def persistenceProgram : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .acq 0 1,
    .branch 2 7,
    .jump 4,
    .persist 1,
    .store 0 0 0 .rel 0 1 none,
    .jump 4 ]

/-- A random source. It publishes a value only once the source has answered (register `13` tests that an
    answer is present), never a value the line has not given. -/
def rngProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 7 qbase, .const 8 stride,
    .pick 0 0,
    .load 2 0 1 .acq 0 1,
    .branch 2 5,
    .ask 7,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 12,
    .jump 8,
    .msgPayload 3 0,
    .store 0 0 3 .na 0 1 none,
    .store 0 1 1 .rel 0 1 none,
    .arith .add 7 7 8,
    .jump 5 ]

/-- A timer. -/
def timerProgram (bit : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 7 bit,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .acq 0 1,
    .branch 2 8,
    .jump 5,
    .clock 3,
    .arith .lt 4 3 2,
    .branch 4 5,
    .load 5 1 0 .na 0 1,
    .arith .lor 5 5 7,
    .store 1 0 5 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 5 ]

/-- A power controller that starts cores (PSCI-like). -/
def powerProgram (dom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0,
    .load 2 0 0 .acq 0 1,
    .branch 2 6,
    .jump 3,
    .load 3 0 1 .na 0 1,
    .spawn 3 dom,
    .store 0 0 0 .rel 0 1 none,
    .jump 3 ]

/-- A debug watchpoint unit. -/
def watchProgram (bit : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 bit,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .acq 0 1,
    .branch 3 10,
    .jump 7,
    .load 4 0 1 .na 0 1,
    .load 5 1 4 .rlx 0 1,
    .load 6 0 2 .na 0 1,
    .arith .eq 8 5 6,
    .branch 8 7,
    .store 0 2 5 .na 0 1 none,
    .load 9 2 0 .na 0 1,
    .arith .lor 9 9 7,
    .store 2 0 9 .rel 0 1 none,
    .jump 7 ]

end Gabbro.Core.LibAB
