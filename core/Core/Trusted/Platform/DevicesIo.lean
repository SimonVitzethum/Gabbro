module

public import Core.Trusted.Instr

/-
  Device programs of the trusted base (DevicesIo). A device is a program of the shared instruction set that runs as
  a context of its own; declaring a device in the program text (`declare device`) is the named assumption that
  the real device acts like its program here. The properties of each device are theorems in libAB.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The DMA copy engine. Registers: `0` zero, `1` one, `2` the word index, `3` the length, `4` a test,
    `5` two, `6` the word in transit. Handle registers: `0` descriptor, `1` source, `2` destination. -/
def dmaProgram : List Instr :=
  [ .const 0 0,
    .const 1 1,
    .const 5 2,
    .pick 0 0,
    .pick 1 1,
    .pick 2 5,
    .load 3 0 0 .acq 0 1,
    .const 2 0,
    .arith .lt 4 2 3,
    .branch 4 11,
    .jump 15,
    .load 6 1 2 .na 0 1,
    .store 2 2 6 .na 0 1 none,
    .arith .add 2 2 1,
    .jump 8,
    .store 0 1 1 .rel 0 1 none,
    .stop ]

/-- A serial device (16550- or PL011-like). A received byte is stored only once the line has answered: the
    device waits for the answer to its question (register `13` tests that one is present). -/
def uartProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 7 qbase, .const 8 stride,
    .pick 0 0,
    .load 4 0 1 .acq 0 1,
    .branch 4 19,
    .ask 7,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 14,
    .jump 10,
    .msgPayload 5 0,
    .store 0 2 5 .na 0 1 none,
    .store 0 3 1 .rel 0 1 none,
    .arith .add 7 7 8,
    .jump 7,
    .load 6 0 0 .na 0 1,
    .send 0 6 0 0 false none,
    .store 0 1 0 .rel 0 1 none,
    .jump 7 ]

/-- A network card. It takes a frame only once the line has delivered one (register `13` tests that an answer
    is present); a frame that finds its receive buffer of `size` words full is dropped, as a real card drops
    it, and the card goes on to the next frame. -/
def nicProgram (qbase stride size : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 qbase, .const 8 stride,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 1 .acq 0 1,
    .branch 3 26,
    .ask 7,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 15,
    .jump 11,
    .msgPayload 5 0,
    .load 4 0 0 .na 0 1,
    .const 9 size,
    .arith .lt 10 4 9,
    .branch 10 21,
    .jump 24,
    .store 1 4 5 .na 0 1 none,
    .arith .add 4 4 1,
    .store 0 0 4 .rel 0 1 none,
    .arith .add 7 7 8,
    .jump 8,
    .load 6 2 0 .na 0 1,
    .send 7 6 0 0 false none,
    .arith .add 7 7 8,
    .store 0 1 0 .rel 0 1 none,
    .jump 8 ]

/-- A block device with a submission queue (NVMe-like). A read stores a block only once the medium has
    answered (register `13` tests that an answer is present). -/
def blockProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 qbase, .const 8 stride,
    .pick 0 0, .pick 1 1,
    .load 3 0 0 .acq 0 1,
    .load 4 0 1 .na 0 1,
    .arith .lt 5 4 3,
    .branch 5 12,
    .jump 7,
    .arith .mul 6 4 2,
    .arith .add 6 6 2,
    .load 9 0 6 .na 0 1,
    .arith .add 10 6 1,
    .load 11 0 10 .na 0 1,
    .branch 9 26,
    .ask 7,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 23,
    .jump 19,
    .msgPayload 12 0,
    .store 1 11 12 .na 0 1 none,
    .jump 28,
    .load 12 1 11 .na 0 1,
    .send 7 12 0 0 false none,
    .arith .add 7 7 8,
    .arith .add 4 4 1,
    .store 0 1 4 .rel 0 1 none,
    .jump 7 ]

end Gabbro.Core.LibAB
