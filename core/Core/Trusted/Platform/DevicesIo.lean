module

public import Core.Trusted.Instr

/-
  Device programs of the trusted base (DevicesIo); the declaration assumption is stated in `Devices`.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The DMA copy engine. Registers: `0` zero, `1` one, `2` the word index, `3` the length, `4` a test,
    `5` two, `6` the word in transit, `7` the completion flag. Handle registers: `0` descriptor (word `0` the
    length, word `1` the completion flag), `1` source, `2` destination. It serves one transfer after another:
    it waits until the driver clears the completion flag (read with acquire order), copies, and sets the flag
    (release), as a real channel takes its next descriptor. Its source and destination are the cells it was
    given at its start: a transfer between other cells takes a channel of its own, so this program does less
    than a channel that reads buffer addresses from each descriptor. -/
def dmaProgram : List Instr :=
  [ .const 0 0,
    .const 1 1,
    .const 5 2,
    .pick 0 0,
    .pick 1 1,
    .pick 2 5,
    .load 7 0 1 .afterDevice 0 1,
    .branch 7 6,
    .load 3 0 0 .afterDevice 0 1,
    .const 2 0,
    .arith .lt 4 2 3,
    .branch 4 13,
    .jump 17,
    .load 6 1 2 .rlx 0 1,
    .store 2 2 6 .rlx 0 1 none,
    .arith .add 2 2 1,
    .jump 10,
    .store 0 1 1 .beforeDevice 0 1 none,
    .jump 6 ]

/-- A serial device (16550- or PL011-like), full duplex: words `0` the byte to send, `1` the send flag, `2` the
    received byte, `3` the receive flag. It sends whenever the send flag is set, also while it waits for the
    line; it asks the line once at a time (register `14` marks a question outstanding) and stores a received
    byte only once the line has answered and the driver has cleared the receive flag (read with acquire order),
    else it drops the byte, as a real device overruns. -/
def uartProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 7 qbase, .const 8 stride, .const 14 0,
    .pick 0 0,
    .load 4 0 1 .afterDevice 0 1,
    .branch 4 25,
    .branch 14 13,
    .ask 7,
    .const 14 1,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 17,
    .jump 8,
    .const 14 0,
    .load 9 0 3 .afterDevice 0 1,
    .branch 9 23,
    .msgPayload 5 0,
    .store 0 2 5 .rlx 0 1 none,
    .store 0 3 1 .beforeDevice 0 1 none,
    .arith .add 7 7 8,
    .jump 8,
    .load 6 0 0 .rlx 0 1,
    .send 0 6 0 0 false none,
    .store 0 1 0 .beforeDevice 0 1 none,
    .jump 8 ]

/-- A network card, full duplex: word `0` of its cell the tail (frames received, written by the card), `1` the
    send request, `3` the head (frames the driver consumed, written by the driver); the receive buffer of `size`
    words is a ring. It sends whenever a request is set, also while it waits for the line; it asks the line once
    at a time (register `14`) and stores a frame at `tail mod size` only once the line delivered it and the ring
    is not full (the head read with acquire order); a frame that finds the ring full is dropped, as a real card
    drops it, and the card goes on to the next frame. -/
def nicProgram (qbase stride size : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 15 3, .const 7 qbase, .const 8 stride, .const 14 0, .const 16 0,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 1 .afterDevice 0 1,
    .branch 3 35,
    .branch 14 16,
    .ask 7,
    .const 14 1,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 20,
    .jump 11,
    .const 14 0,
    .msgPayload 5 0,
    .load 4 0 0 .rlx 0 1,
    .load 11 0 15 .afterDevice 0 1,
    .arith .sub 12 4 11,
    .const 9 size,
    .arith .lt 10 12 9,
    .branch 10 29,
    .jump 33,
    .arith .mod 12 4 9,
    .store 1 12 5 .rlx 0 1 none,
    .arith .add 4 4 1,
    .store 0 0 4 .beforeDevice 0 1 none,
    .arith .add 7 7 8,
    .jump 11,
    .load 6 2 0 .rlx 0 1,
    .send 16 6 0 0 false none,
    .arith .add 16 16 8,
    .store 0 1 0 .beforeDevice 0 1 none,
    .jump 11 ]

/-- A block device with a submission queue (NVMe-like) that completes out of order: a ring of `size` entries of
    three words (operation, block, done) at word `3s + 2` for slot `s`, after the submitted count (word `0`,
    written by the driver; word `1` is unused), in a cell of at least `3 * size + 2` words; entry `n` lies at
    slot `n mod size`. The driver writes an entry's operation (`0` a read, `2` a flush, else a write) and block, clears
    its done word (release), then raises the submitted count (release), and reuses a slot only once its done word is
    set. The device completes submitted entries in any order the environment chooses (it asks question
    `qbase + 3k·stride` which entry, as a real controller completes in any order), skips one that is done, transfers on
    the path its operation selects (a read stores the block only once the medium has answered, register `13`), asks the
    medium how the entry ended (question `qbase + (3k + 2)·stride`), and only then sets the done word (release): `1`
    when the medium answered `0`, `2` on an error. The medium is outside: it may fail any entry, and a write it
    completed may be lost until a later flush completed; that a completed flush lasts is its contract, and no row. -/
def blockProgram (qbase stride size : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 qbase, .const 8 stride, .const 15 size,
    .const 16 3, .const 17 qbase,
    .pick 0 0, .pick 1 1,
    .arith .add 7 7 8,
    .arith .add 19 7 8,
    .arith .mul 20 8 16,
    .ask 17,
    .take 0 17,
    .msgPresent 13 0,
    .branch 13 18,
    .jump 14,
    .msgPayload 4 0,
    .arith .add 17 17 20,
    .load 3 0 0 .afterDevice 0 1,
    .arith .lt 5 4 3,
    .branch 5 24,
    .jump 13,
    .arith .mod 14 4 15,
    .arith .mul 6 14 16,
    .arith .add 6 6 2,
    .arith .add 10 6 2,
    .load 18 0 10 .afterDevice 0 1,
    .branch 18 13,
    .load 9 0 6 .rlx 0 1,
    .arith .add 10 6 1,
    .load 11 0 10 .rlx 0 1,
    .branch 9 42,
    .ask 7,
    .take 0 7,
    .msgPresent 13 0,
    .branch 13 39,
    .jump 35,
    .msgPayload 12 0,
    .store 1 11 12 .rlx 0 1 none,
    .jump 46,
    .arith .eq 21 9 2,
    .branch 21 46,
    .load 12 1 11 .rlx 0 1,
    .send 7 12 0 0 false none,
    .arith .add 7 7 20,
    .ask 19,
    .take 0 19,
    .msgPresent 13 0,
    .branch 13 52,
    .jump 48,
    .msgPayload 22 0,
    .arith .add 19 19 20,
    .arith .eq 22 22 0,
    .arith .sub 22 2 22,
    .arith .add 10 6 2,
    .store 0 10 22 .beforeDevice 0 1 none,
    .jump 13 ]

end Gabbro.Core.LibAB
