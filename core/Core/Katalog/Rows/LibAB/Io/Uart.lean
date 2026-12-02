module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A serial device (16550- or PL011-like), as code. The device holds one handle, its register cell: word 0 the byte to send, word 1 the send flag (the
  driver sets it to one after writing word 0), word 2 the received byte, word 3 the receive flag. While
  the send flag is set the device sends the byte to the outside line and clears the flag; otherwise it
  asks the outside line for the next byte, writes it to word 2 and sets word 3. Every question gets a
  fresh number from the progression `qbase + n * stride`, so devices with different `qbase` below a
  common `stride` never ask the same question. A received byte is an outside value: the driver checks it
  before use.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A serial device (16550- or PL011-like). -/
def uartProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 7 qbase, .const 8 stride,
    .pick 0 0,
    .load 4 0 1 .acq 0 1,
    .branch 4 16,
    .ask 7,
    .take 0 7,
    .msgPayload 5 0,
    .store 0 2 5 .na 0 1 none,
    .store 0 3 1 .rel 0 1 none,
    .arith .add 7 7 8,
    .jump 7,
    .load 6 0 0 .na 0 1,
    .send 0 6 0 0 false none,
    .store 0 1 0 .rel 0 1 none,
    .jump 7 ]

/-- A serial device (16550- or PL011-like) as code; every context running it starts at its first instruction. -/
def uartCode (qbase stride : Nat) : Code := Code.ofList (uartProgram qbase stride) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 1
    handle registers. -/
theorem uartProgram_profile (qbase stride : Nat) :
    (uartProgram qbase stride).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 1 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem uartCode_profile (qbase stride : Nat) {a : Nat} {i : Instr} (h : (uartCode qbase stride).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 1 i) = true :=
  ofList_all (uartProgram_profile qbase stride) h

end Gabbro.Core.LibAB
