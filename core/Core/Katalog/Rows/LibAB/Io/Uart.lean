module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesIo

/-
  libAB: A serial device (16550- or PL011-like), as code. The device holds one handle, its register cell:
  word 0 the byte to send, word 1 the send flag (the driver sets it to one after writing word 0), word 2 the
  received byte, word 3 the receive flag (the device sets it, the driver clears it after reading word 2). It
  is full duplex: whenever the send flag is set it sends the byte and clears the flag, also while it waits for
  the line; it keeps one question to the line outstanding, and once the answer is there it stores the byte
  into word 2 and sets word 3 if the driver cleared word 3, else drops the byte (an overrun). Every question
  gets a fresh number from the progression `qbase + n * stride`, so devices with different `qbase` below a
  common `stride` never ask the same question. A received byte is an outside value: the driver checks it
  before use.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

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
