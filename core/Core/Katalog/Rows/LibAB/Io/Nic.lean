module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A network card, as code. The card holds three handles: a control cell (word 0 the number of received words, word 1 the send
  request), a receive buffer and a send buffer. While a send is requested it sends word 0 of the send
  buffer to the network and clears the request; otherwise it asks the network for the next word (a fresh
  question number of the progression `qbase + n * stride`), writes the answer into the receive buffer at
  the current count and publishes the new count with release order. Received words are outside values.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A network card. -/
def nicProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 qbase, .const 8 stride,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 1 .acq 0 1,
    .branch 3 19,
    .ask 7,
    .take 0 7,
    .msgPayload 5 0,
    .load 4 0 0 .na 0 1,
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

/-- A network card as code; every context running it starts at its first instruction. -/
def nicCode (qbase stride : Nat) : Code := Code.ofList (nicProgram qbase stride) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem nicProgram_profile (qbase stride : Nat) :
    (nicProgram qbase stride).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem nicCode_profile (qbase stride : Nat) {a : Nat} {i : Instr} (h : (nicCode qbase stride).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true :=
  ofList_all (nicProgram_profile qbase stride) h

end Gabbro.Core.LibAB
