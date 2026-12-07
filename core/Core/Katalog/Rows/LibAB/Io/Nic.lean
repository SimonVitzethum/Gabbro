module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesIo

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

/-- A network card as code; every context running it starts at its first instruction. -/
def nicCode (qbase stride size : Nat) : Code := Code.ofList (nicProgram qbase stride size) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem nicProgram_profile (qbase stride size : Nat) :
    (nicProgram qbase stride size).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem nicCode_profile (qbase stride size : Nat) {a : Nat} {i : Instr} (h : (nicCode qbase stride size).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true :=
  ofList_all (nicProgram_profile qbase stride size) h

end Gabbro.Core.LibAB
