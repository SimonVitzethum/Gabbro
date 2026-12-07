module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesIo

/-
  libAB: A network card, as code. The card holds three handles: a control cell (word 0 the tail, the number of
  received words, written by the card; word 1 the send request; word 3 the head, the number of words the
  driver consumed, written by the driver), a receive ring of `size` words and a send buffer. It is full duplex:
  whenever a send is requested it sends word 0 of the send buffer and clears the request, also while it waits
  for the network; it keeps one question to the network outstanding (a fresh question number of the
  progression `qbase + n * stride`), and once the word is there it writes it into the ring at the tail modulo
  the size, unless the ring is full (tail minus head reaches the size; then it drops the word), and publishes
  the new tail with release order. Received words are outside values.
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
