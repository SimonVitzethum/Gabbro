module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesIo

/-
  libAB: A block device with a submission queue (NVMe-like), as code. The device holds two handles: the queue cell (word 0 the number of submitted entries, word 1 the number
  of completed ones, then a ring of `size` entries of two words: the operation, `0` read and `1` write, and the
  data slot; entry `n` at slot `n mod size`) and the data cell. For every submitted entry it reads the block from the outside store into the slot,
  or writes the slot to the outside store, and publishes the completion count with release order. Every
  transfer uses a fresh number of the progression `qbase + n * stride`. Blocks read are outside values.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A block device with a submission queue (NVMe-like) as code; every context running it starts at its first instruction. -/
def blockCode (qbase stride size : Nat) : Code := Code.ofList (blockProgram qbase stride size) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem blockProgram_profile (qbase stride size : Nat) :
    (blockProgram qbase stride size).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem blockCode_profile (qbase stride size : Nat) {a : Nat} {i : Instr}
    (h : (blockCode qbase stride size).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (blockProgram_profile qbase stride size) h

end Gabbro.Core.LibAB
