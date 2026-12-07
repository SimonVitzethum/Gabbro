module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesIo

/-
  libAB: A block device with a submission queue (NVMe-like) that completes out of order, as code. The device
  holds two handles: the queue cell (word 0 the number of submitted entries, word 1 unused, then a ring of
  `size` entries of three words at word `3s + 2` for slot `s`: the operation, `0` read and `1` write, the block,
  and the done word; a cell of at least `3 * size + 2` words) and the data cell. It completes submitted entries
  in the order the environment chooses, reads the block from the outside store or writes it there, and sets the
  entry's done word with release order. Its questions are the progressions `qbase + 2k * stride` (which entry)
  and `qbase + (2k + 1) * stride` (the medium). Blocks read are outside values.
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
