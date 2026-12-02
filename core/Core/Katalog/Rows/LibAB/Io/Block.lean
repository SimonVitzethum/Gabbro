module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A block device with a submission queue (NVMe-like), as code. The device holds two handles: the queue cell (word 0 the number of submitted entries, word 1 the number
  of completed ones, then two words per entry: the operation, `0` read and `1` write, and the data slot)
  and the data cell. For every submitted entry it reads the block from the outside store into the slot,
  or writes the slot to the outside store, and publishes the completion count with release order. Every
  transfer uses a fresh number of the progression `qbase + n * stride`. Blocks read are outside values.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A block device with a submission queue (NVMe-like). -/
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
    .branch 9 23,
    .ask 7,
    .take 0 7,
    .msgPayload 12 0,
    .store 1 11 12 .na 0 1 none,
    .jump 25,
    .load 12 1 11 .na 0 1,
    .send 7 12 0 0 false none,
    .arith .add 7 7 8,
    .arith .add 4 4 1,
    .store 0 1 4 .rel 0 1 none,
    .jump 7 ]

/-- A block device with a submission queue (NVMe-like) as code; every context running it starts at its first instruction. -/
def blockCode (qbase stride : Nat) : Code := Code.ofList (blockProgram qbase stride) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem blockProgram_profile (qbase stride : Nat) :
    (blockProgram qbase stride).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem blockCode_profile (qbase stride : Nat) {a : Nat} {i : Instr} (h : (blockCode qbase stride).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (blockProgram_profile qbase stride) h

end Gabbro.Core.LibAB
