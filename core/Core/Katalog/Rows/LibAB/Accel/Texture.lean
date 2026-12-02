module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A texture unit, as code. Handles: 0 the job cell (word 0 the doorbell, word 1 the coordinate, word 2 the result), 1 the texture of
  `width` texels. On a doorbell the unit clamps the coordinate to the texture, reads the texel, writes the
  result and clears the doorbell. Clamping keeps every read inside the texture.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A texture unit. -/
def textureProgram (width : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 9 width,
    .pick 0 0, .pick 1 1,
    .load 4 0 0 .acq 0 1,
    .branch 4 9,
    .jump 6,
    .load 5 0 1 .na 0 1,
    .arith .lt 6 5 9,
    .branch 6 13,
    .arith .sub 5 9 1,
    .load 7 1 5 .na 0 1,
    .store 0 2 7 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 6 ]

/-- A texture unit as code; every context running it starts at its first instruction. -/
def textureCode (width : Nat) : Code := Code.ofList (textureProgram width) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem textureProgram_profile (width : Nat) :
    (textureProgram width).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem textureCode_profile (width : Nat) {a : Nat} {i : Instr} (h : (textureCode width).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (textureProgram_profile width) h

end Gabbro.Core.LibAB
