module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesAccel

/-
  libAB: A texture unit, as code. Handles: 0 the job cell (word 0 the doorbell, word 1 the coordinate, word 2 the result), 1 the texture of
  `width` texels. On a doorbell the unit clamps the coordinate to the texture, reads the texel, writes the
  result and clears the doorbell. Clamping keeps every read inside the texture.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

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
