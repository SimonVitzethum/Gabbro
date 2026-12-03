module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesAccel

/-
  libAB: The barrier unit of a lane group, as code. Handle 0 is the barrier cell: word 0 the number of lanes that arrived (lanes add themselves with an
  atomic access), word 1 the group size, word 2 the generation. When all lanes arrived the unit resets the
  count atomically and advances the generation with release order; a waiting lane proceeds when it reads
  the new generation.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The barrier unit of a lane group as code; every context running it starts at its first instruction. -/
def barrierCode : Code := Code.ofList (barrierProgram) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 1
    handle registers. -/
theorem barrierProgram_profile :
    (barrierProgram).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 1 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem barrierCode_profile {a : Nat} {i : Instr} (h : (barrierCode).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 1 i) = true :=
  ofList_all (barrierProgram_profile) h

end Gabbro.Core.LibAB
