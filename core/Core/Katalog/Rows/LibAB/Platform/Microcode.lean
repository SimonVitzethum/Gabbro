module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A microcode update unit, as code. Handles: 0 the request cell (word 0 the request, word 1 the
  installed version), 1 the image (word 0 the image). On a request the unit computes the hardware's hash of
  the image and installs the image only when the hash equals the digest its row fixes (a public value fused
  into the processor); it clears the request either way.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A microcode update unit as code; every context running it starts at its first instruction. -/
def microcodeCode (digest : Nat) : Code := Code.ofList (microcodeProgram digest) fun _ => 0

/-- Every instruction of the program keeps authority and uses only its first 2 handle registers. -/
theorem microcodeProgram_profile (digest : Nat) :
    (microcodeProgram digest).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem microcodeCode_profile (digest : Nat) {a : Nat} {i : Instr} (h : (microcodeCode digest).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (microcodeProgram_profile digest) h

end Gabbro.Core.LibAB
