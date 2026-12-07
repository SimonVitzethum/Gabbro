module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A microcode update unit, as code. Handles: 0 the request cell (word 0 the request, word 1 the
  installed version), 1 the image (word 0 the image, word 1 its signature), 2 the vendor key, a key cell the
  unit creates itself and never passes on (a key fused into the processor). On a request
  the unit computes the keyed hash of the image under the vendor key (`mac`, the key never leaves the unit)
  and installs the image only when the hash equals the signature; it clears the request either way.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A microcode update unit as code; every context running it starts at its first instruction. -/
def microcodeCode (purpose : Nat) : Code := Code.ofList (microcodeProgram purpose) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem microcodeProgram_profile (purpose : Nat) :
    (microcodeProgram purpose).all (fun i => Instr.keepsAuthorityButSetsUp i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem microcodeCode_profile (purpose : Nat) {a : Nat} {i : Instr} (h : (microcodeCode purpose).instr a = some i) :
    (Instr.keepsAuthorityButSetsUp i && Instr.handlesWithin 3 i) = true :=
  ofList_all (microcodeProgram_profile purpose) h

end Gabbro.Core.LibAB
