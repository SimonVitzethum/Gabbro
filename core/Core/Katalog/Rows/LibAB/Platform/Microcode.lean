module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A microcode update unit, as code. Handles: 0 the request cell (word 0 the request, word 1 the installed version), 1 the update image
  (word 0 its version), 2 the vendor key. On a request the unit verifies the image with the key for the
  purpose `purpose`, installs its version and clears the request.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A microcode update unit. -/
def microcodeProgram (purpose : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .acq 0 1,
    .branch 3 9,
    .jump 6,
    .crypto 2 none purpose none,
    .load 4 1 0 .na 0 1,
    .store 0 1 4 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 6 ]

/-- A microcode update unit as code; every context running it starts at its first instruction. -/
def microcodeCode (purpose : Nat) : Code := Code.ofList (microcodeProgram purpose) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem microcodeProgram_profile (purpose : Nat) :
    (microcodeProgram purpose).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem microcodeCode_profile (purpose : Nat) {a : Nat} {i : Instr} (h : (microcodeCode purpose).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true :=
  ofList_all (microcodeProgram_profile purpose) h

end Gabbro.Core.LibAB
