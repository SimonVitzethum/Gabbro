module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A measurement and attestation unit (TPM-like), as code. Handles: 0 the unit's cell (word 0 the request, `1` extend and `2` quote; word 1 the operand; word 2 the
  measurement register; word 4 the quoted value), 1 the attestation key. Extending folds the operand into
  the register (`register * 31 + operand`); quoting uses the key for the purpose `purpose` with an
  algorithm fixed by the unit, never chosen by an answer, and publishes the register as the quoted value.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A measurement and attestation unit (TPM-like). -/
def tpmProgram (purpose : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 4 31, .const 5 4,
    .pick 0 0, .pick 1 1,
    .load 6 0 0 .acq 0 1,
    .branch 6 10,
    .jump 7,
    .arith .eq 7 6 1,
    .branch 7 17,
    .crypto 1 none purpose none,
    .load 8 0 2 .na 0 1,
    .store 0 5 8 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 7,
    .load 8 0 2 .na 0 1,
    .load 9 0 1 .na 0 1,
    .arith .mul 8 8 4,
    .arith .add 8 8 9,
    .store 0 2 8 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 7 ]

/-- A measurement and attestation unit (TPM-like) as code; every context running it starts at its first instruction. -/
def tpmCode (purpose : Nat) : Code := Code.ofList (tpmProgram purpose) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem tpmProgram_profile (purpose : Nat) :
    (tpmProgram purpose).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem tpmCode_profile (purpose : Nat) {a : Nat} {i : Instr} (h : (tpmCode purpose).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (tpmProgram_profile purpose) h

end Gabbro.Core.LibAB
