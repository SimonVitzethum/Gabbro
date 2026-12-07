module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A measurement and attestation unit (TPM-like), as code. Handles: 0 the unit's cell (word 0 the
  request, `1` extend and `2` quote; word 1 the operand; word 2 the measurement register; word 3 the caller's
  nonce; word 4 the quote), 1 the attestation key. Extending folds the operand into the register with the
  hardware's hash (`register := hash register operand`); quoting publishes the keyed hash (`mac`, purpose
  `purpose`) of `hash register nonce`, so the key never leaves the unit and a quote answers one nonce.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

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
