module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A debug watchpoint unit, as code. Handles: 0 the watch cell (word 0 the enable flag, word 1 the
  address, word 2 the recorded value, all read with acquire order), 1 the watched cell, 2 the line cell of the
  interrupt controller. While enabled it reads the watched word relaxed (a watched word is accessed
  atomically: a named part of the row) and, when it changed, records the new value with release order and
  raises its line `bit` (a release store of one into word `bit` of the line cell).
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A debug watchpoint unit as code; every context running it starts at its first instruction. -/
def watchCode (bit : Nat) : Code := Code.ofList (watchProgram bit) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem watchProgram_profile (bit : Nat) :
    (watchProgram bit).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem watchCode_profile (bit : Nat) {a : Nat} {i : Instr} (h : (watchCode bit).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true :=
  ofList_all (watchProgram_profile bit) h

end Gabbro.Core.LibAB
