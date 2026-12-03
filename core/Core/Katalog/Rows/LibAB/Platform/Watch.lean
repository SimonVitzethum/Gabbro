module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A debug watchpoint unit, as code. Handles: 0 the watch cell (word 0 enabled, word 1 the watched offset, word 2 the last value seen),
  1 the watched cell, 2 the interrupt controller's cell. While enabled the unit reads the watched word with
  relaxed order and raises its line bit `bit` when the value changes. Because the unit reads concurrently,
  the program accesses a watched word atomically; a plain access of it is a race of the program, which
  the race leg reports.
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
