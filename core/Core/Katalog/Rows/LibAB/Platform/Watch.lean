module

public import Core.Katalog.Rows.LibAB.Profile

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

/-- A debug watchpoint unit. -/
def watchProgram (bit : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 bit,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .acq 0 1,
    .branch 3 10,
    .jump 7,
    .load 4 0 1 .na 0 1,
    .load 5 1 4 .rlx 0 1,
    .load 6 0 2 .na 0 1,
    .arith .eq 8 5 6,
    .branch 8 7,
    .store 0 2 5 .na 0 1 none,
    .load 9 2 0 .na 0 1,
    .arith .lor 9 9 7,
    .store 2 0 9 .rel 0 1 none,
    .jump 7 ]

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
