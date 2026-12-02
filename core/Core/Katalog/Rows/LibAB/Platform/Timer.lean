module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A timer, as code. Handles: 0 the timer cell (word 0 the deadline, `0` for none), 1 the interrupt controller's cell.
  When the clock reaches the deadline the timer sets its line bit `bit` among the pending lines and
  clears the deadline. Time is read from the clock, so its readings are the hardware's.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A timer. -/
def timerProgram (bit : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 7 bit,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .acq 0 1,
    .branch 2 8,
    .jump 5,
    .clock 3,
    .arith .lt 4 3 2,
    .branch 4 5,
    .load 5 1 0 .na 0 1,
    .arith .lor 5 5 7,
    .store 1 0 5 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 5 ]

/-- A timer as code; every context running it starts at its first instruction. -/
def timerCode (bit : Nat) : Code := Code.ofList (timerProgram bit) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem timerProgram_profile (bit : Nat) :
    (timerProgram bit).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem timerCode_profile (bit : Nat) {a : Nat} {i : Instr} (h : (timerCode bit).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (timerProgram_profile bit) h

end Gabbro.Core.LibAB
