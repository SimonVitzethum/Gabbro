module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A timer, as code. Handles: 0 the timer cell (word 0 the deadline, `0` for none), 1 the interrupt controller's cell.
  When the clock reaches the deadline the timer sets its line bit `bit` among the pending lines and
  clears the deadline. Time is read from the clock, so its readings are the hardware's.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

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
