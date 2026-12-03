module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: An interrupt controller, as code. Handles: 0 the controller cell (word 0 the pending lines as bits, word 1 the enabled lines), 1 the
  mailbox of the core it serves (word 0 the delivered lines, word 1 the delivery flag). Whenever a pending
  line is enabled, the controller removes the enabled pending lines, writes them to the mailbox and sets
  its flag with release order. Devices raise a line by setting its bit; the core's handler context waits
  for the flag. An interrupt is therefore a message to a context, never a hidden preemption.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- An interrupt controller as code; every context running it starts at its first instruction. -/
def interruptControllerCode : Code := Code.ofList (interruptControllerProgram) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem interruptControllerProgram_profile :
    (interruptControllerProgram).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem interruptControllerCode_profile {a : Nat} {i : Instr} (h : (interruptControllerCode).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (interruptControllerProgram_profile) h

end Gabbro.Core.LibAB
