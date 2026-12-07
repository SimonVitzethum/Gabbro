module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: An interrupt controller over `lines` lines, as code. Handles: 0 the line cell (one pending word per
  line, which a source sets to one with release order), 1 the mailbox of the core it serves (word 0 the
  delivered line, word 1 the delivery flag), 2 the enable cell (one enable word per line, set by the driver; no
  source holds it). The controller takes a pending line atomically (swap with zero), puts a line that is not
  enabled back, and delivers an enabled one only after the handler cleared the flag, setting the flag with
  release order. No line is lost and no delivery races with the handler. An interrupt is a message to a
  context, never a hidden preemption.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- An interrupt controller as code; every context running it starts at its first instruction. -/
def interruptControllerCode (lines : Nat) : Code := Code.ofList (interruptControllerProgram lines) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem interruptControllerProgram_profile (lines : Nat) :
    (interruptControllerProgram lines).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem interruptControllerCode_profile (lines : Nat) {a : Nat} {i : Instr}
    (h : (interruptControllerCode lines).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true :=
  ofList_all (interruptControllerProgram_profile lines) h

end Gabbro.Core.LibAB
