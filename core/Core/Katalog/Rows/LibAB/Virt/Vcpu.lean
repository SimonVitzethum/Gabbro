module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesAccel

/-
  libAB: The entry and exit of a virtual CPU, as code. Handle 0 is the vCPU cell: word 0 the state (`1` run requested, `2` running, `3` exited), word 1 the
  exit reason, word 2 the guest context. On a run request the unit starts the guest context in the guest's
  domain `dom`, marks the vCPU running, waits for the guest to end and marks it exited. The guest writes
  its exit reason before it ends. The guest's memory is what the host granted it; its domain separates
  its time and flows.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The entry and exit of a virtual CPU as code; every context running it starts at its first instruction. -/
def vcpuCode (dom : Nat) : Code := Code.ofList (vcpuProgram dom) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 10
    handle registers. -/
theorem vcpuProgram_profile (dom : Nat) :
    (vcpuProgram dom).all (fun i => Instr.keepsAuthorityButHandsBack i && Instr.handlesWithin 10 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem vcpuCode_profile (dom : Nat) {a : Nat} {i : Instr} (h : (vcpuCode dom).instr a = some i) :
    (Instr.keepsAuthorityButHandsBack i && Instr.handlesWithin 10 i) = true :=
  ofList_all (vcpuProgram_profile dom) h

end Gabbro.Core.LibAB
