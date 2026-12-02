module

public import Core.Katalog.Rows.LibAB.Profile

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

/-- The entry and exit of a virtual CPU. -/
def vcpuProgram (dom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3,
    .pick 0 0,
    .load 4 0 0 .acq 0 1,
    .arith .eq 5 4 1,
    .branch 5 9,
    .jump 5,
    .load 6 0 2 .na 0 1,
    .store 0 0 2 .rel 0 1 none,
    .spawn 6 dom,
    .join 6,
    .store 0 0 3 .rel 0 1 none,
    .jump 5 ]

/-- The entry and exit of a virtual CPU as code; every context running it starts at its first instruction. -/
def vcpuCode (dom : Nat) : Code := Code.ofList (vcpuProgram dom) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 1
    handle registers. -/
theorem vcpuProgram_profile (dom : Nat) :
    (vcpuProgram dom).all (fun i => Instr.keepsAuthorityButStarts i && Instr.handlesWithin 1 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem vcpuCode_profile (dom : Nat) {a : Nat} {i : Instr} (h : (vcpuCode dom).instr a = some i) :
    (Instr.keepsAuthorityButStarts i && Instr.handlesWithin 1 i) = true :=
  ofList_all (vcpuProgram_profile dom) h

end Gabbro.Core.LibAB
