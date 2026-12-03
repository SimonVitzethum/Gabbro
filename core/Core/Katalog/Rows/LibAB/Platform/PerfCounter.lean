module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A performance counter, as code. Handles: 0 the counter cell (word 0 enabled, word 1 the count, word 2 the overflow threshold), 1 the
  interrupt controller's cell. While enabled the counter publishes the cycle count read from the clock;
  when it reaches the threshold it raises its line bit `bit` and disables itself.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A performance counter as code; every context running it starts at its first instruction. -/
def perfCounterCode (bit : Nat) : Code := Code.ofList (perfCounterProgram bit) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem perfCounterProgram_profile (bit : Nat) :
    (perfCounterProgram bit).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem perfCounterCode_profile (bit : Nat) {a : Nat} {i : Instr} (h : (perfCounterCode bit).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (perfCounterProgram_profile bit) h

end Gabbro.Core.LibAB
