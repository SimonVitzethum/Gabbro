module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A performance counter, as code. Handles: 0 the counter cell (word 0 enabled, word 1 the count, word 2 the overflow threshold), 1 the
  interrupt controller's cell. While enabled the counter publishes the cycle count read from the clock;
  when it reaches the threshold it raises its line bit `bit` and disables itself.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A performance counter. -/
def perfCounterProgram (bit : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 7 bit,
    .pick 0 0, .pick 1 1,
    .load 3 0 0 .acq 0 1,
    .branch 3 9,
    .jump 6,
    .clock 4,
    .store 0 1 4 .na 0 1 none,
    .load 5 0 2 .na 0 1,
    .arith .lt 6 4 5,
    .branch 6 6,
    .load 8 1 0 .na 0 1,
    .arith .lor 8 8 7,
    .store 1 0 8 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 6 ]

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
