module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A flush unit for shared timing state (time protection), as code. Handles: 0 the request cell (word 0 the request), 1 the cell that stands for the microarchitectural
  state the domains share (caches, predictors, buffers). On a request before a domain switch the unit
  erases that state, marks the point `point` (the switch requires it) and clears the request. Time
  isolation of A and B then sees the erased state, never the previous domain's.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A flush unit for shared timing state (time protection). -/
def timingFlushProgram (point : Nat) : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .acq 0 1,
    .branch 2 7,
    .jump 4,
    .erase 1,
    .mark point,
    .store 0 0 0 .rel 0 1 none,
    .jump 4 ]

/-- A flush unit for shared timing state (time protection) as code; every context running it starts at its first instruction. -/
def timingFlushCode (point : Nat) : Code := Code.ofList (timingFlushProgram point) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem timingFlushProgram_profile (point : Nat) :
    (timingFlushProgram point).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem timingFlushCode_profile (point : Nat) {a : Nat} {i : Instr} (h : (timingFlushCode point).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (timingFlushProgram_profile point) h

end Gabbro.Core.LibAB
