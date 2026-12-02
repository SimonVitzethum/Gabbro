module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A matrix unit (multiply-accumulate), as code. Handles: 0 the job cell (word 0 the doorbell, word 1 the dimension `n`), 1 to 3 the matrices `A`, `B`,
  `C` of `n × n` words in row order. On a doorbell the unit computes `C := C + A · B` and clears the
  doorbell with release order.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A matrix unit (multiply-accumulate). -/
def matrixProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3,
    .pick 0 0, .pick 1 1, .pick 2 2, .pick 3 3,
    .load 10 0 0 .acq 0 1,
    .branch 10 11,
    .jump 8,
    .load 4 0 1 .na 0 1,
    .const 5 0,
    .arith .lt 10 5 4,
    .branch 10 16,
    .jump 42,
    .const 6 0,
    .arith .lt 10 6 4,
    .branch 10 20,
    .jump 40,
    .arith .mul 9 5 4,
    .arith .add 9 9 6,
    .load 8 3 9 .na 0 1,
    .const 7 0,
    .arith .lt 10 7 4,
    .branch 10 27,
    .jump 37,
    .arith .mul 11 5 4,
    .arith .add 11 11 7,
    .load 12 1 11 .na 0 1,
    .arith .mul 13 7 4,
    .arith .add 13 13 6,
    .load 14 2 13 .na 0 1,
    .arith .mul 12 12 14,
    .arith .add 8 8 12,
    .arith .add 7 7 1,
    .jump 24,
    .store 3 9 8 .na 0 1 none,
    .arith .add 6 6 1,
    .jump 17,
    .arith .add 5 5 1,
    .jump 13,
    .store 0 0 0 .rel 0 1 none,
    .jump 8 ]

/-- A matrix unit (multiply-accumulate) as code; every context running it starts at its first instruction. -/
def matrixCode : Code := Code.ofList (matrixProgram) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 4
    handle registers. -/
theorem matrixProgram_profile :
    (matrixProgram).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 4 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem matrixCode_profile {a : Nat} {i : Instr} (h : (matrixCode).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 4 i) = true :=
  ofList_all (matrixProgram_profile) h

end Gabbro.Core.LibAB
