module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A ray-tracing core, as code. Handles: 0 the job cell (word 0 the doorbell, word 1 the number of nodes, word 2 the ray position), 1 the
  node cell (node `i` is the interval of words `2i` and `2i+1`), 2 the hit cell (word 0 the first node hit,
  counted from one, `0` for a miss; word 1 the distance). On a doorbell the core traverses the nodes in
  order, records the first node whose interval contains the ray, and clears the doorbell.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A ray-tracing core. -/
def rayTracingProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 3 0 0 .acq 0 1,
    .branch 3 9,
    .jump 6,
    .load 4 0 1 .na 0 1,
    .load 5 0 2 .na 0 1,
    .const 6 0,
    .arith .lt 7 6 4,
    .branch 7 15,
    .jump 27,
    .arith .mul 8 6 2,
    .load 9 1 8 .na 0 1,
    .arith .add 10 8 1,
    .load 11 1 10 .na 0 1,
    .arith .lt 12 5 9,
    .branch 12 25,
    .arith .lt 12 11 5,
    .branch 12 25,
    .arith .add 13 6 1,
    .jump 28,
    .arith .add 6 6 1,
    .jump 12,
    .const 13 0,
    .store 2 0 13 .na 0 1 none,
    .store 2 1 5 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 6 ]

/-- A ray-tracing core as code; every context running it starts at its first instruction. -/
def rayTracingCode : Code := Code.ofList (rayTracingProgram) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem rayTracingProgram_profile :
    (rayTracingProgram).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem rayTracingCode_profile {a : Nat} {i : Instr} (h : (rayTracingCode).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true :=
  ofList_all (rayTracingProgram_profile) h

end Gabbro.Core.LibAB
