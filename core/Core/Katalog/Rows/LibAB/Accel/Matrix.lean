module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesAccel

/-
  libAB: A matrix unit (multiply-accumulate), as code. Handles: 0 the job cell (word 0 the doorbell, word 1 the dimension `n`), 1 to 3 the matrices `A`, `B`,
  `C` of `n × n` words in row order. On a doorbell the unit computes `C := C + A · B` and clears the
  doorbell with release order.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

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
