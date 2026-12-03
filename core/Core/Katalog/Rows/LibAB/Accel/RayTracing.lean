module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesAccel

/-
  libAB: A ray-tracing core, as code. Handles: 0 the job cell (word 0 the doorbell, word 1 the number of nodes, word 2 the ray position), 1 the
  node cell (node `i` is the interval of words `2i` and `2i+1`), 2 the hit cell (word 0 the first node hit,
  counted from one, `0` for a miss; word 1 the distance). On a doorbell the core traverses the nodes in
  order, records the first node whose interval contains the ray, and clears the doorbell.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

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
