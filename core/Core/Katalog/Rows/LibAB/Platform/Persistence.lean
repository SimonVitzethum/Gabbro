module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A persistence unit, as code. Handles: 0 the request cell (word 0 the request), 1 the persistent region. On a request the unit makes
  the region's current contents durable and clears the request with release order; the crash consistency
  of A then reads the declared recovery invariant on exactly these contents.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A persistence unit. -/
def persistenceProgram : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0, .pick 1 1,
    .load 2 0 0 .acq 0 1,
    .branch 2 7,
    .jump 4,
    .persist 1,
    .store 0 0 0 .rel 0 1 none,
    .jump 4 ]

/-- A persistence unit as code; every context running it starts at its first instruction. -/
def persistenceCode : Code := Code.ofList (persistenceProgram) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 2
    handle registers. -/
theorem persistenceProgram_profile :
    (persistenceProgram).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem persistenceCode_profile {a : Nat} {i : Instr} (h : (persistenceCode).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 2 i) = true :=
  ofList_all (persistenceProgram_profile) h

end Gabbro.Core.LibAB
