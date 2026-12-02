module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A power controller that starts cores (PSCI-like), as code. Handle 0 is the request cell: word 0 the request (`1` start a core), word 1 the context of the core to
  start. The controller starts that context in domain `dom` from its entry and clears the request. A core
  suspends or stops by its own `stop`; starting is the only thing the controller adds.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A power controller that starts cores (PSCI-like). -/
def powerProgram (dom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0,
    .load 2 0 0 .acq 0 1,
    .branch 2 6,
    .jump 3,
    .load 3 0 1 .na 0 1,
    .spawn 3 dom,
    .store 0 0 0 .rel 0 1 none,
    .jump 3 ]

/-- A power controller that starts cores (PSCI-like) as code; every context running it starts at its first instruction. -/
def powerCode (dom : Nat) : Code := Code.ofList (powerProgram dom) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 1
    handle registers. -/
theorem powerProgram_profile (dom : Nat) :
    (powerProgram dom).all (fun i => Instr.keepsAuthorityButStarts i && Instr.handlesWithin 1 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem powerCode_profile (dom : Nat) {a : Nat} {i : Instr} (h : (powerCode dom).instr a = some i) :
    (Instr.keepsAuthorityButStarts i && Instr.handlesWithin 1 i) = true :=
  ofList_all (powerProgram_profile dom) h

end Gabbro.Core.LibAB
