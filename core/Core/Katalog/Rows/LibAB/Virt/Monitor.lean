module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: The secure monitor that switches worlds, as code. Handles: 0 the normal world's call cell (word 0 the call flag, word 1 the argument, word 2 the result),
  1 the secure world's mailbox (word 0 the request flag, word 1 the argument, word 2 the result), 2 the
  monitor's secure scratch. On a call the monitor enters the secure domain `secureDom`, passes the
  argument, waits for the secure world's answer, erases its scratch, returns to the normal domain
  `normalDom` and publishes the result. Erasure of A checks that no secret of the secure domain is left
  when the monitor leaves it.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The secure monitor that switches worlds. -/
def monitorProgram (normalDom secureDom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1,
    .pick 0 0, .pick 1 1,
    .const 2 2,
    .pick 2 2,
    .load 3 0 0 .acq 0 1,
    .branch 3 9,
    .jump 6,
    .switchDomain secureDom,
    .load 4 0 1 .na 0 1,
    .store 2 0 4 .na 0 1 none,
    .store 1 1 4 .na 0 1 none,
    .store 1 0 1 .rel 0 1 none,
    .load 5 1 0 .acq 0 1,
    .branch 5 14,
    .load 6 1 2 .na 0 1,
    .erase 2,
    .switchDomain normalDom,
    .store 0 2 6 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 6 ]

/-- The secure monitor that switches worlds as code; every context running it starts at its first instruction. -/
def monitorCode (normalDom secureDom : Nat) : Code := Code.ofList (monitorProgram normalDom secureDom) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem monitorProgram_profile (normalDom secureDom : Nat) :
    (monitorProgram normalDom secureDom).all (fun i => Instr.keepsAuthorityButSwitches i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem monitorCode_profile (normalDom secureDom : Nat) {a : Nat} {i : Instr} (h : (monitorCode normalDom secureDom).instr a = some i) :
    (Instr.keepsAuthorityButSwitches i && Instr.handlesWithin 3 i) = true :=
  ofList_all (monitorProgram_profile normalDom secureDom) h

end Gabbro.Core.LibAB
