module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: The command processor of an accelerator, as code. Handle 0 is the dispatch cell: word 0 the doorbell, word 1 the number of lanes, word 2 the first lane
  context, word 3 the completion flag. On a doorbell the processor starts every lane context of the grid in
  the accelerator's domain `dom`, waits for all of them to end, sets the completion flag and clears the
  doorbell, both with release order. The lanes run the kernel code of the program; their memory is what
  the dispatch granted them.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The command processor of an accelerator. -/
def commandProcessorProgram (dom : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3,
    .pick 0 0,
    .load 4 0 0 .acq 0 1,
    .branch 4 8,
    .jump 5,
    .load 5 0 1 .na 0 1,
    .load 6 0 2 .na 0 1,
    .const 7 0,
    .arith .lt 8 7 5,
    .branch 8 14,
    .jump 18,
    .arith .add 9 6 7,
    .spawn 9 dom,
    .arith .add 7 7 1,
    .jump 11,
    .const 7 0,
    .arith .lt 8 7 5,
    .branch 8 22,
    .jump 26,
    .arith .add 9 6 7,
    .join 9,
    .arith .add 7 7 1,
    .jump 19,
    .store 0 3 1 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 5 ]

/-- The command processor of an accelerator as code; every context running it starts at its first instruction. -/
def commandProcessorCode (dom : Nat) : Code := Code.ofList (commandProcessorProgram dom) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 1
    handle registers. -/
theorem commandProcessorProgram_profile (dom : Nat) :
    (commandProcessorProgram dom).all (fun i => Instr.keepsAuthorityButStarts i && Instr.handlesWithin 1 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem commandProcessorCode_profile (dom : Nat) {a : Nat} {i : Instr} (h : (commandProcessorCode dom).instr a = some i) :
    (Instr.keepsAuthorityButStarts i && Instr.handlesWithin 1 i) = true :=
  ofList_all (commandProcessorProgram_profile dom) h

end Gabbro.Core.LibAB
