module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesAccel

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
