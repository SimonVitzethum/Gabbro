module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A random source, as code. Handle 0 is the source cell: word 0 the random value, word 1 the valid flag. Whenever the consumer has
  cleared the flag, the source asks the outside entropy source for a value (a fresh question number of
  the progression `qbase + n * stride`), writes it and sets the flag with release order. The draw law of
  the values is the source's hardware row.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A random source. -/
def rngProgram (qbase stride : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 7 qbase, .const 8 stride,
    .pick 0 0,
    .load 2 0 1 .acq 0 1,
    .branch 2 5,
    .ask 7,
    .take 0 7,
    .msgPayload 3 0,
    .store 0 0 3 .na 0 1 none,
    .store 0 1 1 .rel 0 1 none,
    .arith .add 7 7 8,
    .jump 5 ]

/-- A random source as code; every context running it starts at its first instruction. -/
def rngCode (qbase stride : Nat) : Code := Code.ofList (rngProgram qbase stride) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 1
    handle registers. -/
theorem rngProgram_profile (qbase stride : Nat) :
    (rngProgram qbase stride).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 1 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem rngCode_profile (qbase stride : Nat) {a : Nat} {i : Instr} (h : (rngCode qbase stride).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 1 i) = true :=
  ofList_all (rngProgram_profile qbase stride) h

end Gabbro.Core.LibAB
