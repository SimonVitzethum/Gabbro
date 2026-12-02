module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: A memory scrubber (ECC), as code. Handles: 0 the data cell, 1 its check cell (word `i` the check value of data word `i`), 2 the error log
  (word 0 the error count, word 1 the last bad word). The scrubber walks the `size` words with relaxed
  reads and logs every word whose check value differs. Corrections and the fault envelope belong to the
  memory's hardware row; the scrubber only reports.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A memory scrubber (ECC). -/
def eccScrubberProgram (size : Nat) : List Instr :=
  [ .const 0 0, .const 1 1, .const 9 size,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .const 3 0,
    .arith .lt 4 3 9,
    .branch 4 10,
    .jump 6,
    .load 5 0 3 .rlx 0 1,
    .load 6 1 3 .rlx 0 1,
    .arith .eq 7 5 6,
    .branch 7 19,
    .store 2 1 3 .na 0 1 none,
    .load 8 2 0 .na 0 1,
    .arith .add 8 8 1,
    .store 2 0 8 .rel 0 1 none,
    .jump 19,
    .arith .add 3 3 1,
    .jump 7 ]

/-- A memory scrubber (ECC) as code; every context running it starts at its first instruction. -/
def eccScrubberCode (size : Nat) : Code := Code.ofList (eccScrubberProgram size) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 3
    handle registers. -/
theorem eccScrubberProgram_profile (size : Nat) :
    (eccScrubberProgram size).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem eccScrubberCode_profile (size : Nat) {a : Nat} {i : Instr} (h : (eccScrubberCode size).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 3 i) = true :=
  ofList_all (eccScrubberProgram_profile size) h

end Gabbro.Core.LibAB
