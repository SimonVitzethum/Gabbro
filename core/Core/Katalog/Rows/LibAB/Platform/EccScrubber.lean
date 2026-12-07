module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A memory scrubber (ECC), as code. Handles: 0 the data cell, 1 the check cell, 2 the log cell (word 0
  the number of mismatches, published with release order, word 1 the index of the last one, word 2 the log
  flag). It walks the data words below `size` (read relaxed: the scrubbed region is accessed atomically, a
  named part of the row) and logs a word whose check word differs only when the driver cleared the log flag,
  then counts it and sets the flag with release order; otherwise the word waits for the next pass.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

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
