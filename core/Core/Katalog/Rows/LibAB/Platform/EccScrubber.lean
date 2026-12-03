module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: A memory scrubber (ECC), as code. Handles: 0 the data cell, 1 its check cell (word `i` the check value of data word `i`), 2 the error log
  (word 0 the error count, word 1 the last bad word). The scrubber walks the `size` words with relaxed
  reads and logs every word whose check value differs. Corrections and the fault envelope belong to the
  memory's hardware row; the scrubber only reports.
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
