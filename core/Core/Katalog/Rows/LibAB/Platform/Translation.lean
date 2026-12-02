module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: The translation engine of the IOMMU and the MMU, as code. One engine serves both device address spaces (IOMMU, PERFECT-MODEL §8.1) and CPU address spaces
  (MMU): a requester never holds the memory it addresses; it writes a request and the engine performs the
  access through the handle its table names. Handles: 0 the request cell (word 0 valid, word 1 page,
  word 2 offset, word 3 operation, `0` read and `1` write, word 4 the data), 1 the table (word `p` is
  the index of the handle of page `p` among the engine's handles, `0` for an unmapped page), 2 the fault
  cell (word 0 the fault count, word 1 the last faulting page); from index 3 on, the handles of the
  mapped regions the kernel granted. A request to an unmapped page is recorded as a fault and never
  reaches memory. Mapping and unmapping are writes of the table; there is no cached translation, so an
  unmapped page is unreachable from the next request on.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The translation engine of the IOMMU and the MMU. -/
def translationProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 4 4,
    .pick 0 0, .pick 1 1, .pick 2 2,
    .load 5 0 0 .acq 0 1,
    .branch 5 11,
    .jump 8,
    .load 6 0 1 .na 0 1,
    .load 7 1 6 .na 0 1,
    .branch 7 20,
    .store 2 1 6 .na 0 1 none,
    .load 11 2 0 .na 0 1,
    .arith .add 11 11 1,
    .store 2 0 11 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 8,
    .pick 3 7,
    .load 8 0 2 .na 0 1,
    .load 9 0 3 .na 0 1,
    .branch 9 27,
    .load 10 3 8 .na 0 1,
    .store 0 4 10 .na 0 1 none,
    .jump 29,
    .load 10 0 4 .na 0 1,
    .store 3 8 10 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 8 ]

/-- The translation engine of the IOMMU and the MMU as code; every context running it starts at its first instruction. -/
def translationCode : Code := Code.ofList (translationProgram) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 4
    handle registers. -/
theorem translationProgram_profile :
    (translationProgram).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 4 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem translationCode_profile {a : Nat} {i : Instr} (h : (translationCode).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 4 i) = true :=
  ofList_all (translationProgram_profile) h

end Gabbro.Core.LibAB
