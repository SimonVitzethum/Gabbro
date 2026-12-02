module

public import Core.Katalog.Rows.LibAB.Profile

/-
  libAB: The translation engine of the IOMMU and the MMU, as code. One engine serves both device address
  spaces (IOMMU, PERFECT-MODEL §8.1) and CPU address spaces (MMU): a requester never holds the memory it
  addresses; it writes a request and the engine performs the access through the handle its table names.
  Handles: 0 the request cell (word 0 valid, word 1 page, word 2 offset, word 3 operation: `0` read, `1`
  write, `2` invalidate the cached translation; word 4 the data), 1 the table (word `p` is the index of the
  handle of page `p` among the engine's handles, `0` for an unmapped page), 2 the fault cell (word 0 the
  fault count, word 1 the last faulting page), 3 the translation cache (word 0 the cached page plus one,
  word 1 its table entry); from index 4 on, the handles of the mapped regions the kernel granted. Like real
  hardware the engine caches the last translation: an entry the kernel changes in the table stays in use
  until the kernel invalidates the cache, so unmapping means changing the table and then invalidating.
  A request to an unmapped page is recorded as a fault and never reaches memory. If the kernel frees a
  region while a stale translation still names it, the engine's next access to it is an access to a dead
  cell, which memory safety reports.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The translation engine of the IOMMU and the MMU. -/
def translationProgram : List Instr :=
  [ .const 0 0, .const 1 1, .const 2 2, .const 3 3, .const 4 4,
    .pick 0 0, .pick 1 1, .pick 2 2, .pick 4 3,
    .load 6 0 0 .acq 0 1,
    .branch 6 12,
    .jump 9,
    .load 10 0 3 .na 0 1,
    .arith .eq 13 10 2,
    .branch 13 41,
    .load 7 0 1 .na 0 1,
    .arith .add 14 7 1,
    .load 15 4 0 .na 0 1,
    .arith .eq 13 15 14,
    .branch 13 23,
    .load 8 1 7 .na 0 1,
    .store 4 0 14 .na 0 1 none,
    .store 4 1 8 .na 0 1 none,
    .load 8 4 1 .na 0 1,
    .branch 8 31,
    .store 2 1 7 .na 0 1 none,
    .load 12 2 0 .na 0 1,
    .arith .add 12 12 1,
    .store 2 0 12 .rel 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 9,
    .pick 3 8,
    .load 9 0 2 .na 0 1,
    .branch 10 37,
    .load 11 3 9 .na 0 1,
    .store 0 4 11 .na 0 1 none,
    .jump 39,
    .load 11 0 4 .na 0 1,
    .store 3 9 11 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 9,
    .store 4 0 0 .na 0 1 none,
    .store 0 0 0 .rel 0 1 none,
    .jump 9 ]

/-- The translation engine of the IOMMU and the MMU as code; every context running it starts at its first instruction. -/
def translationCode : Code := Code.ofList (translationProgram) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 5
    handle registers. -/
theorem translationProgram_profile :
    (translationProgram).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 5 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem translationCode_profile {a : Nat} {i : Instr} (h : (translationCode).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 5 i) = true :=
  ofList_all (translationProgram_profile) h

end Gabbro.Core.LibAB
