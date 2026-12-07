module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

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

/-- The translation engine of the IOMMU and the MMU as code; every context running it starts at its first instruction. -/
def translationCode (ts ps : Nat) : Code := Code.ofList (translationProgram ts ps) fun _ => 0

/-- Every instruction of the program has the device's profile and uses only its first 5
    handle registers. -/
theorem translationProgram_profile (ts ps : Nat) :
    (translationProgram ts ps).all (fun i => Instr.keepsAuthority i && Instr.handlesWithin 5 i) = true := rfl

/-- The profile holds of every instruction the code fetches. -/
theorem translationCode_profile {ts ps a : Nat} {i : Instr} (h : (translationCode ts ps).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 5 i) = true :=
  ofList_all (translationProgram_profile ts ps) h

end Gabbro.Core.LibAB
