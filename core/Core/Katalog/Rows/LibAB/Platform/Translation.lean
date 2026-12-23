module

public import Core.Katalog.Rows.LibAB.Profile
public import Core.Trusted.Platform.DevicesSoc

/-
  libAB: The translation engine of the IOMMU and the MMU, as code. One engine serves both device address
  spaces (IOMMU, PERFECT-MODEL §8.1) and CPU address spaces (MMU): a requester never holds the memory it
  addresses; it writes a request and the engine performs the access through the handle its table names.
  Handles: 0 the request cell (word 0 valid, word 1 page, word 2 offset, word 3 operation: `0` read, `1`
  write, `2` invalidate the cached translation of the page; word 4 the data), 1 the table (word `p` is the index of the
  handle of page `p` among the engine's handles, `0` for an unmapped page), 2 the fault cell (word 0 the
  fault count, word 1 the last faulting page), 3 the translation cache (word `p` the cached entry of page
  `p`, `0` for none); from index 4 on, the handles of the mapped regions the kernel granted. As real
  hardware may, the engine keeps every translation it has used: an entry the kernel changes in the table stays in use
  until the kernel invalidates that page, so unmapping means changing the table and then invalidating.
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

/-- Every jump of the engine stays inside its program. -/
theorem translationProgram_targets (ts ps : Nat) :
    ((translationProgram ts ps).all fun i => match i with
      | .jump t => decide (t < 59)
      | .branch _ t => decide (t < 59)
      | _ => true) = true ∧ (translationProgram ts ps).length = 59 := ⟨rfl, rfl⟩

/-- The cache (handle `4`) is written at two places only: the fill after a miss and the invalidation of one page. -/
theorem translationProgram_sticky (ts ps : Nat) :
    (List.range 59).filter (fun a => match (translationProgram ts ps)[a]? with
      | some (.store 4 ..) => true
      | _ => false) = [23, 41] ∧
    (translationProgram ts ps)[23]? = some (.store 4 7 6 .rlx 0 1 none) ∧
    (translationProgram ts ps)[41]? = some (.store 4 7 0 .rlx 0 1 none) := ⟨rfl, rfl, rfl⟩

/-- The profile holds of every instruction the code fetches. -/
theorem translationCode_profile {ts ps a : Nat} {i : Instr} (h : (translationCode ts ps).instr a = some i) :
    (Instr.keepsAuthority i && Instr.handlesWithin 5 i) = true :=
  ofList_all (translationProgram_profile ts ps) h

end Gabbro.Core.LibAB
