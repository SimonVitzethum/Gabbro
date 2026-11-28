module

public import Core.Ast.LowLevel.Mem.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def NewIoSpaceMeaningAussage : Prop :=
  ∀ target s c tables next,
    (MemInstruction.newIoSpace tables).evaluate target s c = some next ↔
      ∃ k region, (s.lokal c).deviceCatalogue = some k ∧
        heldMemRegion target s c tables = some region ∧
        k.plattform.ziel = target ∧ k.enthaelt .iommu ∧ region.extent.seiten target ∧
        next = { s.lokal c with
          result := some (.ioSpace (s.lokal c).ioSpaces.length)
          ioSpaces := (s.lokal c).ioSpaces ++ [⟨region.extent, [], 0, [], false⟩] }

def NewIoSpaceReservationAussage : Prop :=
  ∀ target s c tables next region,
    (MemInstruction.newIoSpace tables).evaluate target s c = some next →
    heldMemRegion target s c tables = some region →
    next.unreserved target.seitengranule region.extent = false

def NewIoSpaceOriginAussage : Prop :=
  ∀ (form : MemForm) k scope (tree : MemTree form) slot,
    elaborateMemIn k scope tree = some (.newIoSpace slot) →
    ∃ name, HEq tree (MemTree.newIoSpace name) ∧ scope.slotRegion name = some slot

def NewIoSpaceAussage : Prop :=
  memObligationsKern .newIoSpace ∧ NewIoSpaceMeaningAussage ∧ NewIoSpaceReservationAussage ∧
    NewIoSpaceOriginAussage ∧ MemErfuellbarAussage .newIoSpace

end Gabbro.Core.Ast.LowLevel
