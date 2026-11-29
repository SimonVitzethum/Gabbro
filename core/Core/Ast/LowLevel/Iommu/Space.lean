module

public import Core.Ast.LowLevel.Mem.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- The loader's selection enables creation of roots. They start empty and
    inaccessible to requesters, which must be bound by a separate operation. -/
def allocateIoSpace (target : ZielDaten) (s : MemState) (c : Kontext) (tables : Nat) :
    Option MemFrame := do
  let frame := s.lokal c
  let catalogue ← frame.deviceCatalogue
  let region ← heldMemRegion target s c tables
  if catalogue.plattform.ziel = target ∧ catalogue.enthaelt .iommu ∧ region.extent.seiten target then
    let space : Adressraum := ⟨region.extent, [], 0, [], false⟩
    some { frame with
      result := some (.ioSpace frame.ioSpaces.length)
      ioSpaces := frame.ioSpaces ++ [space] }
  else none

theorem allocateIoSpace_exact {target s c tables next} :
    allocateIoSpace target s c tables = some next ↔
      ∃ k region, (s.lokal c).deviceCatalogue = some k ∧
        heldMemRegion target s c tables = some region ∧
        k.plattform.ziel = target ∧ k.enthaelt .iommu ∧ region.extent.seiten target ∧
        next = { s.lokal c with
          result := some (.ioSpace (s.lokal c).ioSpaces.length)
          ioSpaces := (s.lokal c).ioSpaces ++ [⟨region.extent, [], 0, [], false⟩] } := by
  constructor
  · intro evaluated
    unfold allocateIoSpace at evaluated
    cases selected : (s.lokal c).deviceCatalogue with
    | none => simp only [selected, Option.bind_eq_bind, Option.bind_none] at evaluated; cases evaluated
    | some k =>
      cases held : heldMemRegion target s c tables with
      | none =>
        simp only [selected, held, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at evaluated
        cases evaluated
      | some region =>
        simp only [selected, held, Option.bind_eq_bind, Option.bind_some] at evaluated
        split at evaluated
        · rename_i ready
          refine ⟨k, region, rfl, rfl, ready.1, ready.2.1, ready.2.2, ?_⟩
          simpa only [selected] using (Option.some.inj evaluated).symm
        · cases evaluated
  · rintro ⟨k, region, selected, held, targetEq, row, pages, rfl⟩
    have ready : k.plattform.ziel = target ∧ k.enthaelt .iommu ∧ region.extent.seiten target :=
      ⟨targetEq, row, pages⟩
    simp only [allocateIoSpace, selected, held, Option.bind_eq_bind, Option.bind_some,
      if_pos ready]

theorem allocateIoSpace_frame {target s c tables next}
    (evaluated : allocateIoSpace target s c tables = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := allocateIoSpace_exact.mp evaluated
  exact ⟨rfl, rfl, rfl⟩

end Gabbro.Core.Ast.LowLevel
