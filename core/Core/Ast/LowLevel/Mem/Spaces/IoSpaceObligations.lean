module

public import Core.Ast.LowLevel.Mem.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

/-- Clearing a DMA mapping retains the old translations and reserves the physical
    extent with a pending token. Reuse is refused in every address space until the
    invalidation completes. -/
def UnmapIoSpaceMeaningAussage : Prop :=
  ∀ target s c domain virt pages space first,
    (s.lokal c).ioSpaces[domain]? = some space →
    let granule := target.seitengranule
    let base := virt / granule
    space.abbildung base = some first →
    validVirtualRange target virt pages →
    (∀ i < pages, (space.abbildung (base + i)).map Seiteneintrag.frame = some (first.frame + i)) →
    ∃ next cleared token,
      (MemInstruction.unmapIoSpace domain virt pages).evaluate target s c = some next ∧
      next.result = some (.pending token) ∧ next.ioSpaces[domain]? = some cleared ∧
      token = ⟨domain, base, pages, space.generation + 1, first.frame, false⟩ ∧
      cleared.generation = token.generation ∧ cleared.ausstehend = token :: space.ausstehend ∧
      (∀ pg, pageRange base pages pg → cleared.abbildung pg = none) ∧
      (∀ pg, ¬ pageRange base pages pg → cleared.abbildung pg = space.abbildung pg) ∧
      next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      ∀ extent, ¬ extent.getrennt (token.frames granule) → next.unreserved granule extent = false

/-- The completion of an IOTLB invalidation. A bound token whose table entries are
    cleared is consumed and its frames are returned; the CPU spaces, the translation
    cache and every other binding are untouched. Any other state refuses the step,
    so frames are reused only after the invalidation completed. -/
def FlushIoSpaceMeaningAussage : Prop :=
  ∀ target s c name token space,
    ((s.lokal c).marken.find? (fun p => p.1.val == name.val)).map Prod.snd = some token →
    (s.lokal c).ioSpaces[token.raum]? = some space →
    token.nurRechte = false →
    (token ∈ space.ausstehend ∧ (∀ i < token.seiten, space.abbildung (token.seite + i) = none) →
      ∃ next flushed, (MemInstruction.flushIoSpace name).evaluate target s c = some next ∧
        next.result = some (.frames (token.frames target.seitengranule)) ∧
        next.ioSpaces[token.raum]? = some flushed ∧ flushed.entries = space.entries ∧
        token ∉ flushed.ausstehend ∧
        (∀ bound ∈ next.marken, bound.2 ≠ token) ∧
        next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces) ∧
    ((token ∉ space.ausstehend ∨ (∃ pg, token.contains pg ∧ (space.abbildung pg).isSome)) →
      (MemInstruction.flushIoSpace name).evaluate target s c = none)

/-- Reuse before completion is refused: while an invalidation token is pending, no
    overlapping region is held, so no region operation hands the frames out again.
    This is the rejected counterprogram in general form. -/
def IoReuseBeforeCompletionRefusedAussage : Prop :=
  ∀ target s c slot region token,
    (s.lokal c).regions[slot]? = some (some region) →
    (∃ space ∈ (s.lokal c).ioSpaces, token ∈ space.ausstehend) →
    ¬ region.extent.getrennt (token.frames target.seitengranule) →
    heldMemRegion target s c slot ≠ some region

/-- Taking back a region lent to a device requires the full protocol: the region is
    held only when it is disjoint from every DMA mapping and from every pending
    invalidation token. Otherwise it stays out of use, in quarantine. -/
def IoTakeBackRequiresFlushAussage : Prop :=
  ∀ target s c slot region,
    (s.lokal c).regions[slot]? = some (some region) →
    heldMemRegion target s c slot = some region →
    (∀ page entry, (∃ space ∈ (s.lokal c).ioSpaces, (page, entry) ∈ space.entries) →
      region.extent.getrennt
        ⟨entry.frame * target.seitengranule, (entry.frame + 1) * target.seitengranule⟩) ∧
    (∀ token, (∃ space ∈ (s.lokal c).ioSpaces, token ∈ space.ausstehend) →
      region.extent.getrennt (token.frames target.seitengranule))

def UnmapIoSpaceJointAussage : Prop :=
  ∃ (k : Katalog) (unit : IommuDiscovery k) (scope : MemScope) (tree : MemTree .unmapIoSpace)
    (op : MemInstruction) (env : Katalog.Umgebung) (start : AussenStart)
    (text : RawText) («prefix» : List MemInstruction) (s : MemState) (next : MemFrame),
    let E := memProgram k («prefix» ++ [op]) (iommu := some unit)
    (∃ tables frames virt rights,
      «prefix» = [.newIoSpace tables, .mapIoSpace 0 virt frames rights] ∧
      op = .unmapIoSpace 0 virt 1) ∧
    Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    (scope.regionen.map Subtype.val).Nodup ∧ (scope.raeume.map Subtype.val).Nodup ∧
    (scope.marken.map Subtype.val).Nodup ∧
    BezeichnetMem k scope text (memUnit k op) .unmapIoSpace ∧ MemParse text tree ∧
    elaborateMemIn k scope tree = some op ∧ E.system.IErreichbar (I.startzustand E start).2 s ∧
    E.system.kopf s entryContext = some op ∧ op.evaluate k.plattform.ziel s entryContext = some next ∧
    E.system.ISchritt entryContext s () [op.schrittPlan s entryContext] (next.advance entryContext s) ∧
    E.system.ImplSchritt entryContext s () [op.schrittPlan s entryContext] (next.advance entryContext s)

def FlushIoSpaceJointAussage : Prop :=
  ∃ (k : Katalog) (unit : IommuDiscovery k) (scope : MemScope) (tree : MemTree .flushIoSpace)
    (op : MemInstruction) (env : Katalog.Umgebung) (start : AussenStart)
    (text : RawText) («prefix» : List MemInstruction) (s : MemState) (next : MemFrame),
    let E := memProgram k («prefix» ++ [op]) (iommu := some unit)
    (∃ tables frames virt rights name,
      «prefix» = [.newIoSpace tables, .mapIoSpace 0 virt frames rights,
        .unmapIoSpace 0 virt 1, .bindToken name] ∧
      op = .flushIoSpace name) ∧
    Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    (scope.regionen.map Subtype.val).Nodup ∧ (scope.raeume.map Subtype.val).Nodup ∧
    (scope.marken.map Subtype.val).Nodup ∧
    BezeichnetMem k scope text (memUnit k op) .flushIoSpace ∧ MemParse text tree ∧
    elaborateMemIn k scope tree = some op ∧ E.system.IErreichbar (I.startzustand E start).2 s ∧
    E.system.kopf s entryContext = some op ∧ op.evaluate k.plattform.ziel s entryContext = some next ∧
    E.system.ISchritt entryContext s () [op.schrittPlan s entryContext] (next.advance entryContext s) ∧
    E.system.ImplSchritt entryContext s () [op.schrittPlan s entryContext] (next.advance entryContext s)

def UnmapIoSpaceAussage : Prop :=
  memObligationsKern .unmapIoSpace ∧ UnmapIoSpaceMeaningAussage ∧ UnmapIoSpaceJointAussage

def FlushIoSpaceAussage : Prop :=
  memObligationsKern .flushIoSpace ∧ FlushIoSpaceMeaningAussage ∧ FlushIoSpaceJointAussage

end Gabbro.Core.Ast.LowLevel
