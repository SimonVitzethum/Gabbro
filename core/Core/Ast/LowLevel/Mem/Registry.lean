module

public import Core.Ast.LowLevel.Iommu.SpaceObligations
public import Core.Ast.LowLevel.Iommu.DiscoveryObligations
public import Core.Ast.LowLevel.Iommu.AttachmentObligations
public import Core.Ast.LowLevel.Iommu.FaultActivation

public import Core.Ast.LowLevel.Mem.Spaces.RegionObligations
public import Core.Ast.LowLevel.Mem.Spaces.SpaceObligations
public import Core.Ast.LowLevel.Mem.Spaces.IoSpaceObligations
public import Core.Ast.LowLevel.Mem.VirtObligations
public import Core.Ast.LowLevel.DeviceAt.DeviceAtMeaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine Waechter Annahme Sicherheit Aussen

def MapJointAussage : Prop :=
  MemErfuellbarNach .mapSpace fun «prefix» op =>
    ∃ tables virt frames rights, «prefix» = [.newSpace tables] ∧ op = .mapSpace 0 virt frames rights

def MapUncachedJointAussage : Prop :=
  MemErfuellbarNach .mapSpace fun «prefix» op =>
    ∃ tables virt frames rights, «prefix» = [.newSpace tables] ∧ op = .mapSpace 0 virt frames rights .uncached

/-- A mapped device window is a named declaration resolved against the loader's selected MMIO row.
    Neither the source nor the core instruction supplies a physical address. -/
def MapDeviceOriginAussage : Prop :=
  ∀ {form k scope} {tree : MemTree form} {sp virt endpoint rights},
    elaborateMemIn k scope tree = some (.mapDevice sp virt endpoint rights) →
    ∃ space name, HEq tree (MemTree.mapSpace space virt name rights .device) ∧
      scope.slotRaum space = some sp ∧ scope.deviceEndpoint name = some endpoint ∧
      (k.deviceWindow endpoint).isSome = true ∧ .execute ∉ rights

def MapDeviceMeaningAussage : Prop :=
  ∀ {target s c sp virt endpoint rights next},
    (MemInstruction.mapDevice sp virt endpoint rights).evaluate target s c = some next →
    ∃ (k : Katalog) (row : GeraeteDaten) (space mapped : Adressraum),
      (s.lokal c).deviceCatalogue = some k ∧ k.plattform.ziel = target ∧
      k.plattform.geraet endpoint = some row ∧ k.enthaelt (.endpoint endpoint) ∧
      row.bus = .mmio ∧ .execute ∉ rights ∧ row.window.seiten target ∧
      (s.lokal c).spaces[sp]? = some space ∧ next.spaces[sp]? = some mapped ∧
      next.result = some .mapped ∧ next.tlb = (s.lokal c).tlb ∧
      next.regions = (s.lokal c).regions ∧
      mapped.entries = space.entries ++
        (List.range ((row.window.bis - row.window.von) / target.seitengranule)).map
          (fun i => (virt / target.seitengranule + i,
            ⟨row.window.von / target.seitengranule + i, rights, space.generation, .device⟩))

def MapDeviceJointAussage : Prop :=
  MemErfuellbarNach .mapSpace fun «prefix» op =>
    ∃ tables virt endpoint rights, «prefix» = [.newSpace tables] ∧
      op = .mapDevice 0 virt endpoint rights

def MapDeviceRunAussage : Prop :=
  ∀ {k code start hw t s next trace sp virt endpoint rights},
    let E := memProgram k code
    E.system.ImplErreichbar (I.startzustand E start).2 s →
    E.system.kopf s entryContext = some (.mapDevice sp virt endpoint rights) →
    ImplSchritt memSetup E.system k hw t s (.kontext entryContext (), trace) next →
    ∃ row, k.plattform.geraet endpoint = some row ∧ k.enthaelt (.endpoint endpoint) ∧
      row.bus = .mmio ∧ row.window.seiten k.plattform.ziel ∧
      (next.lokal entryContext).result = some .mapped

def MapDeviceAussage : Prop :=
  MapDeviceOriginAussage ∧ MapDeviceMeaningAussage ∧ MapDeviceRunAussage ∧ MapDeviceJointAussage

def mapDeviceCoreSchema : RegistrySchema ``MemInstruction.mapDevice :=
  ⟨.core, {
    realization := .core MapDeviceOriginAussage
    acceptanceRule := MemAnnahmeAussage .mapSpace ∧ MapDeviceMeaningAussage
    idealRule := MemIdealAussage .mapSpace
    unitsAndCommutation := MemEinheitAussage .mapSpace
    implementationRule := MemImplAussage .mapSpace
    preservation := MemErhaltungAussage .mapSpace ∧ MemRegelSicherAussage .mapSpace ∧
      MapDeviceRunAussage ∧ ∀ k sp virt endpoint rights,
        let op := MemInstruction.mapDevice sp virt endpoint rights
        Sicherheit.RegelAntwortSicher (memSafetyUnit k op) op
    jointlySatisfiable := MapDeviceJointAussage }⟩

def MapDeviceCoreAussage : Prop :=
  MapDeviceAussage ∧ Nonempty (RegistryEntry ``MemInstruction.mapDevice mapDeviceCoreSchema)

def ProtectJointAussage : Prop :=
  MemErfuellbarNach .protectSpace fun «prefix» op =>
    ∃ tables virt frames original narrowed pages,
      «prefix» = [.newSpace tables, .mapSpace 0 virt frames original] ∧
      op = .protectSpace 0 virt pages narrowed

def UnmapJointAussage : Prop :=
  MemErfuellbarNach .unmapSpace fun «prefix» op =>
    ∃ tables virt frames rights pages,
      «prefix» = [.newSpace tables, .mapSpace 0 virt frames rights] ∧ op = .unmapSpace 0 virt pages

def FlushJointAussage : Prop :=
  MemErfuellbarNach .flushSpace fun «prefix» op =>
    ∃ tables virt frames rights pages name,
      «prefix» = [.newSpace tables, .mapSpace 0 virt frames rights, .unmapSpace 0 virt pages, .bindToken name] ∧
      op = .flushSpace name

/-- **Joint satisfiability of the completion of a narrowing.** Unlike the release of an unmapped range,
    the prefix here creates a space, maps a frame with rights, performs the staged `protect` that narrows
    the table and records a pending token (`nurRechte = true`), then binds that token. In the reached state
    `flushSpace` of the bound token completes the narrowing with `.protected`, and no pending token covers
    any page of the range any more. The prefix is reachable through the ideal rules of `memProgram`.
    Its cache remains empty. A loaded concrete run additionally waits for the handlers of all
    physical cores before the same table and cache check. -/
def FlushNarrowJointAussage : Prop :=
  ∃ (k : Katalog) (scope : MemScope) (tree : MemTree .flushSpace) (op : MemInstruction)
    (env : Katalog.Umgebung) (start : AussenStart) (text : RawText) («prefix» : List MemInstruction)
    (s : MemState) (next : MemFrame) (token : Zuruecknahme),
    let E := memProgram k («prefix» ++ [op])
    (∃ tables virt frames rights pages narrowed name,
      «prefix» = [.newSpace tables, .mapSpace 0 virt frames rights,
        .protectSpace 0 virt pages narrowed, .bindToken name] ∧ op = .flushSpace name) ∧
    Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    (scope.regionen.map Subtype.val).Nodup ∧ (scope.raeume.map Subtype.val).Nodup ∧
    (scope.marken.map Subtype.val).Nodup ∧
    BezeichnetMem k scope text (memUnit k op) .flushSpace ∧ MemParse text tree ∧
    elaborateMem scope tree = some op ∧
    E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.kopf s entryContext = some op ∧
    op.evaluate k.plattform.ziel s entryContext = some next ∧
    token.nurRechte = true ∧ token ∈ (s.lokal entryContext).verengt ∧
    next.result = some .«protected» ∧ token ∉ next.verengt ∧
    (∀ t ∈ next.verengt, ∀ pg, token.contains pg → ¬ t.contains pg) ∧
    E.system.ISchritt entryContext s () [op.schrittPlan s entryContext] (next.advance entryContext s) ∧
    E.system.ImplSchritt entryContext s () [op.schrittPlan s entryContext] (next.advance entryContext s)

/-- **Joint satisfiability of the completion of a narrowing with a wider cached cell.** The prefix
    creates a space, maps a frame with `[read, write]`, fills a translation of the page into the cache,
    performs the staged `protect` down to `[read]` and binds the pending token. In the reached state a
    wider cell is cached, so `flushSpace` is refused. After a `tlbVerdraengen` step drops that cell the
    same `flushSpace` completes the narrowing with `.protected` and no pending token covers the range.
    The whole run is reachable through real steps of `memProgram` (`System.IErreichbar.schritt`); no state
    is built by hand. This is the wider-cache counterpart of `FlushNarrowJointAussage`, whose cache is
    empty throughout (THEOREM-MAP §219). -/
def FlushNarrowWideJointAussage : Prop :=
  ∃ (k : Katalog) (scope : MemScope) (tree : MemTree .flushSpace) (op evict : MemInstruction)
    (env : Katalog.Umgebung) (start : AussenStart) (text : RawText)
    (tables virt frames pages core sp page : Nat) (rights narrowed : List Speicherdienst)
    (name : Identifier) («prefix» : List MemInstruction)
    (s s' : MemState) (next : MemFrame) (token : Zuruecknahme),
    let E := memProgram k («prefix» ++ [evict, op])
    «prefix» = [.newSpace tables, .mapSpace 0 virt frames rights,
      .tlbFuellen core sp page, .protectSpace 0 virt pages narrowed, .bindToken name] ∧
    rights = [.read, .write] ∧ narrowed = [.read] ∧
    evict = .tlbVerdraengen core sp page ∧ op = .flushSpace name ∧
    Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    (scope.regionen.map Subtype.val).Nodup ∧ (scope.raeume.map Subtype.val).Nodup ∧
    (scope.marken.map Subtype.val).Nodup ∧
    BezeichnetMem k scope text (memUnit k op) .flushSpace ∧ MemParse text tree ∧
    elaborateMem scope tree = some op ∧
    E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.kopf s entryContext = some evict ∧
    (∃ zelle, zelle ∈ (s.lokal entryContext).tlb.zellen ∧ zelle.raum = sp ∧
      pageRange (virt / k.plattform.ziel.seitengranule) pages zelle.seite ∧
      ∃ right ∈ zelle.eintrag.rights, right ∉ narrowed) ∧
    (∃ space, (s.lokal entryContext).spaces[token.raum]? = some space ∧
      ((s.lokal entryContext).marken.find? (fun p => p.1.val == name.val)).map Prod.snd = some token ∧
      ¬ (s.lokal entryContext).tlb.NichtBreiter space token.raum token.seite token.seiten) ∧
    token.nurRechte = true ∧ token ∈ (s.lokal entryContext).verengt ∧
    op.evaluate k.plattform.ziel s entryContext = none ∧
    E.system.IErreichbar (I.startzustand E start).2 s' ∧ E.system.kopf s' entryContext = some op ∧
    op.evaluate k.plattform.ziel s' entryContext = some next ∧
    next.result = some .«protected» ∧ token ∉ next.verengt ∧
    (∀ t ∈ next.verengt, ∀ pg, token.contains pg → ¬ t.contains pg) ∧
    E.system.ISchritt entryContext s' () [op.schrittPlan s' entryContext] (next.advance entryContext s') ∧
    E.system.ImplSchritt entryContext s' () [op.schrittPlan s' entryContext] (next.advance entryContext s')

def ActivateJointAussage : Prop :=
  MemErfuellbarNach .activateSpace fun «prefix» op =>
    ∃ tables, «prefix» = [.newSpace tables] ∧ op = .activateSpace 0

/-- Host activation is refused for the fresh slot of a successful, reachable guest-space creation. -/
def GuestSpaceHostIsolationErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (code : List MemInstruction) (start : AussenStart) (s : MemState)
    (slot : Nat) (space : Adressraum),
    let E := memProgram k code
    E.system.IErreichbar (I.startzustand E start).2 s ∧
    (s.lokal entryContext).spaces[slot]? = some space ∧ space.guestPhysical = true ∧
    (MemInstruction.activateSpace slot).evaluate k.plattform.ziel s entryContext = none

def MeaningAussageMem : MemForm → Prop
  | .regionAt => RegionAtMeaningAussage
  | .splitAt => SplitAtMeaningAussage
  | .splitPages => SplitPagesMeaningAussage
  | .merge => MergeMeaningAussage
  | .newSpace => NewSpaceMeaningAussage
  | .mapSpace =>
    MapMeaningAussage ∧ MapKindMeaningAussage ∧ MapDeviceOriginAussage ∧
      MapDeviceMeaningAussage ∧ MapDeviceRunAussage
  | .protectSpace => ProtectMeaningAussage
  | .unmapSpace => UnmapMeaningAussage
  | .flushSpace => FlushMeaningAussage
  | .activateSpace => ActivateMeaningAussage
  | .newGuestSpace => NewGuestSpaceMeaningAussage ∧ GuestSpaceHostIsolationAussage
  | .vmNew => VmNewMeaningAussage ∧ VmNewRunAussage
  | .vmVcpu => VmVcpuMeaningAussage
  | .newIoSpace => NewIoSpaceMeaningAussage ∧ NewIoSpaceReservationAussage
  | .ioGroupOf => IoGroupOfMeaningAussage ∧ IoGroupAuthorityAussage ∧ IoGroupContinuationAussage
  | .attachIoGroup => AttachIoGroupMeaningAussage ∧ AttachIoGroupRoutingAussage
  | .dmaFaultEntry => DmaFaultEntryMeaningAussage ∧ DmaFaultEntryDeliveryAussage
  | .deviceAt => DeviceAtMeaningAussage
  | .unmapIoSpace => UnmapIoSpaceMeaningAussage
  | .flushIoSpace => FlushIoSpaceMeaningAussage

def JointAussageMem : MemForm → Prop
  | .mapSpace => MapJointAussage ∧ MapUncachedJointAussage ∧ MapDeviceJointAussage
  | .protectSpace => ProtectJointAussage
  | .unmapSpace => UnmapJointAussage
  | .flushSpace => FlushJointAussage ∧ FlushNarrowJointAussage ∧ FlushNarrowWideJointAussage
  | .activateSpace => ActivateJointAussage
  | .newGuestSpace => MemErfuellbarAussage .newGuestSpace ∧ GuestSpaceHostIsolationErfuellbarAussage
  | .vmNew => VmNewJointAussage
  | .vmVcpu => VmVcpuJointAussage
  | .ioGroupOf => IoGroupOfJointAussage
  | .attachIoGroup => AttachIoGroupJointAussage
  | .dmaFaultEntry => DmaFaultEntryJointAussage
  | .unmapIoSpace => UnmapIoSpaceJointAussage
  | .flushIoSpace => FlushIoSpaceJointAussage
  | form => MemErfuellbarAussage form

def SplitAtAussage : Prop :=
  memObligationsKern .splitAt ∧ SplitAtMeaningAussage ∧ MemErfuellbarAussage .splitAt

def RegionAtErfuellbarAussage : Prop := MemErfuellbarAussage .regionAt

/-- An occurrence whose run-time values lie outside the held region keeps the regions and forwards
    to the handler. This is the separate joint-satisfiability instance of the failure branch. -/
def RegionAtElseAussage : Prop :=
  ∃ (target : ZielDaten) (s : MemState) (c : Kontext) (slot aSlot nSlot handler : Nat)
    (region : MemRegion) (a n : Nat),
    heldMemRegion target s c slot = some region ∧
    (s.lokal c).values aSlot = some a ∧ (s.lokal c).values nSlot = some n ∧
    ¬ (region.extent.von ≤ a ∧ a + n ≤ region.extent.bis) ∧
    ∃ next, (MemInstruction.selectRegion slot aSlot nSlot handler).evaluate target s c = some next ∧
      next.regions = (s.lokal c).regions ∧ next.result = some (.outside handler) ∧
      next.regionContinuation = some handler

/-- An unwritten value slot is a failed run-time check: it takes the same else channel, never a halt. -/
def RegionAtMissingValueElseAussage : Prop :=
  ∃ (target : ZielDaten) (s : MemState) (c : Kontext) (slot aSlot nSlot handler : Nat)
    (region : MemRegion),
    heldMemRegion target s c slot = some region ∧
    ((s.lokal c).values aSlot = none ∨ (s.lokal c).values nSlot = none) ∧
    ∃ next, (MemInstruction.selectRegion slot aSlot nSlot handler).evaluate target s c = some next ∧
      next.regions = (s.lokal c).regions ∧ next.result = some (.outside handler) ∧
      next.regionContinuation = some handler

def RegionAtAussage : Prop :=
  memObligationsKern .regionAt ∧ RegionAtMeaningAussage ∧ SetValueMeaningAussage ∧
    RegionAtErfuellbarAussage ∧ RegionAtElseAussage ∧ RegionAtMissingValueElseAussage

def SplitPagesAussage : Prop :=
  memObligationsKern .splitPages ∧ SplitPagesMeaningAussage ∧ MemErfuellbarAussage .splitPages

def MergeAussage : Prop :=
  memObligationsKern .merge ∧ MergeMeaningAussage ∧ MemErfuellbarAussage .merge

def NewSpaceAussage : Prop :=
  memObligationsKern .newSpace ∧ NewSpaceMeaningAussage ∧ MemErfuellbarAussage .newSpace

def MapAussage : Prop := memObligationsKern .mapSpace ∧ MapMeaningAussage ∧ MapJointAussage
def MapKindAussage : Prop := MapKindMeaningAussage ∧ MapUncachedJointAussage
def ProtectAussage : Prop := memObligationsKern .protectSpace ∧ ProtectMeaningAussage ∧ ProtectJointAussage
def UnmapAussage : Prop := memObligationsKern .unmapSpace ∧ UnmapMeaningAussage ∧ UnmapJointAussage
def FlushAussage : Prop := memObligationsKern .flushSpace ∧ FlushMeaningAussage ∧ FlushJointAussage
def ActivateAussage : Prop := memObligationsKern .activateSpace ∧ ActivateMeaningAussage ∧ ActivateJointAussage

def NewGuestSpaceAussage : Prop :=
  memObligationsKern .newGuestSpace ∧ NewGuestSpaceMeaningAussage ∧
    GuestSpaceHostIsolationAussage ∧ MemErfuellbarAussage .newGuestSpace ∧
    GuestSpaceHostIsolationErfuellbarAussage

def NewGuestSpaceOriginAussage : Prop :=
  ∀ (form : MemForm) (target : ZielDaten) (scope : MemScope) (tree : MemTree form) (slot : Nat),
    elaborateMemAt target scope tree = some (.newGuestSpace slot) →
    ∃ table, ∃ eq : form = .newGuestSpace,
      (eq ▸ tree) = MemTree.newGuestSpace table ∧ scope.slotRegion table = some slot

def statementsMem (constructor : Lean.Name) (form : MemForm) : RegistryStatements constructor .surface where
  realization := .surface (MemParseAussage form ∧ MemInversionAussage form ∧
    MemEindeutigAussage form ∧ MemDruckAussage form)
    (MemElaboriertAussage form) (MemRealisiertAussage form)
  acceptanceRule := MemAnnahmeAussage form ∧ MemAussenLokalAussage form ∧ MeaningAussageMem form
  idealRule := MemIdealAussage form
  unitsAndCommutation := MemEinheitAussage form
  implementationRule := MemImplAussage form
  preservation := MemErhaltungAussage form ∧ MemFortschrittAussage form ∧
    MemRegelSicherAussage form ∧ MemRegelAntwortSicherAussage form ∧ MemKostenAussage form ∧
    MemSchrankenAussage ∧ MemEtikettenAussage ∧ MemFlussAussage
  jointlySatisfiable := JointAussageMem form

def schemaMem (constructor : Lean.Name) : RegistrySchema constructor :=
  let form := if constructor == ``MemTree.regionAt then MemForm.regionAt
    else if constructor == ``MemTree.splitAt then MemForm.splitAt
    else if constructor == ``MemTree.splitPages then MemForm.splitPages
    else if constructor == ``MemTree.merge then MemForm.merge
    else if constructor == ``MemTree.newSpace then MemForm.newSpace
    else if constructor == ``MemTree.mapSpace then MemForm.mapSpace
    else if constructor == ``MemTree.protectSpace then MemForm.protectSpace
    else if constructor == ``MemTree.unmapSpace then MemForm.unmapSpace
    else if constructor == ``MemTree.flushSpace then MemForm.flushSpace
    else if constructor == ``MemTree.newGuestSpace then MemForm.newGuestSpace
    else if constructor == ``MemTree.vmNew then MemForm.vmNew
    else if constructor == ``MemTree.vmVcpu then MemForm.vmVcpu
    else if constructor == ``MemTree.newIoSpace then MemForm.newIoSpace
    else if constructor == ``MemTree.ioGroupOf then MemForm.ioGroupOf
    else if constructor == ``MemTree.attachIoGroup then MemForm.attachIoGroup
    else if constructor == ``MemTree.dmaFaultEntry then MemForm.dmaFaultEntry
    else if constructor == ``MemTree.deviceAt then MemForm.deviceAt
    else if constructor == ``MemTree.unmapIoSpace then MemForm.unmapIoSpace
    else if constructor == ``MemTree.flushIoSpace then MemForm.flushIoSpace
    else MemForm.activateSpace
  ⟨.surface, statementsMem constructor form⟩

def newGuestSpaceCoreSchema : RegistrySchema ``MemInstruction.newGuestSpace :=
  let surface := statementsMem ``MemTree.newGuestSpace .newGuestSpace
  ⟨.core, {
    realization := .core NewGuestSpaceOriginAussage
    acceptanceRule := surface.acceptanceRule
    idealRule := surface.idealRule
    unitsAndCommutation := surface.unitsAndCommutation
    implementationRule := surface.implementationRule
    preservation := surface.preservation
    jointlySatisfiable := surface.jointlySatisfiable }⟩

def NewGuestSpaceCoreAussage : Prop :=
  NewGuestSpaceAussage ∧ Nonempty (RegistryEntry ``MemInstruction.newGuestSpace newGuestSpaceCoreSchema)

def vmNewCoreSchema : RegistrySchema ``MemInstruction.vmNew :=
  let surface := statementsMem ``MemTree.vmNew .vmNew
  ⟨.core, {
    realization := .core VmNewOriginAussage
    acceptanceRule := surface.acceptanceRule
    idealRule := surface.idealRule
    unitsAndCommutation := surface.unitsAndCommutation
    implementationRule := surface.implementationRule
    preservation := surface.preservation
    jointlySatisfiable := surface.jointlySatisfiable }⟩

def VmNewCoreAussage : Prop :=
  Nonempty (RegistryEntry ``MemInstruction.vmNew vmNewCoreSchema)

def vmVcpuCoreSchema : RegistrySchema ``MemInstruction.vmVcpu :=
  let surface := statementsMem ``MemTree.vmVcpu .vmVcpu
  ⟨.core, {
    realization := .core VmVcpuOriginAussage
    acceptanceRule := surface.acceptanceRule
    idealRule := surface.idealRule
    unitsAndCommutation := surface.unitsAndCommutation
    implementationRule := surface.implementationRule
    preservation := surface.preservation
    jointlySatisfiable := surface.jointlySatisfiable }⟩

def VmVcpuCoreAussage : Prop :=
  Nonempty (RegistryEntry ``MemInstruction.vmVcpu vmVcpuCoreSchema)

end Gabbro.Core.Ast.LowLevel
