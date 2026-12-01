module

public import Core.Ast.LowLevel.Mem.Syntax
public import Core.Ast.LowLevel.Mem.DeviceWindow
public import Core.Maschine.Start
public import Core.Katalog.Iommu
public import Core.Katalog.VirtNested

@[expose] public section

namespace Gabbro.Core.Katalog

/-- The token of a narrowing of rights: nothing is unmapped, so it owns no frames. -/
def Zuruecknahme.verengung (raum seite seiten generation : Nat) : Zuruecknahme :=
  ⟨raum, seite, seiten, generation, 0, true⟩

def Zuruecknahme.contains (token : Zuruecknahme) (page : Nat) : Prop :=
  token.seite ≤ page ∧ page < token.seite + token.seiten

instance (token : Zuruecknahme) (page : Nat) : Decidable (token.contains page) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Zuruecknahme.frames (token : Zuruecknahme) (granule : Nat) : Strecke :=
  ⟨token.frameBasis * granule, (token.frameBasis + token.seiten) * granule⟩

end Gabbro.Core.Katalog

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Partitioning a live grant changes its local extent, while preserving the
    authorities that back every byte. Slots are appended and never reused. -/
structure MemRegion where
  extent : Strecke
  backing : List Griff
  deriving DecidableEq

structure Adressraum where
  tabellen : Strecke
  entries : List (Nat × Seiteneintrag)
  generation : Nat
  ausstehend : List Zuruecknahme
  /-- A stage-two table cannot be installed as the host's active translation space. -/
  guestPhysical : Bool

def Adressraum.abbildung (space : Adressraum) (page : Nat) : Option Seiteneintrag :=
  (space.entries.find? (fun entry => entry.1 == page)).map Prod.snd

def Adressraum.Wohlgeformt (z : ZielDaten) (space : Adressraum) : Prop :=
  space.tabellen.seiten z ∧ (space.entries.map Prod.fst).Nodup ∧
  ∀ entry ∈ space.entries,
    z.virtuell (entry.1 * z.seitengranule) ∧
    (entry.2.frame + 1) * z.seitengranule ≤ 2 ^ z.physicalBits ∧
    entry.2.rights ≠ [] ∧ entry.2.generation ≤ space.generation ∧
    ∀ token ∈ space.ausstehend, ¬ token.contains entry.1

instance (z : ZielDaten) (space : Adressraum) : Decidable (space.Wohlgeformt z) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure MemScope where
  regionen : List Identifier
  raeume : List Identifier
  marken : List Identifier
  deviceWindows : List (Identifier × Endpunkt) := []
  vmNames : List Identifier := []
  ioDevices : List (Identifier × Objekt) := []
  ioHandlers : List (Identifier × Nat) := []
  ioGroupNames : List (Identifier × Nat) := []
  ioSpaceNames : List Identifier := []
  ioFaultBody : Option Nat := none
  /-- Integer value slots by source name. The elaborator resolves a name to its slot; the
      value itself is a run-time entry of the acting frame's `values`. -/
  valueSlots : List Identifier := []

def MemScope.deviceEndpoint (scope : MemScope) (name : Identifier) : Option Endpunkt :=
  (scope.deviceWindows.find? (fun binding => binding.1.val == name.val)).map Prod.snd

def MemScope.slotRegion (scope : MemScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.regionen.map Subtype.val)

def MemScope.slotRaum (scope : MemScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.raeume.map Subtype.val)

def MemScope.slotMarke (scope : MemScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.marken.map Subtype.val)

def MemScope.slotVm (scope : MemScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.vmNames.map Subtype.val)

/-- Resolve an integer local to its run-time value slot, in the style of the other scope lookups. -/
def MemScope.valueSlot (scope : MemScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.valueSlots.map Subtype.val)

def MemScope.ioDevice (scope : MemScope) (name : Identifier) : Option Objekt :=
  (scope.ioDevices.find? (fun p => p.1.val == name.val)).map Prod.snd

def MemScope.ioHandler (scope : MemScope) (name : Identifier) : Option Nat :=
  (scope.ioHandlers.find? (fun p => p.1.val == name.val)).map Prod.snd

def MemScope.ioGroup (scope : MemScope) (name : Identifier) : Option Nat :=
  (scope.ioGroupNames.find? (fun p => p.1.val == name.val)).map Prod.snd

def MemScope.ioSpace (scope : MemScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.ioSpaceNames.map Subtype.val)

/-- Copy progress belongs to the initiating frame until the checked success or fault edge. -/
inductive GuestCopyProgress where
  | reading (snapshotRev : List UInt8)
  | writing (offset : Nat) (snapshot : List UInt8)

/-- Linear authority over one device window. The register layout is a name; the catalogue identity is
    `none` because a computed address brings no named row. `source` is the device-space slot the
    window came from, so ending the device can merge it back. -/
structure MemDevice where
  window : Strecke
  layout : Identifier
  identity : Option Nat := none
  source : Nat

inductive MemResult where
  | partition (left right : MemRegion)
  | merged (region : MemRegion)
  | space (id : Nat)
  | mapped
  | «protected»
  | pending (token : Zuruecknahme)
  | frames (extent : Strecke)
  | activated
  | vm (id : Nat)
  | virtUnsupported
  | vcpu (vm id : Nat)
  | vmExit (reason : VirtExit)
  | ioSpace (slot : Nat)
  | ioGroup (id : Nat)
  | ioNotIsolated (handler : Nat)
  | ioAttached (group domain : Nat)
  | ioFaultDeclared (entry : Nat)
  | ioFault (info : IommuFaultInfo)
  | virtualInterruptQueued (vm vcpu : Nat) (vector : UInt32)
  | vmCopyRunning (site : Nat) (progress : GuestCopyProgress)
  | vmCopied
  | vmCopyFault
  | selected (before selected after : MemRegion)
  | outside (handler : Nat)
  | device (device : MemDevice)
  | vmDeviceAssigned (device : Objekt) (vm : Nat)

structure VirtVcpu where
  id : Nat
  pc : Nat
  sp : Nat := 0
  flags : Nat := 0
  width : Nat
  privilege : Stufe := .system
  registers : List (String × Nat)
  pendingInterrupts : List UInt32 := []

/-- The child register file and translation view belong to one guest hypervisor. -/
structure NestedGuestCpu where
  cpu : VirtVcpu
  table : NestedGuestTable

inductive NestedGuestExit where
  | operation (reason : VirtExit)
  | memory (address : Nat) (right : Speicherdienst) (fault : MmuFehler)

inductive NestedGuestControl where
  | hypervisor (child : Option NestedGuestCpu) (lastExit : Option NestedGuestExit)
  | guest (child : NestedGuestCpu)

/-- Resolve the slot again at entry to obtain the current table view. -/
structure MemVm where
  space : Nat
  config : VirtConfig
  vcpus : List VirtVcpu := []
  nested : List (Nat × NestedGuestControl) := []

/-- The virtualization observation supplied to the machine by the selected hardware row. -/
structure MemVirtHost where
  coreCount : Nat
  supports : Nat → VirtConfig → Bool

def MemVirtHost.ofUnit (h : Umgebung) (u : VirtUnit) : MemVirtHost :=
  ⟨h.kernzahl, u.supports⟩

/-- One translation a core holds cached: the core, the space and the virtual page it translates, and
    the table entry it copied. Hardware drops and refills cells on its own; the language owns the
    invalidation protocol and the reuse of frames. -/
structure TlbZelle where
  kern : Nat
  raum : Nat
  seite : Nat
  eintrag : Seiteneintrag
  deriving DecidableEq, Repr

/-- The translations cached on every core of the spaces of one frame. The list is finite, so "no core
    caches a page of this range" is decidable; a core may hold several cells for one page. -/
structure TranslationCache where
  zellen : List TlbZelle := []

def TranslationCache.Haelt (cache : TranslationCache) (core space page : Nat)
    (entry : Seiteneintrag) : Prop :=
  (⟨core, space, page, entry⟩ : TlbZelle) ∈ cache.zellen

/-- A core takes a translation into its cache. -/
def TranslationCache.fill (cache : TranslationCache) (zelle : TlbZelle) : TranslationCache :=
  ⟨zelle :: cache.zellen⟩

structure ShootdownAck where
  core : Nat
  id : Nat × Nat
  site : Nat
  token : Zuruecknahme

structure MemFrame where
  pc : Nat := 0
  regions : List (Option MemRegion) := []
  result : Option MemResult := none
  spaces : List Adressraum := []
  tlb : TranslationCache := {}
  active : Option Nat := none
  marken : List (Identifier × Zuruecknahme) := []
  /-- The narrowings of rights whose shootdown is still running: the table is already narrow, cores may
      still cache a wider translation. At most one token covers a page. -/
  verengt : List Zuruecknahme := []
  /-- The loader selects the rows for device windows and virtualization. -/
  deviceCatalogue : Option Katalog := none
  virtHost : Option (Nat × MemVirtHost) := none
  vms : List MemVm := []
  /-- Physical cores supplied by the catalogue at concrete load. -/
  physicalCores : Option Nat := none
  /-- The next physical core to notify at the current flush site. -/
  shootdownSent : Nat := 0
  /-- The delivery identities acknowledged at the current flush site, by physical core. -/
  shootdownAcks : List ShootdownAck := []
  /-- The original loader extents, indexed by the permanent booking objects. -/
  arrivalRegions : List Strecke := []
  /-- Device roots have their own namespace and never enter the CPU's table projection. -/
  ioSpaces : List Adressraum := []
  ioLoad : Option IommuLoad := none
  ioGroups : List Nat := []
  ioAttachments : List IoAttachment := []
  ioFaultEntry : Option Nat := none
  ioFaultPayload : Option (Nat × Nat) := none
  /-- Integer values written at run time. A computed address or length names a slot here; the
      authority itself stays in `regions`, never in a number. -/
  values : Nat → Option Nat := fun _ => none
  /-- Held regions of class `device` handed over by the arrival contract. They never enter the
      RAM ledger, so the memory proofs cannot mistake them for a RAM grant. -/
  deviceRegions : List MemRegion := []
  /-- Source slots naming `deviceRegions`, in the same order. -/
  deviceSlots : List Nat := []

abbrev MemState := Zustand PUnit Nat UInt8 PUnit MemFrame PUnit

def shootdownVector : Nat := 0

def MemFrame.boundToken (frame : MemFrame) (name : Identifier) : Option Zuruecknahme :=
  (frame.marken.find? (fun p => p.1.val == name.val)).map Prod.snd

def MemFrame.hasAcknowledged (frame : MemFrame) (token : Zuruecknahme) (core : Nat) : Bool :=
  frame.shootdownAcks.any (fun ack => decide (ack.core = core ∧ ack.site = frame.pc ∧ ack.token = token))

def MemFrame.invalidate (frame : MemFrame) (core : Nat) (token : Zuruecknahme) : TranslationCache :=
  ⟨frame.tlb.zellen.filter fun cell =>
    !decide (cell.kern = core ∧ cell.raum = token.raum ∧ token.contains cell.seite)⟩

def memDeliveredSend (s : MemState) (id : Nat × Nat) : Option SoftwareUnterbrechung := do
  let receipt ← s.zustellungen.find? (fun delivery => delivery.id == id)
  receipt.software

/-- The receipt refers to the exact external interrupt selection. A different
    interrupt on the same vector and a software delivery have separate origins. -/
def memDeliveredIoFault (s : MemState) (id : Nat × Nat) : Option IoPendingFault := do
  let receipt ← s.zustellungen.find? (fun delivery => delivery.id == id)
  let none := receipt.software | none
  let bus ← s.iommu
  let event ← bus.notifications.find? (fun event => event.1 == id)
  if event.2.request.epoch = s.epoche then some event.2 else none

instance (left right : Strecke) : Decidable (left.getrennt right) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Every active mapping and every pending shootdown reserves its physical
    frames, across all spaces. Thus a different virtual address cannot reuse
    pages that still have a stale translation. -/
def Adressraum.unreserved (space : Adressraum) (granule : Nat) (extent : Strecke) : Bool :=
  decide (extent.getrennt space.tabellen) &&
  space.entries.all (fun (_, entry) =>
    decide (extent.getrennt ⟨entry.frame * granule, (entry.frame + 1) * granule⟩)) &&
  space.ausstehend.all (fun token => decide (extent.getrennt (token.frames granule)))

def MemFrame.unreserved (frame : MemFrame) (granule : Nat) (extent : Strecke) : Bool :=
  (frame.spaces.all (·.unreserved granule extent)) &&
    (frame.ioSpaces.all (·.unreserved granule extent))

def MemRegion.live (region : MemRegion) (s : MemState) : Bool :=
  !region.backing.isEmpty && region.backing.all fun handle =>
    s.rechte.lebt handle.objekt && s.rechte.gen handle.objekt == handle.gen &&
    (match s.leihen handle.objekt with | .eigen => true | .verliehen _ => false)

def heldMemRegion (z : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat) : Option MemRegion := do
  let region ← (s.lokal c).regions[slot]?.join
  if region.live s && (s.lokal c).unreserved z.seitengranule region.extent then some region
  else none

/-- A held region of class `device`: named by one of the arrival contract's device-space slots and
    never in the RAM ledger. Its extent must stay free of installed mappings. -/
def heldDeviceSpaceIndex (z : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat) :
    Option (Nat × MemRegion) :=
  match (s.lokal c).deviceSlots.idxOf? slot with
  | none => none
  | some index =>
    match (s.lokal c).deviceRegions[index]? with
    | none => none
    | some region =>
      if (s.lokal c).unreserved z.seitengranule region.extent then some (index, region)
      else none

def heldDeviceSpace (z : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat) : Option MemRegion :=
  (heldDeviceSpaceIndex z s c slot).map Prod.snd

instance (owner extent : Strecke) : Decidable (owner.enthaelt extent) :=
  inferInstanceAs (Decidable (_ ∧ _))

def MemFrame.covered (frame : MemFrame) (s : MemState) (extent : Strecke) : Bool :=
  frame.regions.any fun slot =>
    slot.any fun region => region.live s && decide (region.extent.enthaelt extent)

def MemFrame.coversMapping (frame : MemFrame) (z : ZielDaten) (s : MemState)
    (entry : Seiteneintrag) : Bool :=
  let extent : Strecke := ⟨entry.frame * z.seitengranule, (entry.frame + 1) * z.seitengranule⟩
  if entry.kind = .device then
    frame.deviceCatalogue.any fun k =>
      k.zeilen.any fun
        | .endpoint endpoint =>
          (k.deviceWindow endpoint).any fun window => decide (window.enthaelt extent)
        | .target | .cores | .interrupts | .mmu | .nativeFloat | .loader
        | .persistence | .dauer _ _ | .zufall _ | .virtUnit | .iommu | .os => false
  else frame.covered s extent

def Adressraum.Aktivierbar (space : Adressraum) (z : ZielDaten) (s : MemState) (c : Kontext) : Prop :=
  space.guestPhysical = false ∧ space.Wohlgeformt z ∧ (s.lokal c).covered s space.tabellen ∧
  space.entries.all fun (_, entry) => (s.lokal c).coversMapping z s entry

instance (space : Adressraum) (z : ZielDaten) (s : MemState) (c : Kontext) :
    Decidable (space.Aktivierbar z s c) :=
  inferInstanceAs (Decidable (_ ∧ _))

def MemFrame.bindMarke (frame : MemFrame) (name : Identifier) (token : Zuruecknahme) :
    Option MemFrame :=
  -- A token is pending if its table still carries it: a CPU space (a narrowing or a release)
  -- or a DMA space (a release whose IOTLB invalidation has not completed yet).
  if ((frame.spaces[token.raum]?.any (fun space =>
        decide (token ∈ space.ausstehend ∨ token ∈ frame.verengt)) = true ∨
      frame.ioSpaces[token.raum]?.any (fun ioSpace =>
        decide (token ∈ ioSpace.ausstehend)) = true) ∧
      frame.marken.all fun (other, bound) => decide (other.val ≠ name.val ∧ bound ≠ token)) then
    some { frame with marken := frame.marken ++ [(name, token)] }
  else none

end Gabbro.Core.Ast.LowLevel
