module

public import Core.Katalog.Auswahl
public import Core.Maschine.Kontext

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Requester identities are local to the selected unit. A shared requester
    belongs to one isolation group even when its transactions carry PASIDs. -/
structure IommuRequester where
  id : Nat
  pasid : Option Nat
  deriving DecidableEq

structure IommuAccess where
  device : Objekt
  requester : IommuRequester
  address : Nat
  right : Speicherdienst

inductive IommuFaultReason where
  | blockedRequester
  | missingRoot
  | absent
  | address
  | rights
  | booking

structure IommuFaultInfo where
  access : IommuAccess
  reason : IommuFaultReason

structure IommuGroup where
  id : Nat
  devices : List Objekt
  requesters : List IommuRequester
  atsTrusted : Bool

/-- The owner recorded before a group is handed to a VM. -/
def unassignedVmOwner : Gabbro.Core.Maschine.Kontext × Nat :=
  (Gabbro.Core.Maschine.Kontext.faden 0, 0)

structure IoAttachment where
  group : IommuGroup
  domain : Nat
  ats : Bool
  /-- The context and VM that own the group's requester identities. The default
      is the unassigned owner; assignment overwrites it for one attached group. -/
  owner : Gabbro.Core.Maschine.Kontext × Nat := unassignedVmOwner

def IoAttachment.disjoint (next prior : IoAttachment) : Bool :=
  next.group.id != prior.group.id && next.domain != prior.domain &&
    next.group.requesters.all (fun requester =>
      prior.group.requesters.all (fun other => requester.id != other.id))

/-- A table walk retains the route and exact entry that authorized the byte. -/
structure IoTranslation where
  binding : IoAttachment
  entry : Seiteneintrag
  physical : Nat

/-- The same walk is used on a software table and on the visibility snapshot
    of a controller. In either case the incoming PASID selects the route. -/
def translateIoByte (route : IommuRequester → Option IoAttachment)
    (table : Nat → Option (Nat → Option Seiteneintrag)) (z : ZielDaten)
    (access : IommuAccess) : Except IommuFaultReason IoTranslation := do
  let some binding := route access.requester | .error .blockedRequester
  if access.device ∉ binding.group.devices then .error .blockedRequester else
  let some root := table binding.domain | .error .missingRoot
  let some entry := root (access.address / z.seitengranule) | .error .absent
  let physical := entry.frame * z.seitengranule + access.address % z.seitengranule
  if 2 ^ z.physicalBits ≤ physical then .error .address
  else if access.right = .execute ∨ access.right ∉ entry.rights then .error .rights
  else .ok ⟨binding, entry, physical⟩

structure IommuTopology where
  groups : List IommuGroup

/-- The loader grants device capabilities independently of discovery. A
    context obtains a group handle only if it has every member capability. -/
structure IommuLoad where
  topology : IommuTopology
  devices : List Objekt

/-- The observations covered by the named hardware envelope at discovery.
    A peer path records a path that may communicate without a translation
    at this unit. Requester identities include the paths behind bridges. -/
structure IommuPaths where
  requester : Objekt → IommuRequester → Prop
  peer : Objekt → Objekt → Prop
  trustedAts : Objekt → Prop

def IommuTopology.groupOf (topology : IommuTopology) (device : Objekt) : Option IommuGroup :=
  topology.groups.find? (fun group => device ∈ group.devices)

def IommuLoad.grantedGroup (load : IommuLoad) (device : Objekt) : Option IommuGroup :=
  (load.topology.groupOf device).filter (fun group => group.devices.all (· ∈ load.devices))

/-- Topology is row evidence. Every requester of every member, every device
    sharing a requester, and every bypass peer remains in the same group. -/
def IommuDiscoveryAussage (k : Katalog) (paths : IommuPaths) (topology : IommuTopology) : Prop :=
  k.enthaelt .iommu ∧ (topology.groups.map IommuGroup.id).Nodup ∧
  ∀ group ∈ topology.groups,
    group.devices ≠ [] ∧ group.requesters ≠ [] ∧
    group.devices.Nodup ∧ group.requesters.Nodup ∧
    (∀ other ∈ topology.groups, other.id ≠ group.id →
      (∀ device ∈ group.devices, device ∉ other.devices) ∧
      (∀ requester ∈ group.requesters, ∀ peerRequester ∈ other.requesters,
        requester.id ≠ peerRequester.id)) ∧
    (∀ requester ∈ group.requesters, ∃ device ∈ group.devices, paths.requester device requester) ∧
    ∀ device ∈ group.devices,
      (∃ requester, paths.requester device requester) ∧
      (∀ requester, paths.requester device requester → requester ∈ group.requesters) ∧
      (∀ other, paths.peer device other ∨ paths.peer other device → other ∈ group.devices) ∧
      (∀ other requester peerRequester, paths.requester device requester →
        paths.requester other peerRequester →
        requester.id = peerRequester.id → other ∈ group.devices) ∧
      (group.atsTrusted = true → paths.trustedAts device)

/-- A loader supplies a topology only with evidence for the selected row.
    The stock of granted devices is a loader decision. -/
structure IommuDiscovery (k : Katalog) where
  paths : IommuPaths
  load : IommuLoad
  covered : IommuDiscoveryAussage k paths load.topology
  faultVector : Nat
  unitId : Nat := 0

end Gabbro.Core.Katalog
