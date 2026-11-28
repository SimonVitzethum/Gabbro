module

public import Core.Katalog.Auswahl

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

structure IommuFaultInfo where
  access : IommuAccess
  reason : IommuFaultReason

structure IommuGroup where
  id : Nat
  devices : List Objekt
  requesters : List IommuRequester
  atsTrusted : Bool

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
      (∀ requester ∈ group.requesters, ∀ alias ∈ other.requesters, requester.id ≠ alias.id)) ∧
    (∀ requester ∈ group.requesters, ∃ device ∈ group.devices, paths.requester device requester) ∧
    ∀ device ∈ group.devices,
      (∃ requester, paths.requester device requester) ∧
      (∀ requester, paths.requester device requester → requester ∈ group.requesters) ∧
      (∀ other, paths.peer device other ∨ paths.peer other device → other ∈ group.devices) ∧
      (∀ other requester alias, paths.requester device requester → paths.requester other alias →
        requester.id = alias.id → other ∈ group.devices) ∧
      (group.atsTrusted = true → paths.trustedAts device)

/-- A loader supplies a topology only with evidence for the selected row.
    The stock of granted devices is a loader decision. -/
structure IommuDiscovery (k : Katalog) where
  paths : IommuPaths
  load : IommuLoad
  covered : IommuDiscoveryAussage k paths load.topology
  faultVector : Nat

end Gabbro.Core.Katalog
