module

public import Core.Ast.LowLevel.Mem.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

def AttachIoGroupMeaningAussage : Prop :=
  ∀ target s c groupId domain ats next,
    (MemInstruction.attachIoGroup groupId domain ats).evaluate target s c = some next ↔
      ∃ k load root group,
        (s.lokal c).deviceCatalogue = some k ∧ (s.lokal c).ioLoad = some load ∧
        (s.lokal c).ioSpaces[domain]? = some root ∧
        load.topology.groups.find? (fun candidate => candidate.id == groupId) = some group ∧
        (s.lokal c).attachReady k load ⟨group, domain, ats, unassignedVmOwner⟩ ∧
        next = (s.lokal c).bindIoGroup ⟨group, domain, ats, unassignedVmOwner⟩

def AttachIoGroupRoutingAussage : Prop :=
  ∀ frame groupId domain ats next,
    MemFrame.attachIoGroup frame groupId domain ats = some next →
    ∃ group, group.id = groupId ∧
      (ats = true → group.atsTrusted = true) ∧
      (∀ requester ∈ group.requesters, next.ioRoute requester = some ⟨group, domain, ats, unassignedVmOwner⟩) ∧
      (∀ requester, requester ∉ group.requesters → next.ioRoute requester = frame.ioRoute requester) ∧
      (∀ prior ∈ frame.ioAttachments, group.id ≠ prior.group.id ∧ domain ≠ prior.domain ∧
        ∀ requester ∈ group.requesters, ∀ other ∈ prior.group.requesters, requester.id ≠ other.id) ∧
      ∀ otherGroup otherDomain otherAts, otherGroup = groupId ∨ otherDomain = domain →
        next.attachIoGroup otherGroup otherDomain otherAts = none

def AttachIoGroupOriginAussage : Prop :=
  ∀ (form : MemForm) k scope (tree : MemTree form) groupId domain ats,
    elaborateMemIn k scope tree = some (.attachIoGroup groupId domain ats) →
    ∃ group space policy, HEq tree (MemTree.attachIoGroup group space policy) ∧
      scope.ioGroup group = some groupId ∧ scope.ioSpace space = some domain ∧ ats = policy.getD false

def AttachIoGroupJointAussage : Prop :=
  ∀ policy : Option Bool,
  ∃ (k : Katalog) (discovery : IommuDiscovery k) (scope : MemScope) (tree : MemTree .attachIoGroup)
    (env : Katalog.Umgebung) (start : AussenStart) (setup : List MemInstruction)
    (before : MemState) (frame : MemFrame) (addressSpace groupId : Nat) (group : IommuGroup),
    let op := MemInstruction.attachIoGroup groupId addressSpace (policy.getD false)
    let E := memProgram k (setup ++ [op]) (iommu := some discovery)
    let after := op.interior frame entryContext before
    Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    MemParse tree.print tree ∧ elaborateMemIn k scope tree = some op ∧
    E.system.IErreichbar (I.startzustand E start).2 before ∧ E.system.kopf before entryContext = some op ∧
    op.evaluate k.plattform.ziel before entryContext = some frame ∧
    E.system.ISchritt entryContext before () [op.schrittPlan before entryContext] after ∧
    E.system.ImplSchritt entryContext before () [op.schrittPlan before entryContext] after ∧
    (before.lokal entryContext).ioRoute ⟨0, none⟩ = none ∧
    (after.lokal entryContext).ioRoute ⟨0, none⟩ = some ⟨group, addressSpace, policy.getD false, unassignedVmOwner⟩ ∧
    (after.lokal entryContext).ioRoute ⟨0, some 1⟩ = some ⟨group, addressSpace, policy.getD false, unassignedVmOwner⟩

def AttachIoGroupAussage : Prop :=
  memObligationsKern .attachIoGroup ∧ AttachIoGroupMeaningAussage ∧
    AttachIoGroupRoutingAussage ∧ AttachIoGroupOriginAussage ∧ AttachIoGroupJointAussage

end Gabbro.Core.Ast.LowLevel
