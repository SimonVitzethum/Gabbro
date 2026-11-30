module

public import Core.Ast.LowLevel.Iommu.AttachmentProof
public import Core.Ast.LowLevel.Mem.Proofs.Flush.Origins

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- The installed route carries the discovered isolation group and the loader's grants.
    The same descriptor covers ordinary requesters, PASIDs, and peers behind a bridge. -/
structure IommuGroupRoute {k : Katalog} (unit : IommuDiscovery k) (frame : MemFrame)
    (binding : IoAttachment) : Prop where
  loaded : frame.ioLoad = some unit.load
  discovered : binding.group ∈ unit.load.topology.groups
  attached : binding ∈ frame.ioAttachments
  root : ∃ space, frame.ioSpaces[binding.domain]? = some space
  granted : ∀ device ∈ binding.group.devices, device ∈ unit.load.devices
  routed : ∀ device ∈ binding.group.devices, ∀ requester,
    unit.paths.requester device requester → frame.ioRoute requester = some binding
  peers : ∀ device ∈ binding.group.devices, ∀ other,
    unit.paths.peer device other ∨ unit.paths.peer other device → other ∈ binding.group.devices
  aliases : ∀ device ∈ binding.group.devices, ∀ other requester otherRequester,
    unit.paths.requester device requester → unit.paths.requester other otherRequester →
    requester.id = otherRequester.id → other ∈ binding.group.devices
  trusted : binding.ats = true → ∀ device ∈ binding.group.devices, unit.paths.trustedAts device

def IommuGroupRouteAussage : Prop :=
  ∀ {k} (unit : IommuDiscovery k) (frame next : MemFrame) (group domain : Nat) (ats : Bool),
    frame.ioLoad = some unit.load → frame.attachIoGroup group domain ats = some next →
    ∃ binding, binding.group.id = group ∧ binding.domain = domain ∧ binding.ats = ats ∧
      IommuGroupRoute unit next binding

theorem iommuGroupRoute : IommuGroupRouteAussage := by
  intro k unit frame next id domain ats loaded evaluated
  obtain ⟨_, load, root, group, _, found, space, selected, ready, rfl⟩ :=
    MemFrame.attachIoGroup_exact.mp evaluated
  have same := Option.some.inj (found.symm.trans loaded)
  subst load
  have member := List.mem_of_find?_eq_some selected
  have identified : group.id = id := beq_iff_eq.mp
    (List.find?_some (p := fun candidate : IommuGroup => candidate.id == id) selected)
  have complete := unit.covered.2.2 group member
  refine ⟨⟨group, domain, ats, unassignedVmOwner⟩, identified, rfl, rfl, loaded, member, List.Mem.head _,
    ⟨root, space⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro device deviceMember
    exact decide_eq_true_eq.mp (List.all_eq_true.mp ready.2.2.2.1 device deviceMember)
  · intro device deviceMember requester path
    have known := (complete.2.2.2.2.2.2 device deviceMember).2.1 requester path
    simp only [MemFrame.ioRoute, MemFrame.bindIoGroup, List.find?_cons, decide_eq_true known]
  · intro device deviceMember other path
    exact (complete.2.2.2.2.2.2 device deviceMember).2.2.1 other path
  · intro device deviceMember other requester otherRequester path shared identity
    exact (complete.2.2.2.2.2.2 device deviceMember).2.2.2.1
      other requester otherRequester path shared identity
  · intro atsOn device deviceMember
    exact (complete.2.2.2.2.2.2 device deviceMember).2.2.2.2 (ready.2.2.1 atsOn)

/-- A real loaded run installs the group with ATS and exposes the PASID route at the
    immediate successor of the attachment cut. -/
def IommuGroupRouteJointAussage : Prop :=
  ∃ (k : Katalog) (unit : IommuDiscovery k) (h : Katalog.Umgebung) (code : List MemInstruction)
    (run : MemRun k code (iommu := some unit)) (cut group domain : Nat)
    (before after : MemState) (frame : MemFrame) (binding : IoAttachment) (device : Objekt)
    (requester : IommuRequester),
    Laeufe (memProgram k code (iommu := some unit)) h run ∧
    Annahme.Akzeptiert (memProgram k code (iommu := some unit)) ∧
    MemStepAt run cut before (.kontext entryContext (), ⟨[], []⟩) after ∧
    (memProgram k code (iommu := some unit)).system.kopf before entryContext =
      some (.attachIoGroup group domain true) ∧
    (before.lokal entryContext).ioLoad = some unit.load ∧
    (before.lokal entryContext).attachIoGroup group domain true = some frame ∧
    (before.lokal entryContext).ioRoute requester = none ∧ requester.pasid.isSome = true ∧
    unit.paths.requester device requester ∧ device ∈ binding.group.devices ∧
    IommuGroupRoute unit (after.lokal entryContext) binding ∧
    (after.lokal entryContext).ioRoute requester = some binding

end Gabbro.Core.Ast.LowLevel
