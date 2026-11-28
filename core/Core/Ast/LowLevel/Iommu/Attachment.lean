module

public import Core.Ast.LowLevel.Mem.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def IoAttachment.disjoint (next prior : IoAttachment) : Bool :=
  next.group.id != prior.group.id && next.domain != prior.domain &&
    next.group.requesters.all (fun requester =>
      prior.group.requesters.all (fun other => requester.id != other.id))

def MemFrame.attachReady (frame : MemFrame) (k : Katalog) (load : IommuLoad)
    (binding : IoAttachment) : Prop :=
  k.enthaelt .iommu ∧ binding.group.id ∈ frame.ioGroups ∧
    (binding.ats = true → binding.group.atsTrusted = true) ∧
    (binding.group.devices.all (· ∈ load.devices)) = true ∧
    frame.ioAttachments.all binding.disjoint = true

instance (frame : MemFrame) (k : Katalog) (load : IommuLoad) (binding : IoAttachment) :
    Decidable (frame.attachReady k load binding) := by
  unfold MemFrame.attachReady
  infer_instance

def MemFrame.bindIoGroup (frame : MemFrame) (binding : IoAttachment) : MemFrame :=
  { frame with
    result := some (.ioAttached binding.group.id binding.domain)
    ioAttachments := binding :: frame.ioAttachments }

/-- The host installs the requesters of one complete group together. ATS
    permission is taken from the same group descriptor as the requester IDs. -/
def MemFrame.attachIoGroup (frame : MemFrame) (groupId domain : Nat) (ats : Bool) :
    Option MemFrame := do
  let k ← frame.deviceCatalogue
  let load ← frame.ioLoad
  let _root ← frame.ioSpaces[domain]?
  let group ← load.topology.groups.find? fun candidate => candidate.id == groupId
  let attachment : IoAttachment := ⟨group, domain, ats⟩
  if frame.attachReady k load attachment then
    some (frame.bindIoGroup attachment)
  else none

theorem MemFrame.attachIoGroup_exact {frame next : MemFrame} {groupId domain : Nat} {ats : Bool} :
    frame.attachIoGroup groupId domain ats = some next ↔
      ∃ (k : Katalog) (load : IommuLoad) (root : Adressraum) (group : IommuGroup),
        frame.deviceCatalogue = some k ∧ frame.ioLoad = some load ∧ frame.ioSpaces[domain]? = some root ∧
        load.topology.groups.find? (fun candidate => candidate.id == groupId) = some group ∧
        frame.attachReady k load ⟨group, domain, ats⟩ ∧
        next = frame.bindIoGroup ⟨group, domain, ats⟩ := by
  unfold attachIoGroup
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k, catalogue, load, granted, root, reserved, group, discovered, evaluated⟩
    split at evaluated
    · rename_i ready
      exact ⟨k, load, root, group, catalogue, granted, reserved, discovered, ready,
        (Option.some.inj evaluated).symm⟩
    · cases evaluated
  · rintro ⟨k, load, root, group, catalogue, granted, reserved, discovered, ready, rfl⟩
    exact ⟨k, catalogue, load, granted, root, reserved, group, discovered, if_pos ready⟩

theorem MemFrame.attachIoGroup_frame {frame next : MemFrame} {groupId domain : Nat} {ats : Bool}
    (evaluated : frame.attachIoGroup groupId domain ats = some next) :
    next.tlb = frame.tlb ∧ next.spaces = frame.spaces ∧ next.verengt = frame.verengt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := attachIoGroup_exact.mp evaluated
  exact ⟨rfl, rfl, rfl⟩

/-- This is the table read by the unit for every transaction, including a
    transaction that supplies a PASID. A missing entry is a blocking domain. -/
def MemFrame.ioRoute (frame : MemFrame) (requester : IommuRequester) : Option IoAttachment :=
  frame.ioAttachments.find? fun binding => requester ∈ binding.group.requesters

end Gabbro.Core.Ast.LowLevel
