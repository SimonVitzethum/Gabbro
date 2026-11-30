module

public import Core.Ast.LowLevel.Iommu.Assign.AssignVmDevice

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Assignment of a DMA capable device to a declared VM hands the attached group to that VM
    without changing translations or mappings. The statement is over the actual assignment
    evaluator: a successful evaluation resolves a concrete group binding and VM, installs that
    VM as the group's owner, records the assignment result and preserves the cache and spaces. -/
def AssignVmDeviceAussage : Prop :=
  ∀ {z : ZielDaten} {s : MemState} {c : Kontext} {device : Objekt} {vmId : Nat} {frame : MemFrame},
    evaluateAssignVmDevice z s c device vmId = some frame →
      ∃ (binding : IoAttachment) (vm : MemVm),
        (s.lokal c).ioAttachmentOfDevice device = some binding ∧
        (s.lokal c).vms[vmId]? = some vm ∧
        ({ binding with owner := (c, vmId) } : IoAttachment) ∈ frame.ioAttachments ∧
        frame.result = some (.vmDeviceAssigned device vmId) ∧
        frame.tlb = (s.lokal c).tlb ∧ frame.spaces = (s.lokal c).spaces

theorem assignVmDeviceAussage : AssignVmDeviceAussage := by
  intro z s c device vmId frame evaluated
  obtain ⟨k, load, vm, binding, _, _, _, _, vmFound, bindingFound, _, rfl⟩ :=
    evaluateAssignVmDevice_exact.mp evaluated
  refine ⟨binding, vm, bindingFound, vmFound, ?_, rfl, rfl, rfl⟩
  simp only [MemFrame.withIoOwner, List.mem_cons]
  exact Or.inl trivial

end Gabbro.Core.Ast.LowLevel
