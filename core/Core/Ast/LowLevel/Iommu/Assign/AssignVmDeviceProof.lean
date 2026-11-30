module

public import Core.Ast.LowLevel.Mem.Enter.Program
public import Core.Ast.LowLevel.Iommu.DiscoveryReach
public import Core.Ast.LowLevel.Mem.Proofs.VirtNewReach

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- A concrete host can attach a DMA capable group, declare a VM and reach the
    assignment form; a second VM without a declaration takes the else channel.
    The premises of the meaning and refusal statements hold jointly. -/
def AssignVmDeviceJointAussage : Prop :=
  ∃ (device : Objekt) (group : IommuGroup) (binding : IoAttachment)
    (c : Kontext) (vm : MemVm) (s : MemState) (frame : MemFrame),
    let k := Plattform.x86_64.katalog
    let z := k.plattform.ziel
    let before := s.lokal c
    let load : IommuLoad := ⟨⟨[group]⟩, [device]⟩
    let host : MemVirtHost := ⟨1, fun _ _ => true⟩
    device ∈ group.devices ∧
    binding = ⟨group, 0, false, unassignedVmOwner⟩ ∧
    before.deviceCatalogue = some k ∧ before.ioLoad = some load ∧
    k.enthaelt .iommu ∧ k.enthaelt .virtUnit ∧
    group.id ∈ before.ioGroups ∧
    before.ioAttachmentOfDevice device = some binding ∧
    MemFrame.virtCoreReady s c = true ∧
    before.vms[0]? = some vm ∧ before.virtSupported z vm.config = true ∧
    evaluateAssignVmDevice z s c device 0 = some frame ∧
    frame.ioAttachmentOfDevice device = some { binding with owner := (c, 0) } ∧
    frame.result = some (.vmDeviceAssigned device 0) ∧
    evaluateAssignVmDevice z s c device 1 = none

theorem assignVmDevice_erfuellbar : AssignVmDeviceJointAussage := by
  let k := Plattform.x86_64.katalog
  let z := k.plattform.ziel
  let c : Kontext := .faden 0
  let device := exampleDevice
  let group := exampleGroup
  let binding : IoAttachment := ⟨group, 0, false, unassignedVmOwner⟩
  let load : IommuLoad := ⟨⟨[group]⟩, [device]⟩
  let host : MemVirtHost := ⟨1, fun _ _ => true⟩
  let vm : MemVm := { space := 0, config := VirtConfig.ofClauses z.physicalBits [] }
  let frame : MemFrame := {
    deviceCatalogue := some k
    ioLoad := some load
    ioGroups := [group.id]
    ioAttachments := [binding]
    vms := [vm]
    virtHost := some (0, host) }
  let core : KernZustand PUnit := ⟨some c, .hyper, (), fun _ => false, 0, false, []⟩
  let s : MemState := Zustand.start (fun _ => frame) (fun _ => .laeuft) (fun _ => core)
    { lebt := fun _ => true, gen := fun _ => 0 } (fun _ => 0) (PersistZustand.leer fun _ => 0)
  let next : MemFrame := frame.withIoOwner binding device 0 (c, 0)
  have member : device ∈ group.devices := List.mem_singleton_self _
  have catalogue : k.enthaelt .iommu := iommuSelected
  have virtual : k.enthaelt .virtUnit := virtSelected
  have found : (s.lokal c).ioAttachmentOfDevice device = some binding := by
    change frame.ioAttachmentOfDevice device = some binding
    simp only [MemFrame.ioAttachmentOfDevice, frame, List.find?_cons]
    rw [decide_eq_true member]
  have virtualReady : MemFrame.virtCoreReady s c = true := by
    simp only [MemFrame.virtCoreReady, s, Zustand.start, frame, Option.any_some]
    change decide (core.laeuft = some c ∧ core.stufe = .hyper) = true
    exact decide_eq_true ⟨rfl, rfl⟩
  have supported : (s.lokal c).virtSupported z vm.config = true := by
    change frame.virtSupported z vm.config = true
    unfold MemFrame.virtSupported
    have row : decide (k.plattform.ziel = z ∧ k.enthaelt .virtUnit) = true :=
      decide_eq_true ⟨rfl, virtual⟩
    have count : decide ((0 : Nat) < 1) = true := by decide
    simp only [frame, host, Option.any_some, row, count, Bool.and_self]
  have assignable : (s.lokal c).assignableIoDevice k device = true := by
    change frame.assignableIoDevice k device = true
    unfold MemFrame.assignableIoDevice
    have memLoad : decide (device ∈ load.devices) = true := decide_eq_true member
    have isSome : (frame.ioAttachmentOfDevice device).isSome = true := by
      rw [show frame.ioAttachmentOfDevice device = some binding from found]
      rfl
    simp only [frame, load, decide_eq_true catalogue, memLoad, isSome, Bool.and_self]
  have evaluated : evaluateAssignVmDevice z s c device 0 = some next :=
    evaluateAssignVmDevice_exact.mpr ⟨k, load, vm, binding, rfl, rfl, virtualReady,
      assignable, rfl, found, supported, rfl⟩
  have nextFound : next.ioAttachmentOfDevice device = some { binding with owner := (c, 0) } := by
    simp only [MemFrame.ioAttachmentOfDevice, MemFrame.withIoOwner, next, List.find?_cons]
    rw [decide_eq_true member]
  have noVm : evaluateAssignVmDevice z s c device 1 = none := by
    unfold evaluateAssignVmDevice
    simp only [s, Zustand.start, frame, List.getElem?_cons, List.getElem?_nil, ite_self,
      Nat.succ_ne_zero, if_false]
  exact ⟨device, group, binding, c, vm, s, next, member, rfl, rfl, rfl, catalogue, virtual,
    List.mem_singleton_self _, found, virtualReady, rfl, supported, evaluated, nextFound, rfl, noVm⟩

end Gabbro.Core.Ast.LowLevel
