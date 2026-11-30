module

public import Core.Ast.LowLevel.Iommu.Attachment
public import Core.Ast.LowLevel.Mem.Execution

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- The attachment that owns a device's requester identities, resolved from the
    group ledger rather than from a number. -/
def MemFrame.ioAttachmentOfDevice (frame : MemFrame) (device : Objekt) : Option IoAttachment :=
  frame.ioAttachments.find? (fun binding => device ∈ binding.group.devices)

/-- A device is DMA capable here when the selected row has an IOMMU, the loader
    granted the device, the group is attached, and the acting core owns a
    hypervisor context. This is the whole else-channel condition of assignment. -/
def MemFrame.assignableIoDevice (frame : MemFrame) (k : Katalog) (device : Objekt) : Bool :=
  k.enthaelt .iommu &&
    (match frame.ioLoad with
     | some load => decide (device ∈ load.devices)
     | none => false) &&
    (frame.ioAttachmentOfDevice device).isSome

/-- Replace the owner of one attached group. The group, domain and requesters
    stay fixed, so routing and isolation are untouched. -/
def MemFrame.withIoOwner (frame : MemFrame) (binding : IoAttachment)
    (device : Objekt) (vmId : Nat) (owner : Kontext × Nat) : MemFrame :=
  { frame with
    ioAttachments := { binding with owner := owner } ::
      frame.ioAttachments.filter (fun other => other.group.id != binding.group.id)
    result := some (.vmDeviceAssigned device vmId) }

/-- An assignment needs a live hypervisor context, a declared VM and an
    attached, DMA capable group. Every missing precondition takes the else
    channel (`none`); the form never halts. -/
def evaluateAssignVmDevice (z : ZielDaten) (s : MemState) (c : Kontext)
    (device : Objekt) (vmId : Nat) : Option MemFrame :=
  let frame := s.lokal c
  match frame.deviceCatalogue, frame.ioLoad with
  | some k, some load =>
    if MemFrame.virtCoreReady s c && frame.assignableIoDevice k device then
      match frame.vms[vmId]?, frame.ioAttachmentOfDevice device with
      | some vm, some binding =>
        if frame.virtSupported z vm.config then
          some (frame.withIoOwner binding device vmId (c, vmId))
        else none
      | _, _ => none
    else none
  | _, _ => none

def assignVmDeviceStep (z : ZielDaten) (device : Objekt) (vmId : Nat)
    (c : Kontext) (s : MemState) (plans : List Plan) (next : MemState) : Prop :=
  ∃ frame, evaluateAssignVmDevice z s c device vmId = some frame ∧
    plans = [plan] ∧ next = frame.advance c s

theorem evaluateAssignVmDevice_exact {z s c device vmId frame} :
    evaluateAssignVmDevice z s c device vmId = some frame ↔
      ∃ (k : Katalog) (load : IommuLoad) (vm : MemVm) (binding : IoAttachment),
        (s.lokal c).deviceCatalogue = some k ∧ (s.lokal c).ioLoad = some load ∧
        MemFrame.virtCoreReady s c = true ∧ (s.lokal c).assignableIoDevice k device = true ∧
        (s.lokal c).vms[vmId]? = some vm ∧ (s.lokal c).ioAttachmentOfDevice device = some binding ∧
        (s.lokal c).virtSupported z vm.config = true ∧
        frame = (s.lokal c).withIoOwner binding device vmId (c, vmId) := by
  constructor
  · intro evaluated
    unfold evaluateAssignVmDevice at evaluated
    cases catalogue : (s.lokal c).deviceCatalogue with
    | none =>
        simp only [catalogue, Option.bind_eq_bind, Option.bind_none] at evaluated
        cases evaluated
    | some k =>
        simp only [catalogue, Option.bind_eq_bind, Option.bind_some] at evaluated
        cases load : (s.lokal c).ioLoad with
        | none =>
            simp only [load, Option.bind_eq_bind, Option.bind_none] at evaluated
            cases evaluated
        | some foundLoad =>
            simp only [load, Option.bind_eq_bind, Option.bind_some] at evaluated
            split at evaluated
            · rename_i valid
              obtain ⟨ready, assignable⟩ := Bool.and_eq_true_iff.mp valid
              cases vmFound : (s.lokal c).vms[vmId]? with
              | none =>
                  simp only [vmFound, Option.bind_eq_bind, Option.bind_none] at evaluated
                  cases evaluated
              | some vm =>
                  simp only [vmFound, Option.bind_eq_bind, Option.bind_some] at evaluated
                  cases bindingFound : (s.lokal c).ioAttachmentOfDevice device with
                  | none =>
                      simp only [bindingFound, Option.bind_eq_bind, Option.bind_none] at evaluated
                      cases evaluated
                  | some binding =>
                      simp only [bindingFound, Option.bind_eq_bind, Option.bind_some] at evaluated
                      split at evaluated
                      · rename_i supported
                        exact ⟨k, foundLoad, vm, binding, rfl, rfl, ready, assignable, rfl, rfl,
                          supported, (Option.some.inj evaluated).symm⟩
                      · cases evaluated
            · cases evaluated
  · rintro ⟨k, load, vm, binding, catalogue, loadEq, ready, assignable, vmFound, bindingFound,
        supported, rfl⟩
    have valid : (MemFrame.virtCoreReady s c && (s.lokal c).assignableIoDevice k device) = true :=
      Bool.and_eq_true_iff.mpr ⟨ready, assignable⟩
    simp only [evaluateAssignVmDevice, catalogue, loadEq, Option.bind_eq_bind, Option.bind_some]
    rw [valid]
    simp only [if_true, vmFound, bindingFound, supported]

theorem evaluateAssignVmDevice_frame {z s c device vmId next}
    (eval : evaluateAssignVmDevice z s c device vmId = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.regions = (s.lokal c).regions ∧ next.verengt = (s.lokal c).verengt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := evaluateAssignVmDevice_exact.mp eval
  exact ⟨rfl, rfl, rfl, rfl⟩

def AssignVmDeviceMeaningAussage : Prop :=
  ∀ {z s c device vmId frame},
    evaluateAssignVmDevice z s c device vmId = some frame ↔
      ∃ (k : Katalog) (load : IommuLoad) (vm : MemVm) (binding : IoAttachment),
        (s.lokal c).deviceCatalogue = some k ∧ (s.lokal c).ioLoad = some load ∧
        MemFrame.virtCoreReady s c = true ∧ (s.lokal c).assignableIoDevice k device = true ∧
        (s.lokal c).vms[vmId]? = some vm ∧ (s.lokal c).ioAttachmentOfDevice device = some binding ∧
        (s.lokal c).virtSupported z vm.config = true ∧
        frame = (s.lokal c).withIoOwner binding device vmId (c, vmId)

theorem assignVmDeviceMeaning : AssignVmDeviceMeaningAussage :=
  fun {z s c device vmId frame} => evaluateAssignVmDevice_exact

def AssignVmDeviceFrameAussage : Prop :=
  ∀ {z s c device vmId next},
    evaluateAssignVmDevice z s c device vmId = some next →
      next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
        next.regions = (s.lokal c).regions ∧ next.verengt = (s.lokal c).verengt

theorem assignVmDeviceFrame : AssignVmDeviceFrameAussage :=
  fun {z s c device vmId next} => evaluateAssignVmDevice_frame

/-- A device with no attachment cannot be assigned: the else channel is taken. -/
def AssignVmDeviceRefusalAussage : Prop :=
  ∀ {z s c device vmId},
    (s.lokal c).ioAttachmentOfDevice device = none →
    evaluateAssignVmDevice z s c device vmId = none

theorem assignVmDeviceRefusal : AssignVmDeviceRefusalAussage := by
  intro z s c device vmId missing
  cases evaluated : evaluateAssignVmDevice z s c device vmId with
  | none => rfl
  | some frame =>
      obtain ⟨_, _, _, binding, _, _, _, _, _, found, _, _⟩ := evaluateAssignVmDevice_exact.mp evaluated
      rw [missing] at found
      cases found

end Gabbro.Core.Ast.LowLevel
