module

public import Core.Ast.LowLevel.Dma.Enable
public import Core.Ast.LowLevel.Proofs.DeviceSatisfiability

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Gabbro.Core.Text Katalog Maschine

/-- The only write of the bus-master register is the `enable dma` form: an ordinary register
    rule changes the machine state, never this field of the device ledger. -/
def withMachine (s : LoanState) (machine : State) : LoanState := { s with machine := machine }

/-- A successful `enable dma` sets exactly the named device's bit; the else channel leaves the
    whole state unchanged. -/
def EnableDmaMeaningAussage : Prop :=
  ∀ (k : Katalog) (frame : MemFrame) (binding : Binding k) (device : MemDevice)
    (declared : Register → Bool) (c : Kontext) (before : LoanState) (handler : Identifier),
    let check := DmaEnableCheck k frame binding device declared
    (check →
      EnableDmaStep k frame binding device declared c before .enabled
        (setDmaEnabled before binding.object true) ∧
      (setDmaEnabled before binding.object true).dmaEnabled binding.object = true ∧
      (∀ other, other ≠ binding.object →
        (setDmaEnabled before binding.object true).dmaEnabled other = before.dmaEnabled other)) ∧
    (¬ check →
      EnableDmaStep k frame binding device declared c before (.outside handler) before)

theorem enable_dma_meaning : EnableDmaMeaningAussage := by
  intro k frame binding device declared c before handler
  dsimp only
  constructor
  · intro check
    refine ⟨.enabled check, ?_, ?_⟩
    · simp only [setDmaEnabled, if_pos rfl, if_true]
    · intro other different
      simp only [setDmaEnabled, if_neg different]
  · intro noCheck
    exact .disabled handler noCheck

def RegisterWriteLeavesDmaAussage : Prop :=
  ∀ (k : Katalog) (binding : Binding k) (access : RegisterAccess)
    (required : GeraetePhase) (target : Option GeraetePhase) (c : Kontext)
    (s next : State) (plan : Plan) (ls : LoanState),
      Rule binding access required target c s plan next →
      (withMachine ls next).dmaEnabled = ls.dmaEnabled

theorem registerWrite_leaves_dmaEnabled : RegisterWriteLeavesDmaAussage := by
  intro k binding access required target c s next plan ls rule
  rfl

/-- A device whose bus-master bit is off issues no DMA request. -/
def NoDmaWhileDisabledAussage : Prop :=
  ∀ (k : Katalog) (binding : Binding k) (c : Kontext) (before : LoanState),
    before.dmaEnabled binding.object = false →
    ∀ (event : Ereignis) (after : LoanState), ¬ DmaStep binding c before event after

theorem noDmaWhileDisabled : NoDmaWhileDisabledAussage := by
  intro k binding c before off event after step
  cases step with
  | @issue session access allowed enabled =>
      rw [off] at enabled
      cases enabled

private def enableDeviceName : Identifier :=
  keywordName 'd' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def enableHandlerName : Identifier :=
  keywordName 'h' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def enableLayoutName : Identifier :=
  keywordName 'l' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def enableDevice : Objekt := selectedDevice.object

private theorem x86HasIommu : Plattform.x86_64.katalog.enthaelt .iommu := by
  simp only [Katalog.enthaelt, Plattform.katalog, Plattform.zeilen, Plattform.endpunkte,
    List.map_cons, List.mem_append, List.mem_cons, eq_self, or_true, true_or]

private def attachedFrame : MemFrame :=
  { ioAttachments := [⟨⟨0, [enableDevice], [], false⟩, 0, false, unassignedVmOwner⟩] }

private def enableMemDevice : MemDevice :=
  ⟨⟨0, 16⟩, enableLayoutName, some 0, 0⟩

private def noIommuKatalog : Katalog := ⟨Plattform.x86_64, [Zeile.endpoint .virtio]⟩

private theorem noIommuKatalogLacksIommu : ¬ noIommuKatalog.enthaelt .iommu := by
  intro contains
  simp only [Katalog.enthaelt, noIommuKatalog, List.mem_singleton, reduceCtorEq] at contains

private def noIommuBinding : Binding noIommuKatalog where
  handle := ⟨0, ⟨enableDevice, 0⟩, [.read, .write]⟩
  row := Plattform.x86_64.virtio
  selected := by
    change Zeile.endpoint Endpunkt.virtio ∈ [Zeile.endpoint Endpunkt.virtio]
    simp only [List.mem_singleton]
  described := rfl

private def noIommuMemDevice : MemDevice :=
  ⟨⟨0, 16⟩, enableLayoutName, some Plattform.x86_64.virtio.identity, 0⟩

def EnableDmaIommuErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (frame : MemFrame) (binding : Binding k) (device : MemDevice)
    (declared : Register → Bool), DmaEnableCheck k frame binding device declared

theorem enableDmaIommu_erfuellbar : EnableDmaIommuErfuellbarAussage := by
  refine ⟨Plattform.x86_64.katalog, attachedFrame, selectedDevice, enableMemDevice,
    fun _ => true, ?_⟩
  dsimp only [DmaEnableCheck]
  left
  constructor
  · exact x86HasIommu
  · refine ⟨⟨⟨0, [enableDevice], [], false⟩, 0, false, unassignedVmOwner⟩, ?_, ?_⟩
    · simp only [attachedFrame, List.mem_singleton]
    · simp only [List.mem_singleton, enableDevice]

def EnableDmaNoIommuErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (frame : MemFrame) (binding : Binding k) (device : MemDevice)
    (declared : Register → Bool), DmaEnableCheck k frame binding device declared

theorem enableDmaNoIommu_erfuellbar : EnableDmaNoIommuErfuellbarAussage := by
  refine ⟨noIommuKatalog, ({} : MemFrame), noIommuBinding, noIommuMemDevice,
    fun _ => true, ?_⟩
  dsimp only [DmaEnableCheck]
  right
  refine ⟨?_, rfl, ?_⟩
  · exact noIommuKatalogLacksIommu
  · intro reg membership addressed
    rfl

def EnableDmaElseErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (frame : MemFrame) (binding : Binding k) (device : MemDevice)
    (declared : Register → Bool), ¬ DmaEnableCheck k frame binding device declared

theorem enableDmaElse_erfuellbar : EnableDmaElseErfuellbarAussage := by
  refine ⟨Plattform.x86_64.katalog, ({} : MemFrame), selectedDevice,
    ⟨⟨0, 16⟩, enableLayoutName, none, 0⟩, fun _ => true, ?_⟩
  dsimp only [DmaEnableCheck]
  intro check
  rcases check with ⟨_, attached⟩ | ⟨absent, _, _⟩
  · rcases attached with ⟨attachment, membership, _⟩
    simp only [List.not_mem_nil] at membership
  · exact absent x86HasIommu

def EnableDmaAussage : Prop :=
  EnableDmaMeaningAussage ∧ RegisterWriteLeavesDmaAussage ∧ NoDmaWhileDisabledAussage ∧
    EnableDmaIommuErfuellbarAussage ∧ EnableDmaNoIommuErfuellbarAussage ∧
    EnableDmaElseErfuellbarAussage

theorem enable_dma_aussage : EnableDmaAussage :=
  ⟨enable_dma_meaning, registerWrite_leaves_dmaEnabled, noDmaWhileDisabled,
    enableDmaIommu_erfuellbar, enableDmaNoIommu_erfuellbar, enableDmaElse_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel.Device
