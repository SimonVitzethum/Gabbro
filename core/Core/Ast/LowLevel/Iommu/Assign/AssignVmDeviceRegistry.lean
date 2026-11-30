module

public import Core.Ast.LowLevel.Iommu.Assign.AssignVmDeviceProof
public import Core.Ast.LowLevel.Mem.Enter.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text Waechter

def GuestAssignElaboriertAussage : Prop :=
  ∀ {scope tree device vmId},
    elaborateGuest scope tree = some (.assignVmDevice device vmId) →
    ∃ deviceName vmName, tree = .assignVmDevice deviceName vmName ∧
      scope.memory.ioDevice deviceName = some device ∧ scope.memory.slotVm vmName = some vmId

theorem guestAssignElaboriert : GuestAssignElaboriertAussage := by
  intro scope tree device vmId resolved
  cases tree with
  | assignVmDevice deviceName vmName =>
      obtain ⟨object, objectFound, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      obtain ⟨slot, slotFound, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      cases Option.some.inj resolved
      exact ⟨deviceName, vmName, rfl, objectFound, slotFound⟩
  | enterVm vm vcpu =>
      simp only [elaborateGuest] at resolved
      cases slotFound : scope.memory.slotVm vm with
      | none =>
          simp only [slotFound, Option.bind_eq_bind, Option.bind_none] at resolved
          cases resolved
      | some slotId =>
          simp only [slotFound, Option.bind_eq_bind, Option.bind_some] at resolved
          cases cpuFound : scope.vcpuNames.find?
              (fun row => row.1.val == vcpu.val && row.2.1 == slotId) with
          | none =>
              simp only [cpuFound, Option.bind_eq_bind, Option.bind_none] at resolved
              cases resolved
          | some binding =>
              simp only [cpuFound, Option.bind_eq_bind, Option.bind_some] at resolved
              let cpuId := binding.2.2
              change (if scope.nestedVcpus.contains (slotId, cpuId) then some (.enterNestedVm slotId cpuId)
                else some (.enterVm slotId cpuId)) =
                (some (.assignVmDevice device vmId) : Option GuestInstruction) at resolved
              by_cases nested : scope.nestedVcpus.contains (slotId, cpuId) = true
              · rw [if_pos nested] at resolved
                cases resolved
              · rw [if_neg nested] at resolved
                cases resolved
  | injectInterrupt vector vm vcpu =>
      simp only [elaborateGuest] at resolved
      obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      cases resolved
  | copyVm direction vm address count buffer fault =>
      simp only [elaborateGuest] at resolved
      obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      cases resolved
  | createNestedVcpu vm id pc width =>
      simp only [elaborateGuest] at resolved
      obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
      cases resolved

def GuestAssignRealisiertAussage : Prop :=
  ∀ {scope tree text k code host device vmId s plans u},
    GuestParse text tree → elaborateGuest scope tree = some (.assignVmDevice device vmId) →
    let op : GuestProgramInstruction := .inr (.assignVmDevice device vmId)
    let E := guestProgram k code host
    let c := entryContext
    code[(s.lokal c).pc]? = some op → s.status c = .laeuft →
      (assignVmDeviceStep k.plattform.ziel device vmId c s plans u ↔
        E.system.ISchritt c s (.inl ()) plans u ∧ E.system.ImplSchritt c s (.inl ()) plans u)

theorem guestAssignRealisiert : GuestAssignRealisiertAussage := by
  intro scope tree text k code host device vmId s plans u parsed elaborated op E c site live
  have head :
      E.system.kopf s c =
        if (evaluateAssignVmDevice k.plattform.ziel s c device vmId).isSome then some op else none := by
    simp only [E, guestProgram, guestProgramHead, GuestInstruction.enabled, live,
      if_pos (show c = entryContext from rfl), site, op] <;> rfl
  cases evaluated : evaluateAssignVmDevice k.plattform.ziel s c device vmId with
  | none =>
      constructor
      · rintro ⟨frame, evaluation, _, _⟩
        rw [evaluated] at evaluation
        cases evaluation
      · rintro ⟨⟨i, hi, _⟩, _⟩
        rw [head, evaluated] at hi
        cases hi
  | some selected =>
      have chosen : E.system.kopf s c = some op := by rw [head, evaluated]; rfl
      constructor
      · intro rule
        exact ⟨⟨op, chosen, rule⟩, ⟨op, chosen, rule⟩⟩
      · rintro ⟨⟨i, hi, rule⟩, _⟩
        cases Option.some.inj (hi.symm.trans chosen)
        exact rule

def guestAssignStatements (constructor : Lean.Name) (origin : RegistryOrigin)
    (realization : OriginStatements origin) : RegistryStatements constructor origin where
  realization := realization
  acceptanceRule := ∀ k code host device vmId,
    Annahme.RegelLokal (guestProgram k code host) (.inr (.assignVmDevice device vmId))
  idealRule := ∀ k code host device vmId,
    Ideal.RegelBestimmt (guestProgramRule k.plattform.ziel (.inr (.assignVmDevice device vmId))) ∧
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.assignVmDevice device vmId))
  unitsAndCommutation := ∀ k code host device vmId,
    let E := guestProgram k code host
    E.stotterLaenge (.inr (.assignVmDevice device vmId)) = 0 ∧ E.lokalerBezug = Eq
  implementationRule := ∀ k code host device vmId,
    let E := guestProgram k code host
    (E.system.regel (.inr (.assignVmDevice device vmId))).impl =
      (E.system.regel (.inr (.assignVmDevice device vmId))).ideal
  preservation := AssignVmDeviceMeaningAussage ∧ AssignVmDeviceFrameAussage ∧
    AssignVmDeviceRefusalAussage
  jointlySatisfiable := AssignVmDeviceJointAussage

def guestAssignSurfaceSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, guestAssignStatements constructor .surface
    (.surface (GuestParseAussage ∧ GuestPrintAussage) GuestAssignElaboriertAussage
      GuestAssignRealisiertAussage)⟩

def guestAssignCoreSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.core, guestAssignStatements constructor .core (.core GuestAssignElaboriertAussage)⟩

def guestAssignSurfaceEntry :
    RegistryEntry ``GuestTree.assignVmDevice (guestAssignSurfaceSchema ``GuestTree.assignVmDevice) where
  realization := .surface ⟨guestParse, guestPrint⟩ guestAssignElaboriert guestAssignRealisiert
  acceptanceRule := fun k code host _ _ => guestProgramRule_local k code host _
  idealRule := fun k code host device vmId =>
    ⟨guestProgramRule_bestimmt k.plattform.ziel _, assignVmDevice_progress k code host device vmId⟩
  unitsAndCommutation := fun _ _ _ _ _ => ⟨rfl, rfl⟩
  implementationRule := fun _ _ _ _ _ => rfl
  preservation := ⟨assignVmDeviceMeaning, assignVmDeviceFrame, assignVmDeviceRefusal⟩
  jointlySatisfiable := assignVmDevice_erfuellbar

def guestAssignCoreEntry :
    RegistryEntry ``GuestInstruction.assignVmDevice
      (guestAssignCoreSchema ``GuestInstruction.assignVmDevice) where
  realization := .core guestAssignElaboriert
  acceptanceRule := guestAssignSurfaceEntry.acceptanceRule
  idealRule := guestAssignSurfaceEntry.idealRule
  unitsAndCommutation := guestAssignSurfaceEntry.unitsAndCommutation
  implementationRule := guestAssignSurfaceEntry.implementationRule
  preservation := guestAssignSurfaceEntry.preservation
  jointlySatisfiable := guestAssignSurfaceEntry.jointlySatisfiable

def guestAssignJointPacket :
    RegistryPacketProof ``GuestInstruction.assignVmDevice AssignVmDeviceJointAussage :=
  ⟨assignVmDevice_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel
