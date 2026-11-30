module

public import Core.Ast.LowLevel.Mem.Enter.Reach
public import Core.Ast.LowLevel.Mem.Enter.Booking
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine Waechter

def GuestEnterElaboriertAussage : Prop :=
  ∀ {scope tree vmId cpuId},
    elaborateGuest scope tree = some (.enterVm vmId cpuId) →
    ∃ vm vcpu binding, tree = .enterVm vm vcpu ∧ scope.memory.slotVm vm = some vmId ∧
      scope.vcpuNames.find? (fun row => row.1.val == vcpu.val && row.2.1 == vmId) =
        some (binding, vmId, cpuId)

theorem guestEnterElaboriert : GuestEnterElaboriertAussage := by
  intro scope tree vmId cpuId resolved
  cases tree with
  | enterVm vm cpu =>
    obtain ⟨slot, found, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨⟨name, owner, id⟩, vcpu, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    change (if scope.nestedVcpus.contains (slot, id) then some (.enterNestedVm slot id)
      else some (.enterVm slot id)) = (some (.enterVm vmId cpuId) : Option GuestInstruction) at resolved
    by_cases nested : scope.nestedVcpus.contains (slot, id) = true
    · rw [if_pos nested] at resolved
      cases resolved
    · rw [if_neg nested] at resolved
      cases Option.some.inj resolved
      have agrees := List.find?_some vcpu
      obtain ⟨_, same⟩ := Bool.and_eq_true_iff.mp agrees
      cases beq_iff_eq.mp same
      exact ⟨vm, cpu, name, rfl, found, vcpu⟩
  | injectInterrupt _ _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved
  | createNestedVcpu _ _ _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved
  | copyVm _ _ _ _ _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved
  | assignVmDevice _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved

def GuestEnterRealisiertAussage : Prop :=
  ∀ {scope tree text k code virtHost vmId cpuId s w plans u},
    GuestParse text tree → elaborateGuest scope tree = some (.enterVm vmId cpuId) →
    let op : GuestProgramInstruction := .inr (.enterVm vmId cpuId)
    let E := guestProgram k code virtHost
    let c := entryContext
    code[(s.lokal c).pc]? = some op → s.status c = .laeuft →
      (guestMachineStep k.plattform.ziel vmId cpuId c s w plans u ↔
        E.system.ISchritt c s (.inr w) plans u ∧ E.system.ImplSchritt c s (.inr w) plans u)

theorem guestEnterRealisiert : GuestEnterRealisiertAussage := by
  intro scope tree text k code virtHost vmId cpuId s w plans u parsed elaborated op E c site live
  have head :
      E.system.kopf s c =
        if (guestMachineLaunch k.plattform.ziel s c vmId cpuId).isSome then some op else none := by
    simp only [E, guestProgram, guestProgramHead, GuestInstruction.enabled, live, if_pos (show c = entryContext from rfl),
      site, op] <;> rfl
  cases launch : guestMachineLaunch k.plattform.ziel s c vmId cpuId with
  | none =>
    constructor
    · rintro ⟨l, p, h, _, _⟩
      rw [launch] at h
      cases h
    · rintro ⟨⟨i, hi, rule⟩, _⟩
      rw [head, launch] at hi
      cases hi
  | some selected =>
    have chosen : E.system.kopf s c = some op := by rw [head, launch]; rfl
    constructor
    · intro rule
      exact ⟨⟨op, chosen, rule⟩, ⟨op, chosen, rule⟩⟩
    · rintro ⟨⟨i, hi, rule⟩, _⟩
      cases Option.some.inj (hi.symm.trans chosen)
      exact rule

def GuestEnterCoreAussage : Prop :=
  GuestEnterElaboriertAussage ∧ GuestEnterRealisiertAussage ∧
  GuestEnterPreservationAussage ∧ GuestEnterFrameAussage ∧ GuestEnterBookingAussage ∧
  GuestEnterRowAussage ∧ GuestEnterJointAussage

def guestEnterStatements (constructor : Lean.Name) (origin : RegistryOrigin)
    (realization : OriginStatements origin) : RegistryStatements constructor origin where
  realization := realization
  acceptanceRule := ∀ k code host vmId cpuId,
    Annahme.RegelLokal (guestProgram k code host) (.inr (.enterVm vmId cpuId))
  idealRule := ∀ k code host vmId cpuId,
    Ideal.RegelBestimmt (guestProgramRule k.plattform.ziel (.inr (.enterVm vmId cpuId))) ∧
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.enterVm vmId cpuId))
  unitsAndCommutation := ∀ k code host vmId cpuId,
    let E := guestProgram k code host
    E.stotterLaenge (.inr (.enterVm vmId cpuId)) = 0 ∧ E.lokalerBezug = Eq
  implementationRule := ∀ k code host vmId cpuId,
    let E := guestProgram k code host
    (E.system.regel (.inr (.enterVm vmId cpuId))).impl =
      (E.system.regel (.inr (.enterVm vmId cpuId))).ideal
  preservation := GuestEnterPreservationAussage ∧ GuestEnterFrameAussage ∧
    GuestEnterBookingAussage ∧ GuestEnterRowAussage
  jointlySatisfiable := GuestEnterJointAussage

def guestEnterSurfaceSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, guestEnterStatements constructor .surface
    (.surface (GuestParseAussage ∧ GuestPrintAussage) GuestEnterElaboriertAussage GuestEnterRealisiertAussage)⟩

def guestEnterCoreSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.core, guestEnterStatements constructor .core (.core GuestEnterElaboriertAussage)⟩

def guestEnterSurfaceEntry :
    RegistryEntry ``GuestTree.enterVm (guestEnterSurfaceSchema ``GuestTree.enterVm) where
  realization := .surface ⟨guestParse, guestPrint⟩ guestEnterElaboriert guestEnterRealisiert
  acceptanceRule := fun k code host _ _ => guestProgramRule_local k code host _
  idealRule := fun k code host vmId cpuId =>
    ⟨guestProgramRule_bestimmt k.plattform.ziel _, guestProgramRule_progress k code host vmId cpuId⟩
  unitsAndCommutation := fun _ _ _ _ _ => ⟨rfl, rfl⟩
  implementationRule := fun _ _ _ _ _ => rfl
  preservation := ⟨guestEnterPreservation, guestEnterFrame, guestEnterBooking, guestEnterRow⟩
  jointlySatisfiable := guestEnter_erfuellbar

def guestEnterCoreEntry :
    RegistryEntry ``GuestInstruction.enterVm (guestEnterCoreSchema ``GuestInstruction.enterVm) where
  realization := .core guestEnterElaboriert
  acceptanceRule := guestEnterSurfaceEntry.acceptanceRule
  idealRule := guestEnterSurfaceEntry.idealRule
  unitsAndCommutation := guestEnterSurfaceEntry.unitsAndCommutation
  implementationRule := guestEnterSurfaceEntry.implementationRule
  preservation := guestEnterSurfaceEntry.preservation
  jointlySatisfiable := guestEnterSurfaceEntry.jointlySatisfiable

theorem guestEnterCorePacket : RegistryPacketProof ``GuestInstruction.enterVm GuestEnterCoreAussage :=
  ⟨guestEnterElaboriert, guestEnterRealisiert, guestEnterPreservation, guestEnterFrame,
    guestEnterBooking, guestEnterRow, guestEnter_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel
