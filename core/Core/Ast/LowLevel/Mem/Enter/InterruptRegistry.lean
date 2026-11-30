module

public import Core.Ast.LowLevel.Mem.Enter.InterruptProof
public import Core.Ast.LowLevel.Mem.Enter.ExitRegistry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text Waechter

def GuestInjectElaboriertAussage : Prop :=
  ∀ {scope tree vmId cpuId vector},
    elaborateGuest scope tree = some (.injectInterrupt vmId cpuId vector) →
    ∃ vm vcpu binding, tree = .injectInterrupt vector vm vcpu ∧ scope.memory.slotVm vm = some vmId ∧
      scope.vcpuNames.find? (fun row => row.1.val == vcpu.val && row.2.1 == vmId) =
        some (binding, vmId, cpuId)

theorem guestInjectElaboriert : GuestInjectElaboriertAussage := by
  intro scope tree vmId cpuId vector resolved
  cases tree with
  | enterVm _ _ =>
    obtain ⟨slot, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨⟨_, _, id⟩, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    change (if scope.nestedVcpus.contains (slot, id) then some (.enterNestedVm slot id)
      else some (.enterVm slot id)) = (some (.injectInterrupt vmId cpuId vector) : Option GuestInstruction) at resolved
    by_cases nested : scope.nestedVcpus.contains (slot, id) = true
    · rw [if_pos nested] at resolved
      cases resolved
    · rw [if_neg nested] at resolved
      cases resolved
  | injectInterrupt given vm cpu =>
    obtain ⟨slot, found, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨⟨name, owner, id⟩, vcpu, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases Option.some.inj resolved
    have agrees : (name.val == cpu.val && owner == vmId) = true :=
      List.find?_some (p := fun row : Identifier × Nat × Nat => row.1.val == cpu.val && row.2.1 == vmId) vcpu
    obtain ⟨_, same⟩ := Bool.and_eq_true_iff.mp agrees
    have sameOwner : owner = vmId := beq_iff_eq.mp same
    subst owner
    exact ⟨vm, cpu, name, rfl, found, vcpu⟩
  | copyVm _ _ _ _ _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved
  | createNestedVcpu _ _ _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved
  | assignVmDevice _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved

def GuestInjectRealisiertAussage : Prop :=
  ∀ {scope tree text k code host vmId cpuId vector s plans u},
    GuestParse text tree → elaborateGuest scope tree = some (.injectInterrupt vmId cpuId vector) →
    let op : GuestProgramInstruction := .inr (.injectInterrupt vmId cpuId vector)
    let E := guestProgram k code host
    let c := entryContext
    code[(s.lokal c).pc]? = some op → s.status c = .laeuft →
      (injectInterruptStep k.plattform.ziel vmId cpuId vector c s plans u ↔
        E.system.ISchritt c s (.inl ()) plans u ∧ E.system.ImplSchritt c s (.inl ()) plans u)

theorem guestInjectRealisiert : GuestInjectRealisiertAussage := by
  intro scope tree text k code host vmId cpuId vector s plans u parsed elaborated op E c site live
  have head :
      E.system.kopf s c =
        if (enqueueVirtualInterrupt k.plattform.ziel s c vmId cpuId vector).isSome then some op else none := by
    simp only [E, guestProgram, guestProgramHead, GuestInstruction.enabled, live,
      if_pos (show c = entryContext from rfl), site, op] <;> rfl
  cases enqueue : enqueueVirtualInterrupt k.plattform.ziel s c vmId cpuId vector with
  | none =>
    constructor
    · rintro ⟨f, eval, _, _⟩
      rw [enqueue] at eval
      cases eval
    · rintro ⟨⟨i, hi, _⟩, _⟩
      rw [head, enqueue] at hi
      cases hi
  | some selected =>
    have chosen : E.system.kopf s c = some op := by rw [head, enqueue]; rfl
    constructor
    · intro rule
      exact ⟨⟨op, chosen, rule⟩, ⟨op, chosen, rule⟩⟩
    · rintro ⟨⟨i, hi, rule⟩, _⟩
      cases Option.some.inj (hi.symm.trans chosen)
      exact rule

def GuestInjectPendingAussage : Prop :=
  ∀ {k code host vmId cpuId hw t s next c request reported saved trace},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.enterVm vmId cpuId)) →
    ImplSchritt E.einrichtung E.system k hw t s
      (.kontext c (.inr (.exit request reported saved)), trace) next →
    ∃ launch, guestMachineLaunch k.plattform.ziel s c vmId cpuId = some launch ∧
      saved.pendingInterrupts.Sublist launch.cpu.pendingInterrupts

theorem guestInjectPending : GuestInjectPendingAussage := by
  intro k code host vmId cpuId hw t s next c request reported saved trace E head step
  obtain ⟨launch, _, _, selected, _, _, _, _, image, _, _, _⟩ := guestExitReturn head step
  exact ⟨launch, selected, image.2.2.2.2.2⟩

def guestInjectStatements (constructor : Lean.Name) (origin : RegistryOrigin)
    (realization : OriginStatements origin) : RegistryStatements constructor origin where
  realization := realization
  acceptanceRule := ∀ k code host vmId cpuId vector,
    Annahme.RegelLokal (guestProgram k code host) (.inr (.injectInterrupt vmId cpuId vector))
  idealRule := ∀ k code host vmId cpuId vector,
    Ideal.RegelBestimmt (guestProgramRule k.plattform.ziel (.inr (.injectInterrupt vmId cpuId vector))) ∧
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.injectInterrupt vmId cpuId vector))
  unitsAndCommutation := ∀ k code host vmId cpuId vector,
    let E := guestProgram k code host
    E.stotterLaenge (.inr (.injectInterrupt vmId cpuId vector)) = 0 ∧ E.lokalerBezug = Eq
  implementationRule := ∀ k code host vmId cpuId vector,
    let E := guestProgram k code host
    (E.system.regel (.inr (.injectInterrupt vmId cpuId vector))).impl =
      (E.system.regel (.inr (.injectInterrupt vmId cpuId vector))).ideal
  preservation := GuestInjectMeaningAussage ∧ GuestInjectComposeAussage ∧
    GuestInjectIsolatedAussage ∧ GuestInjectPendingAussage ∧ GuestInjectRefusalAussage
  jointlySatisfiable := GuestInjectJointAussage

def guestInjectSurfaceSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, guestInjectStatements constructor .surface
    (.surface (GuestParseAussage ∧ GuestPrintAussage) GuestInjectElaboriertAussage GuestInjectRealisiertAussage)⟩

def guestInjectCoreSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.core, guestInjectStatements constructor .core (.core GuestInjectElaboriertAussage)⟩

def guestInjectSurfaceEntry :
    RegistryEntry ``GuestTree.injectInterrupt (guestInjectSurfaceSchema ``GuestTree.injectInterrupt) where
  realization := .surface ⟨guestParse, guestPrint⟩ guestInjectElaboriert guestInjectRealisiert
  acceptanceRule := fun k code host _ _ _ => guestProgramRule_local k code host _
  idealRule := fun k code host vmId cpuId vector =>
    ⟨guestProgramRule_bestimmt k.plattform.ziel _, injectInterrupt_progress k code host vmId cpuId vector⟩
  unitsAndCommutation := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  implementationRule := fun _ _ _ _ _ _ => rfl
  preservation :=
    ⟨guestInjectMeaning, guestInjectCompose, guestInjectIsolated, guestInjectPending, guestInjectRefusal⟩
  jointlySatisfiable := guestInject_erfuellbar

def guestInjectCoreEntry :
    RegistryEntry ``GuestInstruction.injectInterrupt (guestInjectCoreSchema ``GuestInstruction.injectInterrupt) where
  realization := .core guestInjectElaboriert
  acceptanceRule := guestInjectSurfaceEntry.acceptanceRule
  idealRule := guestInjectSurfaceEntry.idealRule
  unitsAndCommutation := guestInjectSurfaceEntry.unitsAndCommutation
  implementationRule := guestInjectSurfaceEntry.implementationRule
  preservation := guestInjectSurfaceEntry.preservation
  jointlySatisfiable := guestInjectSurfaceEntry.jointlySatisfiable

end Gabbro.Core.Ast.LowLevel
