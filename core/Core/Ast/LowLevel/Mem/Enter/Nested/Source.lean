module

public import Core.Ast.LowLevel.Mem.Enter.Nested.Facts
public import Core.Ast.LowLevel.Mem.Enter.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

def NestedVcpuCreateElaboriertAussage : Prop :=
  ∀ {scope tree vmId cpuId pc width},
    elaborateGuest scope tree = some (.createNestedVcpu vmId cpuId pc width) →
    ∃ vm, tree = .createNestedVcpu vm cpuId pc width ∧ scope.memory.slotVm vm = some vmId

theorem nestedVcpuCreateElaboriert : NestedVcpuCreateElaboriertAussage := by
  intro scope tree vmId cpuId pc width elaborated
  cases tree with
  | enterVm vm cpu =>
    obtain ⟨slot, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨⟨_, _, id⟩, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    change (if scope.nestedVcpus.contains (slot, id) then some (.enterNestedVm slot id)
      else some (.enterVm slot id)) = (some (.createNestedVcpu vmId cpuId pc width) : Option GuestInstruction) at elaborated
    by_cases nested : scope.nestedVcpus.contains (slot, id) = true
    · rw [if_pos nested] at elaborated
      cases elaborated
    · rw [if_neg nested] at elaborated
      cases elaborated
  | injectInterrupt _ _ _ =>
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases elaborated
  | copyVm _ _ _ _ _ _ =>
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases elaborated
  | createNestedVcpu vm id entry bits =>
    obtain ⟨slot, selected, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases Option.some.inj elaborated
    exact ⟨vm, rfl, selected⟩
  | assignVmDevice _ _ =>
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases elaborated

def NestedVcpuEnterElaboriertAussage : Prop :=
  ∀ {scope tree vmId cpuId},
    elaborateGuest scope tree = some (.enterNestedVm vmId cpuId) →
    ∃ vm vcpu binding, tree = .enterVm vm vcpu ∧ scope.memory.slotVm vm = some vmId ∧
      scope.vcpuNames.find? (fun row => row.1.val == vcpu.val && row.2.1 == vmId) =
        some (binding, vmId, cpuId) ∧ scope.nestedVcpus.contains (vmId, cpuId) = true

theorem nestedVcpuEnterElaboriert : NestedVcpuEnterElaboriertAussage := by
  intro scope tree vmId cpuId elaborated
  cases tree with
  | enterVm vm cpu =>
    obtain ⟨slot, selected, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨⟨name, owner, id⟩, foundCpu, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    change (if scope.nestedVcpus.contains (slot, id) then some (.enterNestedVm slot id)
      else some (.enterVm slot id)) = (some (.enterNestedVm vmId cpuId) : Option GuestInstruction) at elaborated
    by_cases nested : scope.nestedVcpus.contains (slot, id) = true
    · rw [if_pos nested] at elaborated
      obtain ⟨sameVm, sameCpu⟩ := GuestInstruction.enterNestedVm.inj (Option.some.inj elaborated)
      subst vmId
      subst cpuId
      have agrees : (name.val == cpu.val && owner == slot) = true :=
        List.find?_some (p := fun row : Identifier × Nat × Nat => row.1.val == cpu.val && row.2.1 == slot) foundCpu
      cases beq_iff_eq.mp (Bool.and_eq_true_iff.mp agrees).2
      exact ⟨vm, cpu, name, rfl, selected, foundCpu, nested⟩
    · rw [if_neg nested] at elaborated
      cases elaborated
  | injectInterrupt _ _ _ =>
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases elaborated
  | copyVm _ _ _ _ _ _ =>
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases elaborated
  | createNestedVcpu _ _ _ _ =>
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases elaborated
  | assignVmDevice _ _ =>
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    obtain ⟨_, _, elaborated⟩ := Option.bind_eq_some_iff.mp elaborated
    cases elaborated

theorem enabledGuestProgramHead {k code host s i}
    (site : code[(s.lokal entryContext).pc]? = some (.inr i))
    (running : s.status entryContext = .laeuft)
    (enabled : i.enabled k.plattform.ziel s entryContext = true) :
    (guestProgram k code host).system.kopf s entryContext = some (.inr i) := by
  simp only [guestProgram, guestProgramHead, running, if_pos rfl, site, enabled, if_true]

def NestedVcpuCreateRealisiertAussage : Prop :=
  ∀ {scope tree text k code host vmId cpuId pc width s plans u},
    GuestParse text tree → elaborateGuest scope tree = some (.createNestedVcpu vmId cpuId pc width) →
    let op : GuestProgramInstruction := .inr (.createNestedVcpu vmId cpuId pc width)
    let E := guestProgram k code host
    let c := entryContext
    code[(s.lokal c).pc]? = some op → s.status c = .laeuft →
    (createNestedVcpuStep k.plattform.ziel vmId cpuId pc width c s plans u ↔
      E.system.ISchritt c s (.inl ()) plans u ∧ E.system.ImplSchritt c s (.inl ()) plans u)

theorem nestedVcpuCreateRealisiert : NestedVcpuCreateRealisiertAussage := by
  intro scope tree text k code host vmId cpuId pc width s plans u parsed elaborated op E c site running
  have resolve : E.system.kopf s c =
      if (evaluateNestedVcpu k.plattform.ziel s c vmId cpuId pc width).isSome then some op else none := by
    simp only [E, guestProgram, guestProgramHead, running, if_pos (show c = entryContext from rfl),
      site, op, GuestInstruction.enabled] <;> rfl
  constructor
  · intro step
    have execution := step
    obtain ⟨frame, evaluated, _, _⟩ := execution
    have enabled : (GuestInstruction.createNestedVcpu vmId cpuId pc width).enabled k.plattform.ziel s c = true :=
      Option.isSome_iff_exists.mpr ⟨frame, evaluated⟩
    have head : E.system.kopf s c = some op := enabledGuestProgramHead site running enabled
    exact ⟨⟨op, head, step⟩, ⟨op, head, step⟩⟩
  · rintro ⟨⟨instruction, selected, step⟩, _⟩
    by_cases enabled : (evaluateNestedVcpu k.plattform.ziel s c vmId cpuId pc width).isSome = true
    · rw [resolve, if_pos enabled] at selected
      cases Option.some.inj selected
      exact step
    · rw [resolve, if_neg enabled] at selected
      cases selected

def NestedVcpuEnterRealisiertAussage : Prop :=
  ∀ {scope tree text k code host vmId cpuId s choice plans u},
    GuestParse text tree → elaborateGuest scope tree = some (.enterNestedVm vmId cpuId) →
    let op : GuestProgramInstruction := .inr (.enterNestedVm vmId cpuId)
    let E := guestProgram k code host
    let c := entryContext
    let w : GuestProgramChoice := .inr (.nested choice)
    code[(s.lokal c).pc]? = some op → s.status c = .laeuft →
    (nestedGuestStep k.plattform.ziel vmId cpuId c s choice plans u ↔
      E.system.ISchritt c s w plans u ∧ E.system.ImplSchritt c s w plans u)

theorem nestedVcpuEnterRealisiert : NestedVcpuEnterRealisiertAussage := by
  intro scope tree text k code host vmId cpuId s choice plans u parsed elaborated op E c w site running
  have resolve : E.system.kopf s c =
      if (nestedGuestLaunch k.plattform.ziel s c vmId cpuId).isSome then some op else none := by
    simp only [E, guestProgram, guestProgramHead, running, if_pos (show c = entryContext from rfl),
      site, op, GuestInstruction.enabled] <;> rfl
  constructor
  · intro step
    have execution := step
    obtain ⟨launch, _, selected, _, _⟩ := execution
    have enabled : (GuestInstruction.enterNestedVm vmId cpuId).enabled k.plattform.ziel s c = true :=
      Option.isSome_iff_exists.mpr ⟨launch, selected⟩
    have head : E.system.kopf s c = some op := enabledGuestProgramHead site running enabled
    exact ⟨⟨op, head, step⟩, ⟨op, head, step⟩⟩
  · rintro ⟨⟨instruction, selected, step⟩, _⟩
    by_cases enabled : (nestedGuestLaunch k.plattform.ziel s c vmId cpuId).isSome = true
    · rw [resolve, if_pos enabled] at selected
      cases Option.some.inj selected
      exact step
    · rw [resolve, if_neg enabled] at selected
      cases selected

end Gabbro.Core.Ast.LowLevel
