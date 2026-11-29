module

public import Core.Ast.LowLevel.Mem.Enter.Reach

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

/-- The host resolves the selected VM and vCPU, checks virtualization support and
    changes just the pending virtual interrupts of that vCPU. -/
def GuestInjectMeaningAussage : Prop :=
  ∀ {z s c vmId cpuId vector frame},
    enqueueVirtualInterrupt z s c vmId cpuId vector = some frame ↔
      ∃ vm index cpu,
        MemFrame.virtCoreReady s c = true ∧ z.unterstuetzt (.maskierbar vector.toNat 0) ∧
        (s.lokal c).vms[vmId]? = some vm ∧
        (vm.vcpus.map VirtVcpu.id).idxOf? cpuId = some index ∧ vm.vcpus[index]? = some cpu ∧
        (s.lokal c).virtSupported z vm.config = true ∧ cpu.id = cpuId ∧ cpu.privilege = .system ∧
        frame = { s.lokal c with
          vms := (s.lokal c).vms.set vmId { vm with
            vcpus := vm.vcpus.set index { cpu with pendingInterrupts := cpu.pendingInterrupts ++ [vector] } }
          result := some (.virtualInterruptQueued vmId cpuId vector) }

theorem guestInjectMeaning : GuestInjectMeaningAussage := by
  intro z s c vmId cpuId vector frame
  constructor
  · intro enqueue
    unfold enqueueVirtualInterrupt at enqueue
    split at enqueue
    · rename_i available
      obtain ⟨core, vectorOk⟩ := Bool.and_eq_true_iff.mp available
      obtain ⟨vm, installed, enqueue⟩ := Option.bind_eq_some_iff.mp enqueue
      obtain ⟨index, indexed, enqueue⟩ := Option.bind_eq_some_iff.mp enqueue
      obtain ⟨cpu, selected, enqueue⟩ := Option.bind_eq_some_iff.mp enqueue
      split at enqueue
      · rename_i ready
        obtain ⟨support, checked⟩ := Bool.and_eq_true_iff.mp ready
        exact ⟨vm, index, cpu, core, ⟨decide_eq_true_eq.mp vectorOk, Nat.zero_lt_succ 255⟩,
          installed, indexed, selected, support,
          (decide_eq_true_eq.mp checked).1, (decide_eq_true_eq.mp checked).2,
          (Option.some.inj enqueue).symm⟩
      · cases enqueue
    · cases enqueue
  · rintro ⟨vm, index, cpu, core, vectorOk, installed, indexed, selected, support, id, privilege, rfl⟩
    have checked : decide (cpu.id = cpuId ∧ cpu.privilege = .system) = true := decide_eq_true ⟨id, privilege⟩
    simp only [enqueueVirtualInterrupt, core, decide_eq_true vectorOk.1, if_true, installed, indexed, selected,
      Option.bind_eq_bind, Option.bind_some, support, checked, Bool.and_self]

def GuestInjectRefusalAussage : Prop :=
  ∀ {z s c vmId cpuId vector},
    ¬ z.unterstuetzt (.maskierbar vector.toNat 0) →
    enqueueVirtualInterrupt z s c vmId cpuId vector = none

theorem guestInjectRefusal : GuestInjectRefusalAussage := by
  intro z s c vmId cpuId vector unsupported
  cases queued : enqueueVirtualInterrupt z s c vmId cpuId vector with
  | none => rfl
  | some frame =>
    obtain ⟨_, _, _, _, supported, _⟩ := guestInjectMeaning.mp queued
    exact (unsupported supported).elim

def GuestInjectComposeAussage : Prop :=
  ∀ k code host vmId cpuId vector,
    let E := guestProgram k code host
    let op : GuestProgramInstruction := .inr (.injectInterrupt vmId cpuId vector)
    I.RegelAbgleich E op ∧ I.RegelKomponierbar E.einrichtung E.system op

theorem guestInjectCompose : GuestInjectComposeAussage := by
  intro k code host vmId cpuId vector
  constructor
  · intro hw t c w s u next ideal p trace related normal ready head step execute
    have same : s = ideal := by
      have localEq : s.lokal = ideal.lokal := related.2
      have shared := related.1
      change { s with lokal := ideal.lokal } = ideal at shared
      rwa [← localEq] at shared
    subst ideal
    exact Or.inl ⟨next, .kontext normal ready ⟨_, head, step⟩ execute,
      I.ProtokollBezug.refl _, rfl⟩
  · intro t s c w plans u head graph step
    cases w with
    | inr _ => exact False.elim step
    | inl _ =>
      obtain ⟨frame, _, rfl, rfl⟩ :=
        (show injectInterruptStep k.plattform.ziel vmId cpuId vector c s plans u from step)
      refine ⟨plan, ⟨[], []⟩, frame.advance c s, rfl, ?_⟩
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ mem => (List.not_mem_nil mem).elim, [], frame.advance c s, .intern, .nil _, rfl⟩

def GuestInjectIsolatedAussage : Prop :=
  ∀ {k code host vmId cpuId vector hw t s next c w trace},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.injectInterrupt vmId cpuId vector)) →
    ImplSchritt E.einrichtung E.system k hw t s (.kontext c w, trace) next →
    trace = ⟨[], []⟩ ∧ next.graph = s.graph ∧ next.buchung = s.buchung ∧
      ∃ frame, enqueueVirtualInterrupt k.plattform.ziel s c vmId cpuId vector = some frame ∧
        next = frame.advance c s

theorem guestInjectIsolated : GuestInjectIsolatedAussage := by
  intro k code host vmId cpuId vector hw t s next c w trace E head step
  cases step with
  | kontext quiet active rule execute =>
    obtain ⟨op, actual, impl⟩ := rule
    have same := Option.some.inj (actual.symm.trans head)
    subst op
    cases w with
    | inr _ => exact False.elim impl
    | inl _ =>
      obtain ⟨frame, queued, eq, rfl⟩ :=
        (show injectInterruptStep k.plattform.ziel vmId cpuId vector c s [_] _ from impl)
      cases (List.cons.inj eq).1
      have graph : (frame.advance c s).graph = s.graph := rfl
      obtain ⟨outside, events, rfl⟩ := guestInternalExact graph execute
      refine ⟨?_, rfl, rfl, frame, queued, rfl⟩
      cases trace
      simp only [SchrittSpur.mk.injEq]
      exact ⟨events, outside⟩

/-- A legal host reaches the source injection after declaring its VM and vCPU.
    The enabled ideal and implementation steps append the same interrupt. -/
def GuestInjectJointAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart)
    (hw : HwLauf) (scope : GuestScope) (tree : GuestTree) (codePrefix : List MemInstruction)
    (s next returned : MemState) (launch : GuestVcpuLaunch) (beforeVm afterVm : MemVm) (cpu : VirtVcpu),
    let c := entryContext
    let op : GuestProgramInstruction := .inr (.injectInterrupt 0 0 32)
    let enter : GuestProgramInstruction := .inr (.enterVm 0 0)
    let E := guestProgram k (codePrefix.map Sum.inl ++ [op, enter]) (some (MemVirtHost.ofUnit h unit))
    let label : SchrittWahl GuestProgramChoice × SchrittSpur Nat UInt8 :=
      (.kontext c (.inl ()), ⟨[], []⟩)
    let resumeLabel : SchrittWahl GuestProgramChoice × SchrittSpur Nat UInt8 :=
      (.kontext c (.inr (.exit .interruptWindow .interruptWindow cpu)), ⟨[], []⟩)
    Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧ hw.konform k h ∧
    Annahme.Akzeptiert E ∧ E.laden start (h.lade E.bild) = some (I.startzustand E start).2 ∧
    GuestParse tree.print tree ∧ elaborateGuest scope tree = some (.injectInterrupt 0 0 32) ∧
    E.system.IErreichbar (I.startzustand E start).2 s ∧
    E.system.ImplErreichbar (I.startzustand E start).2 s ∧ E.system.kopf s c = some op ∧
    I.Schritt E.einrichtung E.system k hw codePrefix.length s label next ∧
    ImplSchritt E.einrichtung E.system k hw codePrefix.length s label next ∧
    (s.lokal c).vms[0]? = some beforeVm ∧ beforeVm.vcpus[launch.index]? = some cpu ∧
    (next.lokal c).vms[0]? = some afterVm ∧ afterVm.vcpus[launch.index]? =
      some { cpu with pendingInterrupts := cpu.pendingInterrupts ++ [32] } ∧
    (next.lokal c).result = some (.virtualInterruptQueued 0 0 32) ∧
    E.system.kopf next c = some enter ∧
    I.Schritt E.einrichtung E.system k hw (codePrefix.length + 1) next resumeLabel returned ∧
    ImplSchritt E.einrichtung E.system k hw (codePrefix.length + 1) next resumeLabel returned ∧
    (∃ vm, (returned.lokal c).vms[0]? = some vm ∧ vm.vcpus[launch.index]? = some cpu) ∧
    ¬ k.plattform.ziel.unterstuetzt (.maskierbar ((0xffffffff : UInt32).toNat) 0) ∧
    enqueueVirtualInterrupt k.plattform.ziel s c 0 0 0xffffffff = none

theorem guestInject_erfuellbar : GuestInjectJointAussage := by
  obtain ⟨k, h, unit, start, name, codePrefix, s, launch, _, hardware, row, admitted, reached, atEntry,
    live, selected, active, core, _, _, _, _, _, _, _⟩ := guestEnterSeed_erfuellbar
  let c := entryContext
  let host := some (MemVirtHost.ofUnit h unit)
  let op : GuestProgramInstruction := .inr (.injectInterrupt 0 0 32)
  let enter : GuestProgramInstruction := .inr (.enterVm 0 0)
  let E := guestProgram k (codePrefix.map Sum.inl ++ [op, enter]) host
  let tree := GuestTree.injectInterrupt 32 name name
  let scope : GuestScope :=
    ⟨{ regionen := [], raeume := [], marken := [], vmNames := [name] }, [(name, 0, 0)], [], []⟩
  let hw : HwLauf := ⟨fun _ => ⟨some launch.core, fun _ => false, [], fun _ => false,
    false, false, 0⟩, h.politik, fun _ => false⟩
  let cpu := { launch.cpu with pendingInterrupts := launch.cpu.pendingInterrupts ++ [32] }
  let afterVm := { launch.vm with vcpus := launch.vm.vcpus.set launch.index cpu }
  let frame : MemFrame := { s.lokal c with
    vms := (s.lokal c).vms.set 0 afterVm
    result := some (.virtualInterruptQueued 0 0 32) }
  let next := frame.advance c s
  obtain ⟨oldHost, installed, vm, index, chosen, authorized, supported, id, mode, pc, bound⟩ :=
    guestMachineLaunch_exact.mp selected
  have vectorOk : k.plattform.ziel.unterstuetzt (.maskierbar ((32 : UInt32).toNat) 0) := by
    cases k.plattform with
    | x86_64 => change 32 < 256 ∧ 0 < 256; omega
    | aarch64 => change 32 < 1020 ∧ 0 < 256; omega
    | riscv64 => change 32 < 2048 ∧ 0 < 256; omega
  have vectorUnsupported :
      ¬ k.plattform.ziel.unterstuetzt (.maskierbar ((0xffffffff : UInt32).toNat) 0) := by
    cases k.plattform with
    | x86_64 => change ¬ (4294967295 < 256 ∧ 0 < 256); omega
    | aarch64 => change ¬ (4294967295 < 1020 ∧ 0 < 256); omega
    | riscv64 => change ¬ (4294967295 < 2048 ∧ 0 < 256); omega
  have queued : enqueueVirtualInterrupt k.plattform.ziel s c 0 0 32 = some frame :=
    guestInjectMeaning.mpr ⟨launch.vm, launch.index, launch.cpu, authorized, vectorOk, vm, index, chosen,
      supported, id, mode, rfl⟩
  have head : E.system.kopf s c = some op := by
    change guestProgramHead k.plattform.ziel
      (fun pc => (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ [op, enter])[pc]?) s c = some op
    have site : (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ [op, enter])[(s.lokal c).pc]? =
        some op := by
      rw [atEntry, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
      rfl
    have running : s.status c = .laeuft := live
    simp only [guestProgramHead, GuestInstruction.enabled, running, if_pos (show c = entryContext from rfl), site, op,
      queued, Option.isSome_some, if_true]
  have elaborated : elaborateGuest scope tree = some (.injectInterrupt 0 0 32) := by
    have vmName : scope.memory.slotVm name = some 0 := by
      change List.idxOf? name.val [name.val] = some 0
      simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
    simp only [elaborateGuest, tree, vmName, Option.bind_eq_bind, Option.bind_some]
    change (([(name, 0, 0)] : List (Identifier × Nat × Nat)).find?
      (fun row => row.1.val == name.val && row.2.1 == 0)).bind
        (fun row => some (GuestInstruction.injectInterrupt 0 row.2.2 32)) = some (.injectInterrupt 0 0 32)
    simp only [List.find?_cons, beq_self_eq_true, Bool.and_self, Option.bind_some]
  have conform : hw.konform k h := by
    refine ⟨rfl, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro n offered
      change some launch.core = some n at offered
      cases offered
      exact core
    · intro _ absent; cases absent
    · intro _ absent; cases absent
    · intro _ absent; cases absent
    · rintro (absent | absent) <;> cases absent
  have step : injectInterruptStep k.plattform.ziel 0 0 32 c s [plan] next := ⟨frame, queued, rfl, rfl⟩
  have ready : KannSchreiten hw codePrefix.length c s := ⟨launch.core, rfl, active, live⟩
  have execute : FuehrtSchrittAus E.einrichtung codePrefix.length c s next plan ⟨[], []⟩ next :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ mem => (List.not_mem_nil mem).elim, [], next, .intern, .nil _, rfl⟩
  obtain ⟨ideal, impl⟩ := guestProgramReach_host [op, enter] reached
  have vmBound := (List.getElem?_eq_some_iff.mp vm).1
  have cpuBound := (List.getElem?_eq_some_iff.mp chosen).1
  have changedVm : (next.lokal c).vms[0]? = some afterVm := by
    simp only [next, MemFrame.advance, Function.update_self, frame]
    exact List.getElem?_set_self vmBound
  have changedCpu : afterVm.vcpus[launch.index]? = some cpu := List.getElem?_set_self cpuBound
  have mappedBound : launch.index < (launch.vm.vcpus.map VirtVcpu.id).length := by
    simpa only [List.length_map] using cpuBound
  have oldId : (launch.vm.vcpus.map VirtVcpu.id)[launch.index]'mappedBound = launch.cpu.id := by
    rw [List.getElem_map, (List.getElem?_eq_some_iff.mp chosen).2]
  have ids : afterVm.vcpus.map VirtVcpu.id = launch.vm.vcpus.map VirtVcpu.id := by
    change (launch.vm.vcpus.set launch.index cpu).map VirtVcpu.id = _
    rw [List.map_set]
    change (launch.vm.vcpus.map VirtVcpu.id).set launch.index launch.cpu.id = _
    simpa only [oldId] using List.set_getElem_self mappedBound
  let afterLaunch : GuestVcpuLaunch := { launch with
    vm := afterVm
    cpu := cpu
    entry := { launch.entry with resumePc := launch.entry.resumePc + 1 } }
  have sameHost : (next.lokal c).virtHost = some (launch.core, oldHost) :=
    (frame.advance_virtHost c c s).trans installed
  have stillSupport : (next.lokal c).virtSupported k.plattform.ziel afterVm.config = true := by
    simp only [MemFrame.virtSupported, frame.advance_virtHost c c s, frame.advance_deviceCatalogue c c s]
    exact supported
  have stillReady : MemFrame.virtCoreReady next c = true := by
    simp only [MemFrame.virtCoreReady, frame.advance_virtHost c c s]
    exact authorized
  have nextLaunch : guestMachineLaunch k.plattform.ziel next c 0 0 = some afterLaunch :=
    guestMachineLaunch_exact.mpr ⟨oldHost, sameHost, changedVm, by rw [ids]; exact index,
      changedCpu, stillReady, stillSupport, id, mode, pc, bindVirtEntry_updateVm bound _ _⟩
  have nextPc : (next.lokal c).pc = codePrefix.length + 1 := by
    have oldPc : (s.lokal c).pc = codePrefix.length := atEntry
    simp only [next, MemFrame.advance, Function.update_self, oldPc]
  have enterHead : E.system.kopf next c = some enter := by
    change guestProgramHead k.plattform.ziel
      (fun pc => (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ [op, enter])[pc]?)
        next c = some enter
    have site :
        (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ [op, enter])[(next.lokal c).pc]? =
          some enter := by
      have afterPrefix : (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction)).length ≤
          codePrefix.length + 1 := by
        rw [List.length_map]
        omega
      rw [nextPc, List.getElem?_append_right afterPrefix, List.length_map]
      have offset : codePrefix.length + 1 - codePrefix.length = 1 := by omega
      rw [offset]
      rfl
    have running : next.status c = .laeuft := live
    simp only [guestProgramHead, GuestInstruction.enabled, running, if_pos (show c = entryContext from rfl), site, enter,
      nextLaunch, Option.isSome_some, if_true]
  let returned := afterLaunch.save next c 0 launch.cpu .interruptWindow
  have acknowledged : afterLaunch.cpu.SavedImage launch.cpu :=
    ⟨rfl, rfl, rfl, rfl, pc, List.sublist_append_left _ _⟩
  have resumeStep : guestMachineStep k.plattform.ziel 0 0 c next
      (.exit .interruptWindow .interruptWindow launch.cpu) [plan] returned :=
    ⟨afterLaunch, plan, nextLaunch, rfl, .exit rfl (Nat.two_pow_pos _) acknowledged⟩
  have resumeReady : KannSchreiten hw (codePrefix.length + 1) c next := ⟨launch.core, rfl, active, live⟩
  have resumeExec : FuehrtSchrittAus E.einrichtung (codePrefix.length + 1) c next returned plan ⟨[], []⟩ returned :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ mem => (List.not_mem_nil mem).elim, [], returned, .intern, .nil _, rfl⟩
  refine ⟨k, h, unit, start, hw, scope, tree, codePrefix, s, next, returned, launch, launch.vm, afterVm, launch.cpu,
    hardware, row, admitted, conform, guestProgramAkzeptiert _ _ _ hardware.katalog,
    memProgram_geladen (code := codePrefix) hardware admitted, guestPrint tree, elaborated, ideal, impl, head,
    .kontext rfl ready ⟨op, head, step⟩ execute, .kontext rfl ready ⟨op, head, step⟩ execute,
    vm, chosen, changedVm, changedCpu, ?_, enterHead,
    .kontext rfl resumeReady ⟨enter, enterHead, resumeStep⟩ resumeExec,
    .kontext rfl resumeReady ⟨enter, enterHead, resumeStep⟩ resumeExec, ?_,
    vectorUnsupported, guestInjectRefusal vectorUnsupported⟩
  · change (next.lokal c).result = some (.virtualInterruptQueued 0 0 32)
    simp only [next, MemFrame.advance, Function.update_self, frame]
  · have spentVm := (List.getElem?_eq_some_iff.mp changedVm).1
    have spentCpu := (List.getElem?_eq_some_iff.mp changedCpu).1
    change ∃ vm, (returned.lokal c).vms[0]? = some vm ∧ vm.vcpus[launch.index]? = some launch.cpu
    simp only [returned, GuestVcpuLaunch.save, Function.update_self]
    exact ⟨_, List.getElem?_set_self spentVm, List.getElem?_set_self spentCpu⟩

end Gabbro.Core.Ast.LowLevel
