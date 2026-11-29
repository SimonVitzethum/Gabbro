module

public import Core.Ast.LowLevel.Mem.Enter.Facts
public import Core.Ast.LowLevel.Mem.Enter.Acceptance
public import Core.Ast.LowLevel.Mem.Enter.ExitValue
public import Core.Ast.LowLevel.Mem.Enter.Syntax
public import Core.Ast.LowLevel.Mem.Proofs.VirtVcpu

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine Semantik

theorem guestProgramReach_host {k code host start s} (suffix : List GuestProgramInstruction)
    (reach : (memProgram k code host).system.ImplErreichbar
      (I.startzustand (memProgram k code host) start).2 s) :
    let E := guestProgram k (code.map Sum.inl ++ suffix) host
    E.system.IErreichbar (I.startzustand E start).2 s ∧
      E.system.ImplErreichbar (I.startzustand E start).2 s := by
  intro E
  induction reach with
  | start => exact ⟨.start, .start⟩
  | schritt c w plans _ took ih =>
    obtain ⟨op, head, rule⟩ := took
    have hostHead := guestProgramHead_host head suffix
    exact ⟨.schritt c (.inl w) plans ih.1 ⟨.inl op, hostHead, rule⟩,
      .schritt c (.inl w) plans ih.2 ⟨.inl op, hostHead, rule⟩⟩

/-- The actual entry occurrence is reached from the common loader after a host prefix.
    The ideal and implementation steps agree on the shutdown and the retained register image. -/
def GuestEnterJointAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart) (hw : HwLauf)
    (scope : GuestScope) (tree : GuestTree) (codePrefix : List MemInstruction) (s next : MemState)
    (launch : GuestVcpuLaunch) (saved : VirtVcpu),
    let c := entryContext
    let op : GuestProgramInstruction := .inr (.enterVm 0 0)
    let E := guestProgram k (codePrefix.map Sum.inl ++ [op]) (some (MemVirtHost.ofUnit h unit))
    let initial := (I.startzustand E start).2
    let label : SchrittWahl GuestProgramChoice × SchrittSpur Nat UInt8 :=
      (.kontext c (.inr (.exit .shutdown .shutdown saved)), ⟨[], []⟩)
    Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧ hw.konform k h ∧
    Annahme.Akzeptiert E ∧ E.laden start (h.lade E.bild) = some initial ∧
    GuestParse tree.print tree ∧ elaborateGuest scope tree = some (.enterVm 0 0) ∧
    E.system.IErreichbar initial s ∧ E.system.ImplErreichbar initial s ∧
    E.system.kopf s c = some op ∧
    I.Schritt E.einrichtung E.system k hw codePrefix.length s label next ∧
    ImplSchritt E.einrichtung E.system k hw codePrefix.length s label next ∧
    (next.lokal c).pc = (s.lokal c).pc + 1 ∧
    (next.lokal c).result = some (.vmExit .shutdown) ∧
    (∃ vm, (next.lokal c).vms[0]? = some vm ∧ vm.vcpus[launch.index]? = some saved) ∧
    saved.pc ≠ launch.cpu.pc

/-- Every source arm selects that arm in the ordinary matcher after an admitted,
    matched entry step that reports the corresponding reason. -/
def VmExitPatternsErfuellbarAussage : Prop :=
  ∀ pattern : VmExitPattern,
    ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart)
      (hw : HwLauf) (scope : GuestScope) (tree : GuestTree) (code : List GuestProgramInstruction)
      (s next : MemState) (request : VirtRequest) (reason : VirtExit) (saved : VirtVcpu)
      (launch : GuestVcpuLaunch) (sized : reason.WordSized) (frame : Rahmen),
      let c := entryContext
      let E := guestProgram k code (some (MemVirtHost.ofUnit h unit))
      let label : SchrittWahl GuestProgramChoice × SchrittSpur Nat UInt8 :=
        (.kontext c (.inr (.exit request reason saved)), ⟨[], []⟩)
      let arm := VirtExit.arm reason sized
      let branches := vmExitPayloads.map (fun payload => (1, payload.isSome))
      Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧ hw.konform k h ∧
      Annahme.Akzeptiert E ∧ E.laden start (h.lade E.bild) = some (I.startzustand E start).2 ∧
      GuestParse tree.print tree ∧
      elaborateGuest scope tree = some (.enterVm 0 0) ∧
      E.system.IErreichbar (I.startzustand E start).2 s ∧
      E.system.ImplErreichbar (I.startzustand E start).2 s ∧
      E.system.kopf s c = some (.inr (.enterVm 0 0)) ∧
      guestMachineLaunch k.plattform.ziel s c 0 0 = some launch ∧
      BoundVirtStep h unit s c launch.core launch.vm.space launch.vm.config request
        (.exit launch.entry.resumePc reason) ∧
      I.Schritt E.einrichtung E.system k hw (s.lokal c).pc s label next ∧
      ImplSchritt E.einrichtung E.system k hw (s.lokal c).pc s label next ∧
      (next.lokal c).result = some (.vmExit reason) ∧ arm.pattern = pattern ∧
      bindVmExit 0 (next.lokal c) (Rahmen.start []) = some frame ∧
      (Befehl.waehleVariante 0 vmExitName.val vmExitLabels vmExitPayloads branches).auswerten frame =
        { frame with
          pc := 1
          lokale := if arm.pattern.payloadType.isSome then [variantPayload arm.pattern.payloadType arm.value]
            else [] }

private theorem sampleExit (entry : VirtEntry) (z : ZielDaten)
    (hypercall : VirtIntercept.hypercall ∈ entry.config.intercepts)
    (halt : VirtIntercept.halt ∈ entry.config.intercepts) (width : entry.config.guestPhysicalBits = 52)
    (pattern : VmExitPattern) :
    ∃ (request : VirtRequest) (reason : VirtExit) (sized : VirtExit.WordSized reason),
      entry.permits z request (.exit entry.resumePc reason) ∧ (VirtExit.arm reason sized).pattern = pattern := by
  cases pattern with
  | memoryFault =>
    refine ⟨.memory (2 ^ 52) .read, .memoryFault (2 ^ 52) .read .address, ?_, ?_, rfl⟩
    · change 2 ^ (52 : Nat) < 2 ^ (64 : Nat)
      omega
    · simp only [VirtEntry.permits, VirtEntry.perform, VirtEntry.translated, width, if_pos (Nat.le_refl _)]
  | portIo =>
    exact ⟨.portIo 32 (.fixed 8) .unspecified, .portIo 32 8 .write, Nat.two_pow_pos _,
      ⟨8, .write, rfl, trivial, rfl⟩, rfl⟩
  | systemRegister =>
    exact ⟨.systemRegister 4 (.fixed .read), .systemRegister 4 .read, Nat.two_pow_pos _,
      ⟨.read, rfl, rfl⟩, rfl⟩
  | hypercall =>
    let args : VirtHypercallArguments := ⟨1, fun _ => 42⟩
    refine ⟨.hypercall .unspecified, .hypercall args, Nat.two_pow_pos _, ?_, rfl⟩
    simp only [VirtEntry.permits, if_pos hypercall]
    exact ⟨args, trivial, rfl⟩
  | externalInterrupt => exact ⟨.externalInterrupt, .externalInterrupt, Nat.two_pow_pos _, rfl, rfl⟩
  | halt =>
    refine ⟨.operation .halt, .requested .halt, Nat.two_pow_pos _, ?_, rfl⟩
    simp only [VirtEntry.permits, VirtEntry.perform, if_pos halt]
  | shutdown => exact ⟨.shutdown, .shutdown, Nat.two_pow_pos _, rfl, rfl⟩
  | interruptWindow => exact ⟨.interruptWindow, .interruptWindow, Nat.two_pow_pos _, rfl, rfl⟩
  | mandatoryControl =>
    exact ⟨.host .translationControl, .mandatory .translationControl, Nat.two_pow_pos _, rfl, rfl⟩
  | intercepted =>
    refine ⟨.operation .hypercall, .requested .hypercall, Nat.two_pow_pos _, ?_, rfl⟩
    simp only [VirtEntry.permits, VirtEntry.perform, if_pos hypercall]

private theorem guestEnter_joint : GuestEnterJointAussage ∧ VmExitPatternsErfuellbarAussage := by
  obtain ⟨k, h, unit, start, name, codePrefix, s, launch, saved, hardware, row, admitted, reached, atEntry,
    live, selected, active, core, registers, changed, hypercall, halt, width, catalogue, installed⟩ :=
    guestEnterSeed_erfuellbar
  let c := entryContext
  let host := some (MemVirtHost.ofUnit h unit)
  let op : GuestProgramInstruction := .inr (.enterVm 0 0)
  let E := guestProgram k (codePrefix.map Sum.inl ++ [op]) host
  let initial := (I.startzustand E start).2
  let tree := GuestTree.enterVm name name
  let scope : GuestScope :=
    ⟨{ regionen := [], raeume := [], marken := [], vmNames := [name] }, [(name, 0, 0)], [], []⟩
  let hw : HwLauf := ⟨fun _ => ⟨some launch.core, fun _ => false, [], fun _ => false,
    false, false, 0⟩, h.politik, fun _ => false⟩
  let next := launch.save s c 0 saved .shutdown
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
  have head : E.system.kopf s c = some op := by
    change guestProgramHead k.plattform.ziel
      (fun pc => (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ [op])[pc]?) s c = some op
    have site : (codePrefix.map (Sum.inl : MemInstruction → GuestProgramInstruction) ++ [op])[(s.lokal c).pc]? =
        some op := by
      rw [atEntry, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
      rfl
    have running : s.status c = .laeuft := live
    have selection : guestMachineLaunch k.plattform.ziel s c 0 0 = some launch := selected
    simp only [guestProgramHead, GuestInstruction.enabled, running, if_pos (show c = entryContext from rfl), site, op,
      selection, Option.isSome_some, if_true]
  have elaborated : elaborateGuest scope tree = some (.enterVm 0 0) := by
    have vmName : scope.memory.slotVm name = some 0 := by
      change List.idxOf? name.val [name.val] = some 0
      simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
    simp only [elaborateGuest, tree, vmName, Option.bind_eq_bind, Option.bind_some]
    change (([(name, 0, 0)] : List (Identifier × Nat × Nat)).find?
      (fun row => row.1.val == name.val && row.2.1 == 0)).bind
        (fun row => some (GuestInstruction.enterVm 0 row.2.2)) = some (GuestInstruction.enterVm 0 0)
    simp only [List.find?_cons, beq_self_eq_true, Bool.and_self, Option.bind_some]
  have rule : guestMachineStep k.plattform.ziel 0 0 c s (.exit .shutdown .shutdown saved) [plan] next :=
    ⟨launch, plan, selected, rfl, .exit rfl (Nat.two_pow_pos _) registers⟩
  have ready : KannSchreiten hw codePrefix.length c s := ⟨launch.core, rfl, active, live⟩
  have executed : FuehrtSchrittAus E.einrichtung codePrefix.length c s next plan ⟨[], []⟩ next :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ mem => (List.not_mem_nil mem).elim, [], next, .intern, .nil _, rfl⟩
  obtain ⟨ideal, impl⟩ := guestProgramReach_host [op] reached
  have savedInVm : ∃ vm, (next.lokal c).vms[0]? = some vm ∧
      vm.vcpus[launch.index]? = some saved := by
    obtain ⟨_, _, vm, _, cpu, _⟩ := guestMachineLaunch_exact.mp selected
    simp only [next, GuestVcpuLaunch.save, Function.update_self]
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp vm).1,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp cpu).1⟩
  have loaded : E.laden start (h.lade E.bild) = some initial :=
    memProgram_geladen (code := codePrefix) hardware admitted
  constructor
  · refine ⟨k, h, unit, start, hw, scope, tree, codePrefix, s, next, launch, saved,
      hardware, row, admitted, conform, guestProgramAkzeptiert _ _ _ hardware.katalog, loaded,
      guestPrint tree, elaborated, ideal, impl, head,
      .kontext rfl ready ⟨op, head, rule⟩ executed, .kontext rfl ready ⟨op, head, rule⟩ executed,
      ?_, ?_, savedInVm, changed⟩
    · change (next.lokal c).pc = (s.lokal c).pc + 1
      simp only [next, GuestVcpuLaunch.save, Function.update_self]
    · change (next.lokal c).result = some (.vmExit .shutdown)
      simp only [next, GuestVcpuLaunch.save, Function.update_self]
  · intro pattern
    obtain ⟨request, reason, sized, permitted, selectedCase⟩ :=
      sampleExit launch.entry k.plattform.ziel hypercall halt width pattern
    have rowStep := guestEnterRow hardware row catalogue installed selected request _ permitted
    let after := launch.save s c 0 saved reason
    have rule : guestMachineStep k.plattform.ziel 0 0 c s (.exit request reason saved) [plan] after :=
      ⟨launch, plan, selected, rfl, .exit permitted sized registers⟩
    have active : KannSchreiten hw (s.lokal c).pc c s := ⟨launch.core, rfl, active, live⟩
    have executed : FuehrtSchrittAus E.einrichtung (s.lokal c).pc c s after plan ⟨[], []⟩ after :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ mem => (List.not_mem_nil mem).elim, [], after, .intern, .nil _, rfl⟩
    have result : (after.lokal c).result = some (.vmExit reason) := by
      simp only [after, GuestVcpuLaunch.save, Function.update_self]
    let branches := vmExitPayloads.map (fun payload => (1, payload.isSome))
    let arm := VirtExit.arm reason sized
    have branch : branches[arm.pattern.index.val]? = some (1, arm.pattern.payloadType.isSome) := by
      change (vmExitPayloads.map (fun payload => (1, payload.isSome)))[arm.pattern.index.val]? = _
      rw [List.getElem?_map, arm.pattern.payload_at]
      rfl
    obtain ⟨frame, bound, _, interpreted⟩ :=
      vmExitGenericMatch 0 (after.lokal c) (Rahmen.start []) reason sized branches _ _ result branch
    refine ⟨k, h, unit, start, hw, scope, tree, codePrefix.map Sum.inl ++ [op], s, after, request, reason, saved,
      launch, sized, frame, hardware, row, admitted, conform, guestProgramAkzeptiert _ _ _ hardware.katalog,
      loaded, guestPrint tree, elaborated, ideal, impl, head, selected, rowStep,
      .kontext rfl active ⟨op, head, rule⟩ executed,
      .kontext rfl active ⟨op, head, rule⟩ executed, result, selectedCase, bound, ?_⟩
    exact interpreted

theorem guestEnter_erfuellbar : GuestEnterJointAussage := guestEnter_joint.1

theorem vmExitPatterns_erfuellbar : VmExitPatternsErfuellbarAussage := guestEnter_joint.2

end Gabbro.Core.Ast.LowLevel
