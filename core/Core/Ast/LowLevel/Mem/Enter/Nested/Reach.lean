module

public import Core.Ast.LowLevel.Mem.Enter.Nested.Source
public import Core.Ast.LowLevel.Mem.Enter.CopyReach
public import Core.Ast.LowLevel.Mem.Enter.Reach

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher Text

private theorem freshVcpu (cpus : List VirtVcpu) : ∃ id : Nat, ∀ cpu ∈ cpus, cpu.id < id := by
  induction cpus with
  | nil => exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
  | cons first rest ih =>
    obtain ⟨limit, fresh⟩ := ih
    refine ⟨max (first.id + 1) limit, ?_⟩
    intro cpu member
    rcases List.mem_cons.mp member with rfl | prior
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (fresh cpu prior) (Nat.le_max_right _ _)

private theorem appendedVcpuIndex (cpus : List VirtVcpu) (cpu : VirtVcpu)
    (fresh : ∀ earlier ∈ cpus, earlier.id < cpu.id) :
    (List.map VirtVcpu.id (cpus ++ [cpu])).idxOf? cpu.id = some cpus.length := by
  induction cpus with
  | nil => simp only [List.nil_append, List.length_nil, List.map_cons, List.map_nil, List.idxOf?_cons,
      beq_self_eq_true, if_true]
  | cons first rest tail =>
    have different : (first.id == cpu.id) = false := beq_eq_false_iff_ne.mpr
      (Nat.ne_of_lt (fresh first List.mem_cons_self))
    have later := tail (fun earlier inRest => fresh earlier (List.mem_cons_of_mem first inRest))
    simp only [List.cons_append, List.map_cons, List.length_cons, List.idxOf?_cons, different,
      Bool.false_eq_true, if_false, later, Option.map_some]

private theorem preserveNestedBinding {z} {s next : MemState} {c core slot config entry}
    (chosen : bindVirtEntry z s c core slot config = some entry)
    (cores : next.kerne = s.kerne)
    (spaces : (next.lokal c).spaces = (s.lokal c).spaces)
    (active : (next.lokal c).active = (s.lokal c).active)
    (regions : (next.lokal c).regions = (s.lokal c).regions)
    (tokens : (next.lokal c).verengt = (s.lokal c).verengt)
    (rights : next.rechte = s.rechte) (loans : next.leihen = s.leihen) :
    bindVirtEntry z next c core slot config = some { entry with resumePc := (next.lokal c).pc + 1 } := by
  unfold bindVirtEntry at chosen ⊢
  obtain ⟨space, found, chosen⟩ := Option.bind_eq_some_iff.mp chosen
  have stable : stageTwoReady z next c core slot space = stageTwoReady z s c core slot space := by
    simp only [stageTwoReady, stageTwoTableReady, cores, spaces, active, regions, tokens,
      MemFrame.covered, MemFrame.stageTwoPageReady, MemRegion.live, rights, loans]
  have current : (next.lokal c).spaces[slot]? = some space := by rw [spaces]; exact found
  refine Option.bind_eq_some_iff.mpr ⟨space, current, ?_⟩
  split at chosen
  · rename_i ready
    have currentReady : stageTwoReady z next c core slot space := stable.mpr ready
    cases Option.some.inj chosen
    simp only [if_pos currentReady] <;> rfl
  · cases chosen

theorem nestedGuestLaunch_changeControl {z s c vm cpu launch}
    (selected : nestedGuestLaunch z s c vm cpu = some launch) (control : NestedGuestControl) :
    let next := launch.update s c vm control
    let updated := launch.outer.vm.setNestedControl cpu control
    nestedGuestLaunch z next c vm cpu = some ⟨{ launch.outer with vm := updated }, control⟩ := by
  intro next updated
  obtain ⟨host, installed, boundVm, indexed, found, ready, supported, id, mode, pc, bound⟩ :=
    guestMachineLaunchAtPrivilege_exact.mp (nestedGuestLaunch_outer selected)
  have pcSame : (next.lokal c).pc = (s.lokal c).pc := by
    simp only [next, NestedGuestLaunch.update, Function.update_self]
  have entryPc : launch.outer.entry.resumePc = (s.lokal c).pc + 1 := by
    unfold bindVirtEntry at bound
    obtain ⟨_, _, computed⟩ := Option.bind_eq_some_iff.mp bound
    split at computed
    · exact congrArg VirtEntry.resumePc (Option.some.inj computed).symm
    · cases computed
  have rebound := preserveNestedBinding (next := next) bound rfl
    (by simp only [next, NestedGuestLaunch.update, Function.update_self])
    (by simp only [next, NestedGuestLaunch.update, Function.update_self])
    (by simp only [next, NestedGuestLaunch.update, Function.update_self])
    (by simp only [next, NestedGuestLaunch.update, Function.update_self]) rfl rfl
  have unchangedEntry : ({ launch.outer.entry with resumePc := (next.lokal c).pc + 1 } : VirtEntry) =
      launch.outer.entry := by rw [pcSame, ← entryPc] <;> rfl
  rw [unchangedEntry] at rebound
  have atVm : (next.lokal c).vms[vm]? = some updated := by
    obtain ⟨inVms, _⟩ := List.getElem?_eq_some_iff.mp boundVm
    simp only [next, NestedGuestLaunch.update, Function.update_self, id, updated, List.getElem?_set_self inVms]
  have atCpu : guestMachineLaunchAtPrivilege .hyper z next c vm cpu =
      some { launch.outer with vm := updated } := by
    apply guestMachineLaunchAtPrivilege_exact.mpr
    refine ⟨host, ?_, atVm, indexed, found, ?_, ?_, id, mode, pc, rebound⟩
    · simpa only [next, NestedGuestLaunch.update, Function.update_self] using installed
    · simpa only [next, NestedGuestLaunch.update, MemFrame.virtCoreReady, Function.update_self] using ready
    · simpa only [next, NestedGuestLaunch.update, updated, MemVm.setNestedControl,
        MemFrame.virtSupported, Function.update_self] using supported
  simp only [nestedGuestLaunch, atCpu, updated, MemVm.setNestedControl, List.find?_cons,
    beq_self_eq_true, if_true, Option.bind_eq_bind, Option.bind_some]

def NestedGuestCut (E : GuestMemUnit) (hw : HwLauf) (t : Nat) (c : Kontext)
    (choice : NestedGuestDecision) (s next : MemState) (trace : SchrittSpur Nat UInt8 := ⟨[], []⟩) : Prop :=
  I.Schritt E.einrichtung E.system E.katalog hw t s (.kontext c (.inr (.nested choice)), trace) next ∧
  ImplSchritt E.einrichtung E.system E.katalog hw t s (.kontext c (.inr (.nested choice)), trace) next

private theorem nestedGuestLaunch_sameMapping (z : ZielDaten) (s : MemState) (c : Kontext)
    (vm cpu : Nat) (addresses : Nat → Option Sicherheit.Adresse) (graph : SpeicherGraph Nat UInt8) :
    nestedGuestLaunch z { s with graph, buchung := { s.buchung with adresse := addresses } } c vm cpu =
      nestedGuestLaunch z s c vm cpu := by
  simp only [nestedGuestLaunch, guestMachineLaunchAtPrivilege, bindVirtEntry, stageTwoReady, stageTwoTableReady,
    MemFrame.virtCoreReady, MemFrame.virtSupported, MemFrame.covered, MemFrame.stageTwoPageReady, MemRegion.live] <;> rfl

private theorem nestedGuestByte_sameBacking {s next : MemState} {c : Kontext} {access physical location}
    (regions : (next.lokal c).regions = (s.lokal c).regions)
    (arrivals : (next.lokal c).arrivalRegions = (s.lokal c).arrivalRegions)
    (rights : next.rechte = s.rechte) (loans : next.leihen = s.leihen)
    (booking : next.buchung = s.buchung) :
    GuestMachineByteRight next c access physical location ↔ GuestMachineByteRight s c access physical location := by
  simp only [GuestMachineByteRight, GuestByteBinding, guestMachineSetup, guestMemSetup,
    Einrichtung.Zugriff, guestByteHandle, MemRegion.live, regions, arrivals, rights, loans, booking] <;> rfl

def NestedVcpuJointAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart) (hw : HwLauf)
    (codePrefix : List MemInstruction) (scope : GuestScope) (name : Identifier) (cpuId : Nat)
    (s created : MemState) (launch : NestedGuestLaunch),
    let c := entryContext
    let create : GuestProgramInstruction := .inr (.createNestedVcpu 0 cpuId 0 64)
    let enter : GuestProgramInstruction := .inr (.enterNestedVm 0 cpuId)
    let tree := GuestTree.createNestedVcpu name cpuId 0 64
    let entryTree := GuestTree.enterVm name name
    let E := guestProgram k (codePrefix.map Sum.inl ++ [create, enter]) (some (MemVirtHost.ofUnit h unit))
    Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧ hw.konform k h ∧
    Annahme.Akzeptiert E ∧ E.laden start (h.lade E.bild) = some (I.startzustand E start).2 ∧
    GuestParse tree.print tree ∧ GuestParse entryTree.print entryTree ∧
    elaborateGuest scope tree = some (.createNestedVcpu 0 cpuId 0 64) ∧
    elaborateGuest scope entryTree = some (.enterNestedVm 0 cpuId) ∧
    E.system.IErreichbar (I.startzustand E start).2 s ∧ E.system.ImplErreichbar (I.startzustand E start).2 s ∧
    I.Schritt E.einrichtung E.system k hw codePrefix.length s (.kontext c (.inl ()), ⟨[], []⟩) created ∧
    ImplSchritt E.einrichtung E.system k hw codePrefix.length s (.kontext c (.inl ()), ⟨[], []⟩) created ∧
    (created.lokal c).pc = codePrefix.length + 1 ∧ created.status c = .laeuft ∧
    (created.kerne 0).laeuft = some c ∧ (∀ t, hw.gelegenheit t 0 ∧ (hw.angebot t).crash = false) ∧
    nestedGuestLaunch k.plattform.ziel created c 0 cpuId = some launch ∧
    launch.control = .hypervisor none none ∧
    ∃ (child : NestedGuestCpu) (configured mapped running readState returned hostState : MemState)
        (value : UInt8) (readTrace : SchrittSpur Nat UInt8) (saved : VirtVcpu),
      NestedGuestCut E hw (codePrefix.length + 1) c (.control (.create 0 0 64 1 [.halt])) created configured ∧
      NestedGuestCut E hw (codePrefix.length + 2) c (.control (.map 0 ⟨0, [.read], 0, .normal⟩)) configured mapped ∧
      NestedGuestCut E hw (codePrefix.length + 3) c (.control .enter) mapped running ∧
      NestedGuestCut E hw (codePrefix.length + 4) c (.guestByte 0 (.read value) (guestByte 1 0)) running readState readTrace ∧
      NestedGuestCut E hw (codePrefix.length + 5) c (.guestExit (.operation .halt) (.requested .halt) child.cpu)
        readState returned ∧
      NestedGuestCut E hw (codePrefix.length + 6) c (.hostExit .shutdown .shutdown saved) returned hostState ∧
      (hostState.lokal c).result = some (.vmExit .shutdown) ∧ (hostState.lokal c).pc = codePrefix.length + 2 ∧
      Speicherfolge running.initial (.kontext c) running.graph [(.read value : GuestByteAccess).label (guestByte 1 0)]
        readTrace.speicher readState.graph ∧
      ∃ entered returnedTo,
        nestedGuestLaunch k.plattform.ziel running c 0 cpuId = some entered ∧ entered.control = .guest child ∧
        nestedGuestLaunch k.plattform.ziel returned c 0 cpuId = some returnedTo ∧
        returnedTo.control = .hypervisor (some child) (some (.operation (.requested .halt)))

private def nestedName : Identifier := keywordName 'v' [] (by decide) (by intro _ absent; cases absent)

theorem nestedVcpu_erfuellbar : NestedVcpuJointAussage := by
  obtain ⟨k, h, unit, start, hw, codePrefix, s, entry, hardware, row, admits, conform, reached, runs, live,
    oldPc, _, graphGood, chances, _, _, _, _, _, prepared, authority, translatesRead, _⟩ := guestCopySetup_erfuellbar
  let z := k.plattform.ziel
  let c := entryContext
  obtain ⟨core, supportedHost, vm, ready, installed, currentVm, binding, _, supported, _⟩ :=
    guestCopyBind (prepared .fromGuest)
  obtain ⟨cpuId, fresh⟩ := freshVcpu vm.vcpus
  let cpu : VirtVcpu := { initialVcpu z cpuId 0 64 with privilege := .hyper }
  let outerVm := vm.createNestedVcpu cpu
  let frame : MemFrame := { s.lokal c with vms := (s.lokal c).vms.set 0 outerVm, result := some (.vcpu 0 cpuId) }
  let created := frame.advance c s
  let create : GuestProgramInstruction := .inr (.createNestedVcpu 0 cpuId 0 64)
  let enter : GuestProgramInstruction := .inr (.enterNestedVm 0 cpuId)
  let host := some (MemVirtHost.ofUnit h unit)
  let code := codePrefix.map Sum.inl ++ [create, enter]
  let E := guestProgram k code host
  let scope : GuestScope :=
    ⟨{ regionen := [], raeume := [], marken := [], vmNames := [nestedName] }, [(nestedName, 0, cpuId)], [], [(0, cpuId)]⟩
  have unique : (vm.vcpus.all fun v => v.id != cpuId) = true :=
    List.all_eq_true.mpr fun v member => bne_iff_ne.mpr (Nat.ne_of_lt (fresh v member))
  have width : z.vcpuWidth 64 = true := by simp only [ZielDaten.vcpuWidth, beq_self_eq_true, Bool.true_or]
  have border : 0 < 2 ^ (64 : Nat) := Nat.two_pow_pos _
  have evaluated : evaluateNestedVcpu z s c 0 cpuId 0 64 = some frame := by
    have current : (s.lokal c).vms[0]? = some vm := currentVm
    have readyForCreate : MemFrame.virtCoreReady s c = true := ready
    simp only [evaluateNestedVcpu, if_pos readyForCreate, current, Option.bind_eq_bind, Option.bind_some,
      if_pos (show (s.lokal c).virtSupported z vm.config = true ∧ z.vcpuWidth 64 = true ∧
        0 < 2 ^ (64 : Nat) ∧ (vm.vcpus.all fun v => v.id != cpuId) = true from ⟨supported, width, border, unique⟩),
      cpu, frame, outerVm]
  have site : code[(s.lokal c).pc]? = some create := by
    change (codePrefix.map Sum.inl ++ [create, enter])[(s.lokal c).pc]? = some create
    have pc : (s.lokal c).pc = codePrefix.length := oldPc
    rw [pc, List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
    rfl
  have head : E.system.kopf s c = some create :=
    enabledGuestProgramHead site live (Option.isSome_iff_exists.mpr ⟨frame, evaluated⟩)
  have rule : createNestedVcpuStep z 0 cpuId 0 64 c s [plan] created := ⟨frame, evaluated, rfl, rfl⟩
  have can : KannSchreiten hw codePrefix.length c s := ⟨0, (chances _).1, runs, live⟩
  have execute : FuehrtSchrittAus E.einrichtung codePrefix.length c s created plan ⟨[], []⟩ created :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ absent => (List.not_mem_nil absent).elim, [], _, .intern, .nil _, rfl⟩
  let freshEntry : VirtEntry := { entry with resumePc := (created.lokal c).pc + 1 }
  let outer : GuestVcpuLaunch := ⟨core, outerVm, vm.vcpus.length, cpu, freshEntry⟩
  have rebound : bindVirtEntry z created c core vm.space vm.config = some freshEntry :=
    preserveNestedBinding binding rfl
      (by simp only [created, frame, MemFrame.advance, Function.update_self])
      (by simp only [created, frame, MemFrame.advance, Function.update_self])
      (by simp only [created, frame, MemFrame.advance, Function.update_self])
      (by simp only [created, frame, MemFrame.advance, Function.update_self]) rfl rfl
  have selectedVm : (created.lokal c).vms[0]? = some outerVm := by
    have current : (s.lokal c).vms[0]? = some vm := currentVm
    obtain ⟨present, _⟩ := List.getElem?_eq_some_iff.mp current
    simp only [created, frame, MemFrame.advance, Function.update_self]
    exact List.getElem?_set_self present
  have selectedCpu : outerVm.vcpus[vm.vcpus.length]? = some cpu := by
    change (vm.vcpus ++ [cpu])[vm.vcpus.length]? = some cpu
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have selectedParent : guestMachineLaunchAtPrivilege .hyper z created c 0 cpuId = some outer := by
    apply guestMachineLaunchAtPrivilege_exact.mpr
    refine ⟨supportedHost, ?_, selectedVm, appendedVcpuIndex vm.vcpus cpu fresh, selectedCpu, ?_, ?_,
      rfl, rfl, border, rebound⟩
    · simpa only [created, frame, MemFrame.advance, Function.update_self] using installed
    · simpa only [created, frame, MemFrame.advance, MemFrame.virtCoreReady, Function.update_self] using ready
    · simpa only [outer, outerVm, created, frame, MemFrame.advance, MemVm.createNestedVcpu,
        MemVm.setNestedControl, MemFrame.virtSupported, Function.update_self] using supported
  have selectedControl : outer.vm.nested.find? (fun row => row.1 == cpuId) =
      some (cpuId, .hypervisor none none) := by
    have identity : cpu.id = cpuId := rfl
    simp only [outer, outerVm, MemVm.createNestedVcpu, MemVm.setNestedControl, identity,
      List.find?_cons, beq_self_eq_true, if_true]
  have selected : nestedGuestLaunch z created c 0 cpuId = some ⟨outer, .hypervisor none none⟩ := by
    simp only [nestedGuestLaunch, selectedParent, selectedControl, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨ideal, implementation⟩ := guestProgramReach_host [create, enter] reached
  have afterPc : (created.lokal c).pc = codePrefix.length + 1 := by
    have pc : (s.lokal c).pc = codePrefix.length := oldPc
    simp only [created, frame, MemFrame.advance, Function.update_self, pc]
  refine ⟨k, h, unit, start, hw, codePrefix, scope, nestedName, cpuId, s, created, ⟨outer, .hypervisor none none⟩,
    hardware, row, admits, conform, guestProgramAkzeptiert _ _ _ hardware.katalog,
    memProgram_geladen (code := codePrefix) hardware admits, guestPrint _, guestPrint _, rfl, ?_, ideal,
    implementation, .kontext (chances _).2 can ⟨create, head, rule⟩ execute,
    .kontext (chances _).2 can ⟨create, head, rule⟩ execute, afterPc, live, runs, chances, selected, rfl, ?_⟩
  · have vmName : scope.memory.slotVm nestedName = some 0 := rfl
    simp only [elaborateGuest, vmName, Option.bind_eq_bind, Option.bind_some, scope, List.find?_cons,
      beq_self_eq_true, Bool.and_self, if_true, List.contains_cons, Bool.true_or]
  · let initial : NestedGuestLaunch := ⟨outer, .hypervisor none none⟩
    let firstChild : NestedGuestCpu := ⟨initialVcpu z 0 0 64, ⟨VirtConfig.ofClauses 1 [.halt], []⟩⟩
    let pte : Seiteneintrag := ⟨0, [.read], 0, .normal⟩
    let child := { firstChild with table := firstChild.table.install 0 pte }
    let setupState := NestedGuestControl.hypervisor (some firstChild) none
    let configured := initial.update created c 0 setupState
    let readyToMap : NestedGuestLaunch := ⟨{ outer with vm := outerVm.setNestedControl cpuId setupState }, setupState⟩
    have setupSelected : nestedGuestLaunch z configured c 0 cpuId = some readyToMap :=
      nestedGuestLaunch_changeControl selected setupState
    let mapState := NestedGuestControl.hypervisor (some child) none
    let mapped := readyToMap.update configured c 0 mapState
    let readyToEnter : NestedGuestLaunch :=
      ⟨{ readyToMap.outer with vm := readyToMap.outer.vm.setNestedControl cpuId mapState }, mapState⟩
    have mappedSelected : nestedGuestLaunch z mapped c 0 cpuId = some readyToEnter :=
      nestedGuestLaunch_changeControl setupSelected mapState
    let entered := readyToEnter.update mapped c 0 (.guest child)
    let active : NestedGuestLaunch :=
      ⟨{ readyToEnter.outer with vm := readyToEnter.outer.vm.setNestedControl cpuId (.guest child) }, .guest child⟩
    have activeSelected : nestedGuestLaunch z entered c 0 cpuId = some active :=
      nestedGuestLaunch_changeControl mappedSelected (.guest child)
    let location := guestByte 1 0
    obtain ⟨value, readEvents, readGraph, readMemory⟩ :=
      speicherzug_existiert s.initial (.kontext c) graphGood.1 graphGood.2 .lesen location .na 0
        (fun impossible => by cases impossible)
    let readIntermediate := bookGuestByte entered c location
    let readState := { readIntermediate with graph := readGraph }
    have selectedAfterRead : nestedGuestLaunch z readState c 0 cpuId = some active :=
      (nestedGuestLaunch_sameMapping z entered c 0 cpuId readIntermediate.buchung.adresse readGraph).trans activeSelected
    let childExit := NestedGuestControl.hypervisor (some child) (some (.operation (.requested .halt)))
    let returned := active.update readState c 0 childExit
    let resumed : NestedGuestLaunch :=
      ⟨{ active.outer with vm := active.outer.vm.setNestedControl cpuId childExit }, childExit⟩
    have resumedSelected : nestedGuestLaunch z returned c 0 cpuId = some resumed :=
      nestedGuestLaunch_changeControl selectedAfterRead childExit
    let savedOuter := resumed.outer.cpu
    let hostState := resumed.outer.save returned c 0 savedOuter .shutdown
    have physical : 1 ≤ k.plattform.ziel.physicalBits := by
      cases platform : k.plattform <;> simp only [platform, Plattform.ziel] <;> omega
    have childValid : firstChild.WellFormed z := by
      refine ⟨rfl, width, border, ?_, Nat.zero_lt_succ _, ?_⟩
      · simp only [firstChild, initialVcpu, List.map_map, Function.comp_def, List.map_id']
      · exact physical
    have configuredPc : (configured.lokal c).pc = codePrefix.length + 1 := by
      simp only [configured, NestedGuestLaunch.update, Function.update_self, afterPc]
    have mappedPc : (mapped.lokal c).pc = codePrefix.length + 1 := by
      simp only [mapped, NestedGuestLaunch.update, Function.update_self, configuredPc]
    have enteredPc : (entered.lokal c).pc = codePrefix.length + 1 := by
      simp only [entered, NestedGuestLaunch.update, Function.update_self, mappedPc]
    have readPc : (readState.lokal c).pc = codePrefix.length + 1 := enteredPc
    have returnedPc : (returned.lokal c).pc = codePrefix.length + 1 := by
      simp only [returned, NestedGuestLaunch.update, Function.update_self]
      exact enteredPc
    have cut {before : MemState} (atEnter : (before.lokal c).pc = codePrefix.length + 1)
        (running : before.status c = .laeuft) (runningCore : (before.kerne 0).laeuft = some c)
        (t : Nat) {launch' : NestedGuestLaunch} (ready : nestedGuestLaunch z before c 0 cpuId = some launch')
        {choice : NestedGuestDecision} {p : Plan} {intermediate after : MemState} {trace : SchrittSpur Nat UInt8}
        (action : NestedGuestAction z 0 before c launch' choice p intermediate)
        (execution : FuehrtSchrittAus E.einrichtung t c before intermediate p trace after) :
        NestedGuestCut E hw t c choice before after trace := by
      have site' : code[(before.lokal c).pc]? = some enter := by
        change (codePrefix.map Sum.inl ++ [create, enter])[(before.lokal c).pc]? = some enter
        rw [atEnter, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map]
        rw [show codePrefix.length + 1 - codePrefix.length = 1 by omega]
        rfl
      have enabled : (GuestInstruction.enterNestedVm 0 cpuId).enabled z before c = true :=
        Option.isSome_iff_exists.mpr ⟨launch', ready⟩
      have selectedHead : E.system.kopf before c = some enter := enabledGuestProgramHead site' running enabled
      have step : nestedGuestStep z 0 cpuId c before choice [p] intermediate := ⟨launch', p, ready, rfl, action⟩
      have available : KannSchreiten hw t c before := ⟨0, (chances t).1, runningCore, running⟩
      exact ⟨.kontext (chances t).2 available ⟨enter, selectedHead, step⟩ execution,
        .kontext (chances t).2 available ⟨enter, selectedHead, step⟩ execution⟩
    have createChild : NestedGuestAction z 0 created c initial (.control (.create 0 0 64 1 [.halt])) plan configured :=
      .control (.create childValid rfl) rfl
    have mapChild : NestedGuestAction z 0 configured c readyToMap (.control (.map 0 pte)) plan mapped :=
      .control (.map (by change 0 * z.seitengranule < 2 ^ (1 : Nat); rw [Nat.zero_mul]; exact Nat.two_pow_pos _) rfl) rfl
    have enterChild : NestedGuestAction z 0 mapped c readyToEnter (.control .enter) plan entered :=
      .control .enter rfl
    have internalMap : (child.table.entry active.outer.entry).translated z 0 .read = .ok (0, 0) := by
      have width : 0 < 2 ^ z.physicalBits := Nat.two_pow_pos _
      have bounds : ¬ 2 ^ z.physicalBits ≤ 0 := Nat.not_le_of_lt width
      have guestBounds : ¬ 2 ^ (1 : Nat) ≤ 0 := Nat.not_le_of_lt (Nat.two_pow_pos _)
      simp only [VirtEntry.translated, child, firstChild, NestedGuestTable.entry, NestedGuestTable.install,
        NestedGuestTable.lookup, VirtConfig.ofClauses, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
        List.find?_cons, beq_self_eq_true, if_true, Option.map_some, pte, List.mem_cons, true_or,
        if_neg guestBounds, if_neg bounds] <;> rfl
    have translation : child.table.translate active.outer.entry z 0 .read = .ok ⟨0, 0, 4096, 0⟩ :=
      nestedGuestTranslation.mpr ⟨internalMap, translatesRead⟩
    have access : GuestMachineByteRight entered c (.read value) 4096 location :=
      (nestedGuestByte_sameBacking (s := s) (next := entered) (c := c) (access := .read value)
        (physical := 4096) (location := location)
        (by simp only [entered, mapped, configured, created, frame, NestedGuestLaunch.update,
          MemFrame.advance, Function.update_self])
        (by simp only [entered, mapped, configured, created, frame, NestedGuestLaunch.update,
          MemFrame.advance, Function.update_self]) rfl rfl rfl).mpr (authority _).1
    have readChild : NestedGuestAction z 0 entered c active (.guestByte 0 (.read value) location)
        ((.read value : GuestByteAccess).plan location) readIntermediate :=
      .guestByte rfl translation access ⟨readEvents, readGraph, readMemory⟩
    have readExec : FuehrtSchrittAus E.einrichtung (codePrefix.length + 4) c entered readIntermediate
        ((.read value : GuestByteAccess).plan location) ⟨readEvents, []⟩ readState :=
      GuestByteAccess.executeWith_iff.mpr ⟨
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, readMemory⟩
    have haltExit : (child.table.entry active.outer.entry).permits z (.operation .halt)
        (.exit active.outer.entry.resumePc (.requested .halt)) := by
      simp only [VirtEntry.permits, VirtEntry.perform, child, firstChild, NestedGuestTable.entry,
        NestedGuestTable.install, VirtConfig.ofClauses,
        List.filterMap_cons, List.filterMap_nil, List.mem_cons, true_or, if_true]
    have saved : child.cpu.SavedImage child.cpu := ⟨rfl, rfl, rfl, rfl, border, List.Sublist.refl _⟩
    have childMayHalt : NestedGuestControl.guestMayHandle (.operation .halt) := True.intro
    have exitChild : NestedGuestAction z 0 readState c active (.guestExit (.operation .halt) (.requested .halt) child.cpu)
        plan returned := .guestExit rfl childMayHalt haltExit saved
    have saveOuter : resumed.outer.cpu.SavedImage savedOuter := ⟨rfl, rfl, rfl, rfl, border, List.Sublist.refl _⟩
    have hostExit : NestedGuestAction z 0 returned c resumed (.hostExit .shutdown .shutdown savedOuter) plan hostState :=
      .hostExit True.intro rfl (Nat.two_pow_pos _) saveOuter
    have hostResult : (hostState.lokal c).result = some (.vmExit .shutdown) := by
      simp only [hostState, GuestVcpuLaunch.save, Function.update_self]
    have hostPc : (hostState.lokal c).pc = codePrefix.length + 2 := by
      simp only [hostState, GuestVcpuLaunch.save, Function.update_self, returnedPc] <;> omega
    exact ⟨child, configured, mapped, entered, readState, returned, hostState, value, ⟨readEvents, []⟩, savedOuter,
      cut afterPc live runs _ selected createChild (createChild.executeQuiet rfl),
      cut configuredPc live runs _ setupSelected mapChild (mapChild.executeQuiet rfl),
      cut mappedPc live runs _ mappedSelected enterChild (enterChild.executeQuiet rfl),
      cut enteredPc live runs _ activeSelected readChild readExec,
      cut readPc live runs _ selectedAfterRead exitChild (exitChild.executeQuiet rfl),
      cut returnedPc live runs _ resumedSelected hostExit (hostExit.executeQuiet rfl), hostResult, hostPc,
      readMemory, active, resumed, activeSelected, rfl, resumedSelected, rfl⟩

end Gabbro.Core.Ast.LowLevel
