module

public import Core.Ast.LowLevel.Mem.Proofs.VirtNewReach
public import Core.Ast.LowLevel.Mem.GuestVcpuRun
public import Core.Ast.LowLevel.Mem.GuestMachine
import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine

theorem vmVcpuOrigin : VmVcpuOriginAussage := by
  intro form k scope tree vm id pc width resolved
  cases tree
  case vmVcpu name sid spc swidth =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem] at resolved
    obtain ⟨index, found, equal⟩ := Option.map_eq_some_iff.mp resolved
    cases equal
    exact ⟨name, HEq.rfl, found⟩
  case vmNew =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem] at resolved
    split at resolved <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at resolved
  case mapSpace space address frames rights kind =>
    cases kind <;> simp only [elaborateMemIn, elaborateMemAt] at resolved
    all_goals
      first
      | (split at resolved <;> simp only [elaborateMem, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
          exists_false] at resolved)
      | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, reduceCtorEq, and_false, exists_false, ite_eq_right_iff] at resolved
  all_goals
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.map_eq_some_iff,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at resolved

theorem vmVcpuMeaning : VmVcpuMeaningAussage := by
  intro z s c vmId id pc width next evaluated
  change evaluateVmVcpu z s c vmId id pc width = some next at evaluated
  obtain ⟨vm, authorized, found, bits, entry, unique, rfl⟩ := evaluateVmVcpu_exact.mp evaluated
  refine ⟨vm, initialVcpu z id pc width, found, authorized, bits, entry, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · intro old member
    exact bne_iff_ne.mp (List.all_eq_true.mp unique old member)
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1

theorem memHead_append_of_some {z code s c op} (suffix : List MemInstruction)
    (head : memHead z code s c = some op) : memHead z (code ++ suffix) s c = some op := by
  obtain ⟨running, checked, selected⟩ := memHead_auswahl head
  rcases selected with ⟨context, source, fetched, dispatched⟩ | ⟨context, handler⟩
  · simp only [memHead, running, if_pos context, Option.bind_eq_bind,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp fetched).1,
      fetched, Option.bind_some, dispatched, checked, if_true]
  · obtain ⟨name, _, _, _, fetched, _⟩ := memHandlerHead_site handler
    have extended : memHandlerHead (code ++ suffix) s c = some op := by
      cases c <;> try cases handler
      simpa only [memHandlerHead, Bool.not_false, if_true, memHandlerHeadFor,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp fetched).1]
        using handler
    simp only [memHead, running, if_neg context, Option.bind_eq_bind, extended,
      Option.bind_some, checked, if_true]

theorem bindVirtEntry_updateVm {z s c core slot config entry}
    (bound : bindVirtEntry z s c core slot config = some entry)
    (vms : List MemVm) (result : Option MemResult) :
    bindVirtEntry z (({ s.lokal c with vms, result } : MemFrame).advance c s)
      c core slot config = some { entry with resumePc := entry.resumePc + 1 } := by
  obtain ⟨table, found, ready, rfl⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bound
  apply (stageTwoBinding _ _ _ _ _ _ _).mpr
  refine ⟨table, ?_, ?_, ?_⟩
  · simpa only [MemFrame.advance, Function.update_self] using found
  · simpa only [stageTwoReady, stageTwoTableReady, MemFrame.advance, Function.update_self,
      MemFrame.covered, MemFrame.stageTwoPageReady, MemRegion.live] using ready
  · simp only [MemFrame.advance, Function.update_self]

/-- A booted host can reach the entry immediately after creating a VM and declaring its vCPU. -/
def GuestEnterSeedAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (unit : VirtUnit) (start : AussenStart) (name : Identifier)
    (code : List MemInstruction) (s : MemState) (launch : GuestVcpuLaunch) (saved : VirtVcpu),
    let host := some (MemVirtHost.ofUnit h unit)
    let E := memProgram k code host
    Hardware k h ∧ VirtUnitAussage k h unit ∧ E.ZulStart h start ∧
    E.system.ImplErreichbar (I.startzustand E start).2 s ∧
    (s.lokal entryContext).pc = code.length ∧ s.status entryContext = .laeuft ∧
    guestMachineLaunch k.plattform.ziel s entryContext 0 0 = some launch ∧
    (s.kerne launch.core).laeuft = some entryContext ∧ launch.core < h.kernzahl ∧
    launch.cpu.SavedImage saved ∧ saved.pc ≠ launch.cpu.pc ∧
    VirtIntercept.hypercall ∈ launch.entry.config.intercepts ∧
    VirtIntercept.halt ∈ launch.entry.config.intercepts ∧ launch.entry.config.guestPhysicalBits = 52 ∧
    (s.lokal entryContext).deviceCatalogue = some k ∧
    (s.lokal entryContext).virtHost = some (launch.core, MemVirtHost.ofUnit h unit)

private theorem vmVcpu_joint :
    VmVcpuJointAussage ∧ GuestVcpuReturnFrameErfuellbarAussage ∧ GuestEnterSeedAussage := by
  obtain ⟨k, h, unit, start, hw, originalScope, originalTree, _, tables, newVm, before, made,
    hardware, row, admitted, _, _, _, _, resolved, started, loaded, _, first, _, reached,
    headVm, evalVm, _, second, result, canonical, physicalBits⟩ := vmNewExitSetup_erfuellbar true
  cases originalTree with
  | vmNew name clauses =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem] at resolved
    split at resolved
    · obtain ⟨guestSpace, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
      let create := MemInstruction.newGuestSpace tables
      let createVm := MemInstruction.vmNew guestSpace clauses
      let c := entryContext
      let z := k.plattform.ziel
      let host := some (MemVirtHost.ofUnit h unit)
      let old := memProgram k [create, createVm] host
      let initial := (I.startzustand old start).2
      let s := made.advance c before
      let scope : MemScope := { regionen := [], raeume := [], marken := [], vmNames := [name] }
      let op := MemInstruction.vmVcpu 0 0 65520 64
      let tree := MemTree.vmVcpu name 0 65520 64
      let E := memProgram k [create, createVm, op] host
      let config := VirtConfig.ofClauses z.physicalBits clauses
      obtain ⟨core, entry, assigned, _, hyper, bound, outcome⟩ :=
        vmNewRun (start := start) hardware row reached headVm second
      have output : (s.lokal c).result = some (.vm 0) := result
      obtain ⟨appended, length, unitStep⟩ :
          (s.lokal c).vms = (before.lokal c).vms ++ [{ space := guestSpace, config := config }] ∧
          (before.lokal c).vms.length = 0 ∧
          (∀ request, unit.step entry request (entry.perform h.ziel request)) := by
        rcases outcome with success | unsupported
        · exact ⟨success.2.1, MemResult.vm.inj (Option.some.inj (success.1.symm.trans output)), success.2.2⟩
        · cases Option.some.inj (output.symm.trans unsupported.1)
      let vm : MemVm := { space := guestSpace, config := config }
      have found : (s.lokal c).vms[0]? = some vm := by
        rw [appended, List.getElem?_append_right (Nat.le_of_eq length), length]
        rfl
      have authorized : MemFrame.virtCoreReady s c = true := by
        have prior : MemFrame.virtCoreReady before c = true :=
          MemInstruction.coreReady_of_evaluate evalVm
        change (s.lokal c).virtHost.any (fun (core, _) =>
          decide ((before.kerne core).laeuft = some c ∧ (before.kerne core).stufe = .hyper)) = true
        rw [show (s.lokal c).virtHost = (before.lokal c).virtHost from made.advance_virtHost c c before]
        exact prior
      let frame : MemFrame := { s.lokal c with
        vms := (s.lokal c).vms.set 0 { vm with vcpus := [initialVcpu z 0 65520 64] }
        result := some (.vcpu 0 0) }
      have evaluated : op.evaluate z s c = some frame :=
        evaluateVmVcpu_exact.mpr ⟨vm, authorized, found, rfl,
          by change 65520 < 2 ^ (64 : Nat); omega, rfl, rfl⟩
      obtain ⟨firstOp, intermediate, firstHead, firstEval, _, firstNext⟩ := memKontextSchrittGenau first
      have headShape : firstOp = create := by
        change (if (create.evaluate z initial c).isSome then some create else none) =
          some firstOp at firstHead
        split at firstHead
        · exact (Option.some.inj firstHead).symm
        · cases firstHead
      subst firstOp
      have firstHead' : E.system.kopf initial c = some create :=
        memHead_append_of_some (z := z) (code := [create, createVm]) (s := initial) (c := c) [op] firstHead
      have middleHead' : E.system.kopf before c = some createVm :=
        memHead_append_of_some (z := z) (code := [create, createVm]) (s := before) (c := c) [op] headVm
      have afterPc : (s.lokal c).pc = 2 := by
        simp only [s, MemFrame.advance, Function.update_self]
        rw [firstNext]
        simp only [create, MemInstruction.successor, MemInstruction.interior,
          MemFrame.advance, Function.update_self]
        rfl
      have live : s.status c = .laeuft := by
        rw [show s.status c = before.status c from rfl, firstNext]
        rfl
      have lastHead : E.system.kopf s c = some op := by
        change memHead z [create, createVm, op] s c = some op
        unfold memHead
        rw [live, if_pos rfl, afterPc]
        change (if (op.evaluate z s c).isSome then some op else none) = some op
        rw [evaluated]
        rfl
      have firstRule : create.step z c initial () [create.schrittPlan initial c] before :=
        ⟨intermediate, firstEval, rfl, firstNext⟩
      have vmRule : createVm.step z c before () [createVm.schrittPlan before c] s :=
        ⟨made, evalVm, rfl, rfl⟩
      have rule : op.step z c s () [op.schrittPlan s c] (frame.advance c s) :=
        ⟨frame, evaluated, rfl, rfl⟩
      have parsed := (memDruckKern .vmVcpu tree).2
      have elaborated : elaborateMemIn k scope tree = some op := by
        change (List.idxOf? name.val [name.val]).map (fun vm => .vmVcpu vm 0 65520 64) = some op
        simp only [List.idxOf?_cons, beq_self_eq_true, if_true, Option.map_some, op]
      have ideal : E.system.IErreichbar initial s :=
        .schritt c () [createVm.schrittPlan before c]
          (.schritt c () [create.schrittPlan initial c] .start ⟨create, firstHead', firstRule⟩)
          ⟨createVm, middleHead', vmRule⟩
      have impl : E.system.ImplErreichbar initial s :=
        .schritt c () [createVm.schrittPlan before c]
          (.schritt c () [create.schrittPlan initial c] .start ⟨create, firstHead', firstRule⟩)
          ⟨createVm, middleHead', vmRule⟩
      have accepted := memProgramAkzeptiert k [create, createVm, op] hardware.katalog host
      constructor
      · exact ⟨k, h, unit, start, scope, tree, tables, createVm, op, s, frame, hardware, row,
          admitted, accepted, started, loaded, ⟨tree, parsed, op, elaborated, rfl⟩, parsed,
          elaborated, ideal, impl, lastHead, evaluated, ⟨op, lastHead, rule⟩, ⟨op, lastHead, rule⟩, rfl⟩
      · let cpu := initialVcpu z 0 65520 64
        let populated := { vm with vcpus := [cpu] }
        let post := frame.advance c s
        let launch : GuestVcpuLaunch :=
          ⟨core, populated, 0, cpu, { entry with resumePc := entry.resumePc + 1 + 1 }⟩
        let saved := { cpu with pc := cpu.pc + 1 }
        obtain ⟨_, _, _, _, _, _, _, _, _, creation⟩ := (vmNewMeaning _ _ _ _ _ _).mp evalVm
        have madeShape : made = { before.lokal c with
            vms := (before.lokal c).vms ++ [vm]
            result := some (.vm (before.lokal c).vms.length) } := by
          rw [creation]
          unfold MemFrame.vmCreation
          split
          · rfl
          · rename_i refused
            have failed : (s.lokal c).result = some .virtUnsupported := by
              simp only [s, MemFrame.advance, Function.update_self, creation, MemFrame.vmCreation,
                if_neg refused]
            cases Option.some.inj (output.symm.trans failed)
        have boundAfterVm : bindVirtEntry h.ziel s c core guestSpace config =
            some { entry with resumePc := entry.resumePc + 1 } := by
          change bindVirtEntry h.ziel (made.advance c before) c core guestSpace config = _
          rw [madeShape]
          exact bindVirtEntry_updateVm bound _ _
        have afterBootHost : (post.lokal c).virtHost = some (core, MemVirtHost.ofUnit h unit) := by
          rw [frame.advance_virtHost c c s, made.advance_virtHost c c before, firstNext,
            MemInstruction.successor_lokal, (create.interior_loader intermediate c c initial).2.2]
          change (host.bind fun h => (start.assignment 0).map (·, h)) = _
          rw [assigned]
          rfl
        have registered : (post.lokal c).vms[0]? = some populated := by
          simp only [post, MemFrame.advance, Function.update_self, frame]
          exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1
        have selected : GuestVcpuSelected h unit post c 0 0 launch :=
          ⟨live, afterBootHost, hyper, registered, rfl, rfl, rfl, rfl, bindVirtEntry_updateVm boundAfterVm _ _⟩
        have returnRegisters : cpu.SavedImage saved :=
          ⟨rfl, rfl, rfl, rfl, by change 65521 < 2 ^ (64 : Nat); omega, List.Sublist.refl _⟩
        have exitStep : BoundVirtStep h unit post c core guestSpace config .shutdown
            (.exit launch.entry.resumePc .shutdown) := by
          obtain ⟨catalogue, assignedCore, enabled, _⟩ := (row _ _ _).mp (unitStep .shutdown)
          exact ⟨launch.entry, selected.2.2.2.2.2.2.2.2, (row _ _ _).mpr
            ⟨catalogue, assignedCore, enabled, rfl⟩⟩
        have reached : E.system.ImplErreichbar initial post :=
          .schritt c () [op.schrittPlan s c] impl ⟨op, lastHead, rule⟩
        have changedPc : saved.pc ≠ launch.cpu.pc := by
          change 65521 ≠ 65520
          omega
        constructor
        · exact ⟨k, h, unit, start, tables, createVm, post, launch, saved, launch.entry.resumePc,
            launch.save post c 0 saved .shutdown, hardware, row, admitted, accepted, reached,
            ⟨selected, returnRegisters, post, ⟨.nil 3 post, .shutdown, exitStep⟩, rfl⟩, changedPc⟩
        · have binding := selected.2.2.2.2.2.2.2.2
          obtain ⟨guestTable, _, tableReady, installedEntry⟩ :=
            (stageTwoBinding _ _ _ _ _ _ _).mp binding
          obtain ⟨packet, packetBound, exits⟩ := exitStep
          cases Option.some.inj (packetBound.symm.trans binding)
          obtain ⟨present, coreBound, supports, _⟩ := (row _ _ _).mp exits
          have catalogue : (post.lokal c).deviceCatalogue = some k := by
            rw [frame.advance_deviceCatalogue, made.advance_deviceCatalogue, firstNext,
              MemInstruction.successor_lokal, (create.interior_loader intermediate c c initial).1]
            rfl
          have coreBound' : core < h.kernzahl := by
            simpa only [installedEntry] using coreBound
          have supports' : unit.supports core config = true := by
            simpa only [installedEntry] using supports
          have ready : MemFrame.virtCoreReady post c = true := by
            simp only [MemFrame.virtCoreReady, afterBootHost, Option.any_some]
            exact decide_eq_true ⟨tableReady.1, hyper⟩
          have supported : (post.lokal c).virtSupported z config = true := by
            have selected : decide (k.plattform.ziel = z ∧ k.enthaelt .virtUnit) = true :=
              decide_eq_true ⟨rfl, present⟩
            have count : decide (core < h.kernzahl) = true := decide_eq_true coreBound'
            simp only [MemFrame.virtSupported, afterBootHost, catalogue, Option.any_some,
              MemVirtHost.ofUnit, count, selected, supports', Bool.and_self]
          have zBinding : bindVirtEntry z post c launch.core launch.vm.space launch.vm.config =
              some launch.entry := by
            change bindVirtEntry k.plattform.ziel post c launch.core launch.vm.space launch.vm.config = _
            rw [← hardware.ziel]
            exact binding
          have machineBound : guestMachineLaunch z post c 0 0 = some launch :=
            guestMachineLaunch_exact.mpr ⟨_, afterBootHost, registered, rfl, rfl, ready, supported,
              rfl, rfl, by change 65520 < 2 ^ (64 : Nat); omega, zBinding⟩
          have atEntry : (post.lokal c).pc = 3 := by
            simp only [post, MemFrame.advance, Function.update_self, afterPc]
          have clausesEq : clauses = [.hypercall, .halt] := (MemInstruction.vmNew.inj canonical).2
          have configEq : launch.entry.config = config := by rw [installedEntry]
          have hypercall : VirtIntercept.hypercall ∈ launch.entry.config.intercepts := by
            rw [configEq]
            change VirtIntercept.hypercall ∈ (VirtConfig.ofClauses z.physicalBits clauses).intercepts
            rw [clausesEq]
            exact List.Mem.head _
          have halt : VirtIntercept.halt ∈ launch.entry.config.intercepts := by
            rw [configEq]
            change VirtIntercept.halt ∈ (VirtConfig.ofClauses z.physicalBits clauses).intercepts
            rw [clausesEq]
            exact List.Mem.tail _ (List.Mem.head _)
          have width : launch.entry.config.guestPhysicalBits = 52 := by
            rw [configEq]
            exact physicalBits
          exact ⟨k, h, unit, start, name, [create, createVm, op], post, launch, saved, hardware, row,
            admitted, reached, atEntry, live, machineBound, tableReady.1, coreBound', returnRegisters,
            changedPc, hypercall, halt, width, catalogue, afterBootHost⟩
    · cases resolved

theorem vmVcpu_erfuellbar : VmVcpuJointAussage := vmVcpu_joint.1

theorem guestVcpuReturnFrame_erfuellbar : GuestVcpuReturnFrameErfuellbarAussage :=
  vmVcpu_joint.2.1

theorem guestEnterSeed_erfuellbar : GuestEnterSeedAussage := vmVcpu_joint.2.2

end Gabbro.Core.Ast.LowLevel
