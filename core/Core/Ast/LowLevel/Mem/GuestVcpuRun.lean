module

public import Core.Ast.LowLevel.Mem.GuestCompleteRun

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

structure GuestVcpuLaunch where
  core : Nat
  vm : MemVm
  index : Nat
  cpu : VirtVcpu
  entry : VirtEntry

/-- Entry identifies one local vCPU by its VM and id, on the core selected at load time.
    The same frame supplies the VM's configuration and the current stage-two binding. -/
def GuestVcpuSelected (h : Katalog.Umgebung) (u : VirtUnit) (s : MemState) (c : Kontext)
    (vmId cpuId : Nat) (launch : GuestVcpuLaunch) : Prop :=
  let frame := s.lokal c
  s.status c = .laeuft ∧ frame.virtHost = some (launch.core, MemVirtHost.ofUnit h u) ∧
  (s.kerne launch.core).stufe = .hyper ∧
  frame.vms[vmId]? = some launch.vm ∧
  (launch.vm.vcpus.map VirtVcpu.id).idxOf? cpuId = some launch.index ∧
  launch.vm.vcpus[launch.index]? = some launch.cpu ∧ launch.cpu.id = cpuId ∧ launch.cpu.privilege = .system ∧
  bindVirtEntry h.ziel s c launch.core launch.vm.space launch.vm.config = some launch.entry

/-- The register image returned by the guest may change its values. The vCPU's identity,
    register layout and execution mode are properties of the installed vCPU. The pending
    list may omit delivered vectors and preserves the order of the remaining vectors. -/
def VirtVcpu.SavedImage (before after : VirtVcpu) : Prop :=
  after.id = before.id ∧ after.width = before.width ∧ after.privilege = before.privilege ∧
    after.registers.map Prod.fst = before.registers.map Prod.fst ∧ after.pc < 2 ^ after.width ∧
    after.pendingInterrupts.Sublist before.pendingInterrupts

def GuestVcpuLaunch.save (launch : GuestVcpuLaunch) (last : MemState) (c : Kontext)
    (vmId : Nat) (saved : VirtVcpu) (reason : VirtExit) : MemState :=
  let vm := { launch.vm with vcpus := launch.vm.vcpus.set launch.index saved }
  let frame := { last.lokal c with
    pc := (last.lokal c).pc + 1
    vms := (last.lokal c).vms.set vmId vm
    result := some (.vmExit reason) }
  { last with lokal := Function.update last.lokal c frame }

/-- A finite run of the chosen vCPU restores the original host continuation and exposes
    the unit's exit code. The returned register image is an input from the unverified guest. -/
def GuestVcpuReturns (h : Katalog.Umgebung) (u : VirtUnit) (time : Nat) (s : MemState) (c : Kontext)
    (vmId cpuId : Nat) (launch : GuestVcpuLaunch) (saved : VirtVcpu)
    (traces : List (SchrittSpur Nat UInt8)) (resume : Nat) (reason : VirtExit)
    (next : MemState) : Prop :=
  GuestVcpuSelected h u s c vmId cpuId launch ∧ launch.cpu.SavedImage saved ∧
    ∃ last, GuestRunExit h u (s.lokal c).arrivalRegions c launch.core launch.vm.space
      launch.vm.config time s traces last resume reason ∧
      next = launch.save last c vmId saved reason

/-- All changes at return are the authorized graph extension, the replacement of exactly
    one vCPU record, the continuation and the exit result in the acting host frame. -/
def GuestVcpuReturnFrameAussage : Prop :=
  ∀ {k h u time s c vmId cpuId launch saved traces resume reason next},
    VirtUnitAussage k h u →
    GuestVcpuReturns h u time s c vmId cpuId launch saved traces resume reason next →
    resume = (s.lokal c).pc + 1 ∧
    next = { s with
      graph := next.graph
      lokal := Function.update s.lokal c { s.lokal c with
        pc := resume
        result := some (.vmExit reason)
        vms := (s.lokal c).vms.set vmId
          { launch.vm with vcpus := launch.vm.vcpus.set launch.index saved } } } ∧
    next.graph.ev = s.graph.ev ++
      (traces.flatMap SchrittSpur.speicher).map (fun event => ⟨event.1, event.2⟩) ∧
    (∃ vm, (next.lokal c).vms[vmId]? = some vm ∧ vm.vcpus[launch.index]? = some saved) ∧
    ∀ trace ∈ traces, trace.aussen = [] ∧ ∀ event ∈ trace.speicher,
      GuestRunByteAllowed h u (s.lokal c).arrivalRegions s c launch.core launch.vm.space
        launch.vm.config event.2.ort

theorem guestVcpuReturnFrame : GuestVcpuReturnFrameAussage := by
  intro k h u time s c vmId cpuId launch saved traces resume reason next row returns
  obtain ⟨selected, _, last, run, rfl⟩ := returns
  obtain ⟨resumeEq, frameEq, graphEq, authority⟩ := guestRunExitFrame row run
  have finalFrame : launch.save last c vmId saved reason =
    { s with
      graph := last.graph
      lokal := Function.update s.lokal c { s.lokal c with
          pc := resume
          result := some (.vmExit reason)
          vms := (s.lokal c).vms.set vmId
            { launch.vm with vcpus := launch.vm.vcpus.set launch.index saved } } } := by
    rw [frameEq, resumeEq]
    rfl
  obtain ⟨_, _, _, vm, _, cpu, _, _, _⟩ := selected
  refine ⟨resumeEq, finalFrame, graphEq, ?_, ?_⟩
  · rw [finalFrame]
    simp only [Function.update_self]
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp vm).1,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp cpu).1⟩
  · intro trace member
    obtain ⟨outside, access⟩ := authority trace member
    exact ⟨outside, fun event recorded => (access event recorded).1⟩

/-- A real VM creation and vCPU registration can be followed by entry and a shutdown return
    carrying a changed guest PC. -/
def GuestVcpuReturnFrameErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (start : AussenStart) (tables : Nat)
    (newVm : MemInstruction) (s : MemState) (launch : GuestVcpuLaunch) (saved : VirtVcpu)
    (resume : Nat) (next : MemState),
    let E := memProgram k [.newGuestSpace tables, newVm, .vmVcpu 0 0 65520 64]
      (some (MemVirtHost.ofUnit h u))
    Hardware k h ∧ VirtUnitAussage k h u ∧ E.ZulStart h start ∧ Annahme.Akzeptiert E ∧
    E.system.ImplErreichbar (I.startzustand E start).2 s ∧
    GuestVcpuReturns h u 3 s entryContext 0 0 launch saved [] resume .shutdown next ∧
    saved.pc ≠ launch.cpu.pc

end Gabbro.Core.Ast.LowLevel
