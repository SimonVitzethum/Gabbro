module

public import Core.Ast.LowLevel.Mem.GuestVcpuRun

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def NestedGuestCpu.WellFormed (z : ZielDaten) (cpu : NestedGuestCpu) : Prop :=
  cpu.cpu.privilege = .system ∧ z.vcpuWidth cpu.cpu.width = true ∧ cpu.cpu.pc < 2 ^ cpu.cpu.width ∧
    cpu.cpu.registers.map Prod.fst = z.vcpuRegisterNames ∧
    0 < cpu.table.config.guestPhysicalBits ∧ cpu.table.config.guestPhysicalBits ≤ z.physicalBits

/-- These operations take virtualisation control exits in the containing VM.
    The root machine resolves and checks access to physical resources separately. -/
inductive NestedGuestCommand where
  | create (cpuId pc width addressBits : Nat) (intercepts : List VirtInterceptClause)
  | map (page : Nat) (entry : Seiteneintrag)
  | enter

inductive NestedGuestControl.Command (z : ZielDaten) :
    NestedGuestControl → NestedGuestCommand → NestedGuestControl → Prop where
  | create {prior last id pc width bits clauses}
      (valid : (⟨initialVcpu z id pc width, ⟨VirtConfig.ofClauses bits clauses, []⟩⟩ : NestedGuestCpu).WellFormed z)
      (controls : clauses.all VirtInterceptClause.valid = true) :
      NestedGuestControl.Command z (.hypervisor prior last) (.create id pc width bits clauses)
        (.hypervisor (some ⟨initialVcpu z id pc width, ⟨VirtConfig.ofClauses bits clauses, []⟩⟩) last)
  | map {child : NestedGuestCpu} {last page cell}
      (mappedPage : page * z.seitengranule < 2 ^ child.table.config.guestPhysicalBits)
      (memoryKind : z.ramMappingKind cell.kind = true) :
      NestedGuestControl.Command z (.hypervisor (some child) last) (.map page cell)
        (.hypervisor (some { child with table := child.table.install page cell }) last)
  | enter {child last} :
      NestedGuestControl.Command z (.hypervisor (some child) last) .enter (.guest child)

theorem NestedGuestControl.Command.deterministic {z before command left right}
    (first : NestedGuestControl.Command z before command left)
    (second : NestedGuestControl.Command z before command right) : left = right := by
  cases first <;> cases second <;> rfl

def NestedGuestCpu.returnToHypervisor (child : NestedGuestCpu) (registers : VirtVcpu)
    (exit : NestedGuestExit) : NestedGuestControl :=
  .hypervisor (some { child with cpu := registers }) (some exit)

inductive NestedGuestDecision where
  | control (command : NestedGuestCommand)
  | hypervisorByte (address : Nat) (access : GuestByteAccess) (location : Nat)
  | guestByte (address : Nat) (access : GuestByteAccess) (location : Nat)
  | guestFault (address : Nat) (right : Speicherdienst) (reason : MmuFehler) (saved : VirtVcpu)
  | guestExit (request : VirtRequest) (reason : VirtExit) (saved : VirtVcpu)
  | hostFault (address : Nat) (right : Speicherdienst) (reason : MmuFehler) (saved : VirtVcpu)
  | hostExit (request : VirtRequest) (reason : VirtExit) (saved : VirtVcpu)
  | proceed (request : VirtRequest)

def MemVm.setNestedControl (vm : MemVm) (id : Nat) (control : NestedGuestControl) : MemVm :=
  { vm with nested := (id, control) :: vm.nested.filter (fun row => row.1 != id) }

def MemVm.createNestedVcpu (vm : MemVm) (cpu : VirtVcpu) : MemVm :=
  { vm.setNestedControl cpu.id (.hypervisor none none) with vcpus := vm.vcpus ++ [cpu] }

def evaluateNestedVcpu (z : ZielDaten) (s : MemState) (c : Kontext) (vmId id pc width : Nat) :
    Option MemFrame := do
  let frame := s.lokal c
  if MemFrame.virtCoreReady s c then
    let vm ← frame.vms[vmId]?
    if frame.virtSupported z vm.config ∧ z.vcpuWidth width ∧ pc < 2 ^ width ∧
        (vm.vcpus.all fun vcpu => vcpu.id != id) then
      let cpu := { initialVcpu z id pc width with privilege := .hyper }
      let updated := vm.createNestedVcpu cpu
      some { frame with vms := frame.vms.set vmId updated, result := some (.vcpu vmId id) }
    else none
  else none

def createNestedVcpuStep (z : ZielDaten) (vmId id pc width : Nat) (c : Kontext) (s : MemState)
    (plans : List Plan) (next : MemState) : Prop :=
  ∃ frame, evaluateNestedVcpu z s c vmId id pc width = some frame ∧ plans = [plan] ∧
    next = frame.advance c s

def NestedVcpuCreateAussage : Prop :=
  ∀ {z s c vmId cpuId pc width frame},
    evaluateNestedVcpu z s c vmId cpuId pc width = some frame →
    ∃ vm : MemVm, (s.lokal c).vms[vmId]? = some vm ∧ MemFrame.virtCoreReady s c = true ∧
      (s.lokal c).virtSupported z vm.config = true ∧ z.vcpuWidth width = true ∧ pc < 2 ^ width ∧
      (vm.vcpus.all fun old => old.id != cpuId) = true ∧
      frame = { s.lokal c with
        vms := (s.lokal c).vms.set vmId (vm.createNestedVcpu { initialVcpu z cpuId pc width with privilege := .hyper })
        result := some (.vcpu vmId cpuId) }

theorem nestedVcpuCreate : NestedVcpuCreateAussage := by
  intro z s c vmId cpuId pc width frame evaluated
  unfold evaluateNestedVcpu at evaluated
  split at evaluated
  · rename_i ready
    obtain ⟨vm, selected, evaluated⟩ := Option.bind_eq_some_iff.mp evaluated
    split at evaluated
    · rename_i checked
      obtain ⟨supported, sized, pcBound, unique⟩ := checked
      exact ⟨vm, selected, ready, supported, sized, pcBound, unique, (Option.some.inj evaluated).symm⟩
    · cases evaluated
  · cases evaluated

end Gabbro.Core.Ast.LowLevel
