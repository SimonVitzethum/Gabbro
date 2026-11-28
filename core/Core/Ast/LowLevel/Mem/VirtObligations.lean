module

public import Core.Ast.LowLevel.Mem.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine

def VmNewOriginAussage : Prop :=
  ∀ {form k scope} {tree : MemTree form} {slot clauses},
    elaborateMemIn k scope tree = some (.vmNew slot clauses) →
    ∃ space, HEq tree (MemTree.vmNew space clauses) ∧
      scope.slotRaum space = some slot ∧ clauses.all VirtInterceptClause.valid = true

def VmNewMeaningAussage : Prop :=
  ∀ target s c slot clauses next,
    (MemInstruction.vmNew slot clauses).evaluate target s c = some next ↔
      ∃ core host space, let before := s.lokal c
        before.virtHost = some (core, host) ∧ (s.kerne core).laeuft = some c ∧
        (s.kerne core).stufe = .hyper ∧ before.spaces[slot]? = some space ∧
        stageTwoTableReady target s c slot space ∧ clauses.all VirtInterceptClause.valid = true ∧
        next = before.vmCreation target slot (VirtConfig.ofClauses target.physicalBits clauses)

/-- Given the selected row, the real machine creates exactly one VM if the unit can enforce
    the selected configuration. A failed probe records the failure without allocating a VM. -/
def VmNewRunAussage : Prop :=
  ∀ {k h u code start hw t s next trace slot clauses},
    let E := memProgram k code (some (MemVirtHost.ofUnit h u))
    let c := entryContext
    let config := VirtConfig.ofClauses k.plattform.ziel.physicalBits clauses
    Hardware k h → VirtUnitAussage k h u →
    E.system.ImplErreichbar (I.startzustand E start).2 s →
    E.system.kopf s c = some (.vmNew slot clauses) →
    ImplSchritt memSetup E.system k hw t s (.kontext c (), trace) next →
    ∃ core entry, start.assignment 0 = some core ∧ hw.gelegenheit t core ∧
      (s.kerne core).stufe = .hyper ∧
      bindVirtEntry h.ziel s c core slot config = some entry ∧
      (((next.lokal c).result = some (.vm (s.lokal c).vms.length) ∧
          (next.lokal c).vms = (s.lokal c).vms ++ [{ space := slot, config := config }] ∧
          ∀ request, u.step entry request (entry.perform h.ziel request)) ∨
       ((next.lokal c).result = some .virtUnsupported ∧
          (next.lokal c).vms = (s.lokal c).vms ∧
          ∀ request outcome, ¬ u.step entry request outcome))

/-- Both results occur on the implementation path after a reachable guest-space allocation. -/
def VmNewJointAussage : Prop :=
  ∀ available : Bool,
    ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (start : AussenStart) (hw : HwLauf)
      (scope : MemScope) (tree : MemTree .vmNew) (text : RawText)
      (tables : Nat) (op : MemInstruction) (s : MemState) (frame : MemFrame),
      let c := entryContext
      let E := memProgram k [.newGuestSpace tables, op] (some (MemVirtHost.ofUnit h u))
      let initial := (I.startzustand E start).2
      let createSpur := (MemInstruction.newGuestSpace tables).schrittSpur initial c
      let next := frame.advance c s
      Hardware k h ∧ VirtUnitAussage k h u ∧ E.ZulStart h start ∧ hw.konform k h ∧
      Annahme.Akzeptiert E ∧ BezeichnetMem k scope text (memUnit k op) .vmNew ∧
      MemParse text tree ∧ elaborateMemIn k scope tree = some op ∧
      (I.start E start).2 = .ok initial ∧ E.laden start (h.lade E.bild) = some initial ∧
      I.Schritt memSetup E.system k hw 0 initial (.kontext c (), createSpur) s ∧
      ImplSchritt memSetup E.system k hw 0 initial (.kontext c (), createSpur) s ∧
      E.system.IErreichbar initial s ∧ E.system.ImplErreichbar initial s ∧
      E.system.kopf s c = some op ∧ op.evaluate k.plattform.ziel s c = some frame ∧
      I.Schritt memSetup E.system k hw 1 s (.kontext c (), op.schrittSpur s c) next ∧
      ImplSchritt memSetup E.system k hw 1 s (.kontext c (), op.schrittSpur s c) next ∧
      (next.lokal c).result = some (if available then .vm 0 else .virtUnsupported)

def VmVcpuOriginAussage : Prop :=
  ∀ {form k scope} {tree : MemTree form} {vm id pc width},
    elaborateMemIn k scope tree = some (.vmVcpu vm id pc width) →
    ∃ name, HEq tree (MemTree.vmVcpu name id pc width) ∧ scope.slotVm name = some vm

def VmVcpuMeaningAussage : Prop :=
  ∀ z s c vmId id pc width next,
    (MemInstruction.vmVcpu vmId id pc width).evaluate z s c = some next →
      ∃ vm cpu, (s.lokal c).vms[vmId]? = some vm ∧
        MemFrame.virtCoreReady s c = true ∧ z.vcpuWidth width = true ∧ pc < 2 ^ width ∧
        (∀ old ∈ vm.vcpus, old.id ≠ id) ∧
        cpu.id = id ∧ cpu.pc = pc ∧ cpu.sp = 0 ∧ cpu.flags = 0 ∧ cpu.width = width ∧
        cpu.privilege = .system ∧ cpu.registers = z.vcpuRegisterNames.map (·, 0) ∧
        next.vms[vmId]? = some { vm with vcpus := vm.vcpus ++ [cpu] } ∧
        next.result = some (.vcpu vmId id)

def VmVcpuJointAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) (start : AussenStart) (scope : MemScope)
    (tree : MemTree .vmVcpu) (tables : Nat) (newVm op : MemInstruction) (s : MemState) (frame : MemFrame),
    let c := entryContext
    let E := memProgram k [.newGuestSpace tables, newVm, op] (some (MemVirtHost.ofUnit h u))
    let initial := (I.startzustand E start).2
    Hardware k h ∧ VirtUnitAussage k h u ∧ E.ZulStart h start ∧ Annahme.Akzeptiert E ∧
    (I.start E start).2 = .ok initial ∧ E.laden start (h.lade E.bild) = some initial ∧
    BezeichnetMem k scope tree.print (memUnit k op) .vmVcpu ∧
    MemParse tree.print tree ∧ elaborateMemIn k scope tree = some op ∧
    E.system.IErreichbar initial s ∧ E.system.ImplErreichbar initial s ∧
    E.system.kopf s c = some op ∧ op.evaluate k.plattform.ziel s c = some frame ∧
    E.system.ISchritt c s () [op.schrittPlan s c] (frame.advance c s) ∧
    E.system.ImplSchritt c s () [op.schrittPlan s c] (frame.advance c s) ∧
    frame.result = some (.vcpu 0 0)

end Gabbro.Core.Ast.LowLevel
