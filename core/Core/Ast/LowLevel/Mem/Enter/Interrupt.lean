module

public import Core.Ast.LowLevel.Mem.VirtState
public import Core.Ast.LowLevel.Mem.Execution

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Enqueue on the selected vCPU while the acting core owns the hypervisor
    context. The saved guest image and the stage-two table stay in place. -/
def enqueueVirtualInterrupt (target : ZielDaten) (s : MemState) (c : Kontext)
    (vmId cpuId : Nat) (vector : UInt32) : Option MemFrame := do
  let frame := s.lokal c
  if MemFrame.virtCoreReady s c &&
      decide (target.unterstuetzt (.maskierbar vector.toNat 0)) then
    let vm ← frame.vms[vmId]?
    let index ← (vm.vcpus.map VirtVcpu.id).idxOf? cpuId
    let cpu ← vm.vcpus[index]?
    if frame.virtSupported target vm.config && decide (cpu.id = cpuId ∧ cpu.privilege = .system) then
      let queued := { cpu with pendingInterrupts := cpu.pendingInterrupts ++ [vector] }
      let changed := { vm with vcpus := vm.vcpus.set index queued }
      some { frame with
        vms := frame.vms.set vmId changed
        result := some (.virtualInterruptQueued vmId cpuId vector) }
    else none
  else none

def injectInterruptStep (target : ZielDaten) (vmId cpuId : Nat) (vector : UInt32)
    (c : Kontext) (s : MemState) (plans : List Plan) (next : MemState) : Prop :=
  ∃ frame, enqueueVirtualInterrupt target s c vmId cpuId vector = some frame ∧
    plans = [plan] ∧ next = frame.advance c s


end Gabbro.Core.Ast.LowLevel
