module

public import Core.Trusted.Proofs.Platform.FirstAccess

/-
  The devices of `LibAB` whose program goes from its entry to a memory access without a branch. The other programs (a
  block device, a security module, a scrubber, an interrupt controller, a watchdog, a display) come to theirs over a
  branch, an answer or an allocation; none of them asks whether it holds the handle it picks.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

theorem opens_program (p : DeviceParams) : ∀ v ∈ [Device.barrier, .rayTracing, .texture, .commandProcessor, .matrix,
    .monitor, .vcpu, .dma, .uart, .nic, .iommu, .mmu, .timingFlush, .perfCounter, .microcode, .persistence, .rng,
    .timer, .power, .watch, .rtc], opens (v.program p) = true := by
  intro v hv
  repeat (rcases List.mem_cons.mp hv with rfl | hv; · rfl)
  cases hv

end Gabbro.Core.LibAB
