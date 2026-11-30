module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- The device-phase rule is refutable: changing a device phase without a writable device handle
    violates it. -/
theorem devicePhase_refutable : ∃ init steps, ¬ DevicePhase init steps :=
  refDevicePhaseViolated

end Gabbro.Core.Ref
