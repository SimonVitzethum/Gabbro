module

public import Core.Ast.Aggregate.Carrier.DevicePart.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.DevicePart

/-- The complete proved statement of the device-layout declaration family.
    Every statement is proved; none of them is a premise of acceptance. -/
theorem devicePartForm_aussage : DevicePartFormAussage :=
  ⟨devicePart_print, devicePart_erfuellbar⟩

theorem devicePart_aussage : DevicePartAussage :=
  ⟨devicePartForm_aussage, devicePart_sound⟩

end Gabbro.Core.Ast.DevicePart
