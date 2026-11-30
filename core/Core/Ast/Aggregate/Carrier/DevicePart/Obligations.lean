module

public import Core.Ast.Aggregate.Carrier.DevicePart.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.DevicePart

open Gabbro.Core.Text Katalog

/-- Every device-layout form prints to exactly its canonical token production. -/
def DevicePartPrintAussage : Prop :=
  ∀ (form : DevicePartForm) (tree : DevicePartTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Soundness. Resolution never invents a device part: every returned duty
    satisfies the specification read from the written tree and device layout. -/
def DevicePartSoundAussage : Prop :=
  ∀ (form : DevicePartForm) (tree : DevicePartTree form) (scope : DevicePartScope),
    match resolveDevicePart scope tree with
    | some duty => DevicePartDuty.correct tree scope duty
    | none => True

/-- Non-degeneracy. Each form has a written declaration, a device layout and a
    duty that satisfy the specification jointly. -/
def DevicePartErfuellbarAussage : Prop :=
  ∀ (form : DevicePartForm), ∃ (tree : DevicePartTree form) (scope : DevicePartScope)
    (duty : DevicePartDuty),
    DevicePartDuty.correct tree scope duty ∧ resolveDevicePart scope tree = some duty

def DevicePartFormAussage : Prop :=
  DevicePartPrintAussage ∧ DevicePartErfuellbarAussage

def DevicePartAussage : Prop :=
  DevicePartFormAussage ∧ DevicePartSoundAussage

end Gabbro.Core.Ast.DevicePart
