module

public import Core.Trusted.Ref.Order

/- A run of machine A without device memory has no order through a device. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step creates no device memory. -/
def Step.makesNoDevice : Step → Bool
  | .alloc _ _ _ _ kind .. => kind != .device
  | .allocFresh _ _ _ _ kind .. => kind != .device
  | _ => true

theorem noDeviceSync {run : Run} (h : run.all Step.makesNoDevice = true) {i j : Nat} : ¬ deviceSync run i j := by
  rintro ⟨w, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨a, _, ha, _⟩, _⟩
  cases hs : run[a]? with
  | none => rw [hs] at ha; cases ha
  | some st =>
    have h1 := List.all_eq_true.mp h st (List.mem_of_getElem? hs)
    rw [hs] at ha
    cases st with
    | alloc | allocFresh => cases ha; cases h1
    | _ => cases ha

end Gabbro.Core.Ref
