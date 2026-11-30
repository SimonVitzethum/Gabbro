module

public import Core.Sicherheit.Base.LoopRun.EraseStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! A body run whose loop frame carries the measure value at its head erases to the nil-bottom run
    that witnesses `BodyRel`. -/

/-- Erasure maps a run to a run of erased configurations. The erased bottom is the erasure of the
    original bottom, not `nil`; turning it into `nil` needs the no-escape invariant of the body run. -/
theorem baseSteps_erase {c target : BaseConfig} (run : BaseSteps c target) :
    BaseSteps (eraseConfig c) (eraseConfig target) := by
  induction run with
  | refl => exact .refl
  | tail step rest ih => exact .tail (baseStep_erase step) ih

end Gabbro.Core.Base.Impl

end
