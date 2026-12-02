module

public import Core.Trusted.Instr

/-
  What the hardware and the host contribute, and the only assumptions of the goal. A hardware choice `Hw`
  fixes the durations of the instructions, which outside parties the hardware confines to the cells they hold
  (an IOMMU or the host's memory protection), and whether the hardware and the host are fair. A row of the
  catalogue is a named property of hardware choices; a program selects rows, and the goal assumes exactly
  the selected rows of the one fixed catalogue. The model of the language selects rows; it never writes one.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A choice of the hardware and the host for a whole run. -/
structure Hw where
  /-- The duration of every instruction. -/
  dur : Instr → Nat
  /-- The outside parties the hardware confines to the cells they hold. -/
  confined : Ctx → Bool
  /-- Hardware and host are fair: every ready context is scheduled again. -/
  fair : Bool

/-- A row of the catalogue: a named property of hardware choices. -/
structure Row where
  name : String
  holds : Hw → Prop

end Gabbro.Core.Ref
