module

public import Core.Trusted.Instr

/-
  What the hardware and the host contribute, and the only assumptions of the goal. A hardware choice `Hw`
  fixes the durations of the instructions, which outside parties the hardware confines to the cells they hold
  (an IOMMU or the host's memory protection) and the hash function. Fairness of hardware and host is not a
  field: it is a property of a run (`FairRun`), and the progress leg ranges over fair runs only. A row of the
  catalogue is a named property of hardware choices; a program selects rows, and the goal assumes exactly
  the selected rows of the one fixed catalogue. The model of the language selects rows; it never writes one.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A choice of the hardware and the host for a whole run. The microarchitectural state (caches, predictors,
    buffers) is a number per timing cell; every domain uses the timing cell `timingCell d`, so domains with the
    same cell share it and domains with different cells are partitioned. -/
structure Hw where
  /-- The duration of an instruction, given the state of the timing cell of the acting domain. -/
  dur : Instr → Nat → Nat
  /-- The timing cell of each domain. -/
  timingCell : Nat → Nat
  /-- How an instruction changes the state of the timing cell of its domain. -/
  touch : Nat → Instr → Nat
  /-- The domains whose clock shows their own elapsed time (time-partitioned domains). -/
  isolated : Nat → Bool
  /-- The hash function the hardware computes (`hash` instruction). -/
  hash : Nat → Nat → Nat
  /-- The outside parties the hardware confines to the cells they hold. -/
  confined : Ctx → Bool

/-- A row of the catalogue: a named property of hardware choices. -/
structure Row where
  name : String
  holds : Hw → Prop

end Gabbro.Core.Ref
