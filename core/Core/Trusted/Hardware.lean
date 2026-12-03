module

public import Core.Trusted.Instr

/-
  What the hardware and the host contribute, and the only assumptions of the goal. A hardware choice `Hw`
  fixes the durations of the instructions, which outside parties the hardware confines to the cells they hold
  (an IOMMU or the host's memory protection) and the hash function. Fairness of hardware and host is not a
  field: it is a property of a run (`FairRun`), and the progress leg ranges over fair runs only. A row of the
  catalogue is a named property of hardware choices; a program selects rows, and the goal assumes exactly
  the selected rows of the one fixed catalogue `catalogue` defined here. The model of the language selects
  rows; it never writes one, and no goal theorem chooses its own catalogue.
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
  /-- How an instruction changes the state of the timing cell of its domain, given the address it accesses
      (zero when it accesses none): caches and predictors remember addresses. -/
  touch : Nat → Instr → Nat → Nat
  /-- The domains whose clock shows their own elapsed time (time-partitioned domains). -/
  isolated : Nat → Bool
  /-- The hash function the hardware computes (`hash` instruction). -/
  hash : Nat → Nat → Nat
  /-- The outside parties the hardware confines to the cells they hold. -/
  confined : Ctx → Bool
  /-- The memory may change a word by itself (radiation, row hammering, wear). -/
  faults : Bool
  /-- The timing cells the outside shares (other software on the same core or cache): it may change their
      state at any time. -/
  outsideTouches : Nat → Bool

/-- A row of the catalogue: a named property of hardware choices. -/
structure Row where
  name : String
  holds : Hw → Prop

/-- The one catalogue of rows. Row `i` is read as `i = 4 * arg + kind`: kind 0 confines the outside
    party `arg` to the cells it holds (an IOMMU or the host's memory protection); kind 1 makes the clock of
    domain `arg` show its own elapsed time; kind 2 gives domain `arg` a timing cell that no other domain
    and not the outside uses; kind 3 is reliable memory under a named defence (error correction, refresh against row
    hammering): memory holds what was written. -/
def catalogue (i : Nat) : Row :=
  match i % 4 with
  | 0 => ⟨"confined", fun h => h.confined (i / 4) = true⟩
  | 1 => ⟨"isolated", fun h => h.isolated (i / 4) = true⟩
  | 2 => ⟨"partitioned", fun h => (∀ d, d ≠ i / 4 → h.timingCell d ≠ h.timingCell (i / 4)) ∧
      h.outsideTouches (h.timingCell (i / 4)) = false⟩
  | _ => ⟨"reliable", fun h => h.faults = false⟩

end Gabbro.Core.Ref
