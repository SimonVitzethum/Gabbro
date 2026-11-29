module

@[expose] public section

namespace Gabbro.Core.Katalog

/-- How a target row partitions one shared piece of microarchitectural state between domains.
    A row names only a mechanism it offers; a mechanism it does not name stays free. -/
inductive PartitionKind where
  | pageColors
  | ways
  | slices
  deriving DecidableEq, Repr

/-- The category of a named shared state. Caches carry their level, so each level is its own
    named state. The list of kinds is open: a further category is a constructor at the end. -/
inductive TimingStateKind where
  | cache (level : Nat)
  | tlb
  | branchPredictor
  | prefetcher
  | interconnect
  deriving DecidableEq, Repr

/-- One piece of shared microarchitectural state named by a target row. `partitionable` and
    `flushable` say what the row offers; both absent leaves the state unprotected. `cost` is
    the row's declared cost of handling this state at a domain switch, in hardware cycles. -/
structure SharedTimingState where
  name : String
  kind : TimingStateKind
  partitionable : Option PartitionKind := none
  flushable : Bool := false
  cost : Nat := 0
  deriving DecidableEq, Repr

/-- A target's timing row is the open list of named shared states the platform row declares.
    The empty list is the default: a platform that declares nothing stays unrestricted. -/
abbrev TimingRow := List SharedTimingState

/-- Every name occurs once and names a state. Nothing is claimed about states the row omits. -/
def TimingRow.gut (row : TimingRow) : Prop :=
  (row.map SharedTimingState.name).Nodup ∧
  ∀ s ∈ row, s.name ≠ ""

/-- The names a row partitions, each paired with the mechanism the row declares. -/
def TimingRow.partitions (row : TimingRow) : List (String × PartitionKind) :=
  row.filterMap fun s => s.partitionable.map fun kind => (s.name, kind)

/-- The names a row can reset by a named flush. -/
def TimingRow.flushes (row : TimingRow) : List String :=
  (row.filter fun s => s.flushable = true).map SharedTimingState.name

end Gabbro.Core.Katalog
