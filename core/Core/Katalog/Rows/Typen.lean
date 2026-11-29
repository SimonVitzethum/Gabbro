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

/-- A hardware thread: a logical core number and the physical core it belongs to. Two threads are
    siblings exactly when they name the same physical core. -/
structure Core where
  thread : Nat
  group : Nat
  deriving DecidableEq, Repr

/-- The core topology of a target row: logical core numbers are mapped to physical core groups.
    A core the row does not name forms its own group, so the empty row restricts nothing. -/
structure SmtTopology where
  groups : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The physical group a logical core belongs to under a topology. -/
def SmtTopology.groupOf (t : SmtTopology) (k : Nat) : Nat :=
  (t.groups.find? (fun p => p.1 == k)).map Prod.snd |>.getD k

/-- The hardware thread the topology assigns to a logical core number. -/
def SmtTopology.coreOf (t : SmtTopology) (k : Nat) : Core :=
  ⟨k, t.groupOf k⟩

/-- Two hardware threads are siblings when they belong to one physical core. -/
abbrev Core.sibling (k₁ k₂ : Core) : Prop :=
  k₁.group = k₂.group

/-- The topology that assigns every logical core its own physical group. -/
def SmtTopology.default : SmtTopology := ⟨[]⟩

/-- Under the default topology a core is its own group. -/
theorem SmtTopology.default_groupOf (k : Nat) : SmtTopology.default.groupOf k = k := by
  simp only [SmtTopology.default, SmtTopology.groupOf, List.find?_nil, Option.map_none,
    Option.getD_none]

/-- Under the default topology two distinct logical cores are never siblings. -/
theorem SmtTopology.default_coreOf_sibling {k₁ k₂ : Nat}
    (h : Core.sibling (SmtTopology.default.coreOf k₁) (SmtTopology.default.coreOf k₂)) :
    k₁ = k₂ := by
  unfold Core.sibling SmtTopology.coreOf at h
  rw [SmtTopology.default_groupOf k₁, SmtTopology.default_groupOf k₂] at h
  exact h

end Gabbro.Core.Katalog
