module

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Address-space classes an accelerator row names for its regions. A class the
    row does not name stays free; omission excludes no hardware property. -/
inductive AccelSpaceClass where
  | global
  | shared
  | perLane
  deriving DecidableEq, Repr

/-- Element formats a matrix unit may offer. The format is a vendor-neutral
    identity; which GIR cell a format tiles into belongs to the target table.
    `f8` is the OCP FP8 E4M3 format (bias 7, no infinities); `f8e5m2` is the
    OCP FP8 E5M2 format (bias 15, with infinities); `f4` is the OCP FP4 E2M1
    format (bias 1, no infinities, no NaN); `i4` is the signed 4-bit integer. -/
inductive MmaFormat where
  | f16
  | bf16
  | f8
  | i8
  | tf32
  | f8e5m2
  | f4
  | i4
  deriving DecidableEq, Repr

/-- What the row answers when a fence has not been completed within its limit. -/
inductive AccelCompletionStatus where
  | answered
  | hung
  deriving DecidableEq, Repr

/-- A special computation unit named by the row. A unit not named tiles into
    ordinary GIR cells; its absence from a row promises nothing about hardware. -/
inductive AccelUnit where
  | mma (formats : List MmaFormat)
  | rayIntersect
  | rayTraverse
  | textureSample
  deriving DecidableEq, Repr

/-- Rights a `map` into the accelerator's address space may carry. -/
inductive AccelMapRight where
  | read
  | readWrite
  deriving DecidableEq, Repr

/-- The accelerator's own address space. `mmu` says the row provides a trusted
    translation for `map`, turning a lent region into an `accel<r>` address.
    `pageFormat` is the vendor-neutral identity of the page-table format the
    driver writes; the row narrows no other MMU's format. -/
structure AccelAddressSpace where
  mmu : Bool
  pageFormat : Nat
  mapRights : List AccelMapRight
  deriving DecidableEq, Repr

/-- One submission ring. The doorbell offset is relative to the device window;
    `entryBytes` is the size of one dispatch entry. -/
structure AccelRing where
  doorbellOffset : Nat
  entryBytes : Nat
  deriving DecidableEq, Repr

/-- Completion of a fence is a device answer. `timeoutCycles` is the row's time
    limit; `onTimeout` is the answer when no completion arrives. -/
structure AccelCompletion where
  timeoutCycles : Nat
  onTimeout : AccelCompletionStatus
  deriving DecidableEq, Repr

/-- Reset and quarantine are independent capabilities named by the row. -/
structure AccelRecovery where
  reset : Bool
  quarantine : Bool
  deriving DecidableEq, Repr

/-- A capability named by an accelerator row. Capabilities are granted only by
    a row; their absence in a row is openness, not exclusion. -/
inductive AccelCapability where
  | mapSpace
  | submit
  | completion
  | reset
  | quarantine
  | memory (cls : AccelSpaceClass)
  | unit (u : AccelUnit)
  deriving DecidableEq, Repr

/-- The dispatch-layout identity K: a packet pairs kernel code and a typed
    argument record of the same kernel under this layout. -/
abbrev DispatchLayout := Nat

/-- One accelerator catalogue row (LOW-LEVEL-SYNTAX-PLAN §4.20, MACHINE-IR-PLAN
    §4.4). Only what the row names is guaranteed; everything else stays free.
    `independentScheduling` is a silicon property of the row: with `true` the
    hardware may schedule the lanes of one subgroup independently, so a lane
    may wait for another lane of the same subgroup; with `false` the checker
    refuses every such wait. The default `false` keeps every existing row at
    its proved meaning. -/
structure AcceleratorRow where
  space : AccelAddressSpace
  rings : List AccelRing
  dispatchLayout : DispatchLayout
  completion : AccelCompletion
  recovery : AccelRecovery
  memories : List AccelSpaceClass
  units : List AccelUnit
  independentScheduling : Bool := false
  deriving DecidableEq, Repr

/-- What a row grants of a capability. -/
def AcceleratorRow.capability (row : AcceleratorRow) (c : AccelCapability) : Prop :=
  match c with
  | .mapSpace => row.space.mmu = true
  | .submit => row.rings ≠ []
  | .completion => 0 < row.completion.timeoutCycles ∧ row.completion.onTimeout = .hung
  | .reset => row.recovery.reset = true
  | .quarantine => row.recovery.quarantine = true
  | .memory cls => cls ∈ row.memories
  | .unit u => u ∈ row.units

/-- A well-formed row describes a device: positive sizes and time limit,
    distinct names, and a non-empty format list for a matrix unit. No hardware
    assumption is narrowed by these structural conditions. -/
def AcceleratorRow.gut (row : AcceleratorRow) : Prop :=
  row.space.mmu = true ∧
  row.space.mapRights.Nodup ∧
  row.rings ≠ [] ∧
  (∀ r ∈ row.rings, 0 < r.entryBytes) ∧
  (row.rings.map AccelRing.doorbellOffset).Nodup ∧
  0 < row.completion.timeoutCycles ∧
  row.completion.onTimeout = .hung ∧
  row.memories.Nodup ∧
  row.units.Nodup ∧
  ∀ u ∈ row.units,
    match u with
    | .mma formats => formats.Nodup ∧ formats ≠ []
    | _ => True

end Gabbro.Core.Katalog
