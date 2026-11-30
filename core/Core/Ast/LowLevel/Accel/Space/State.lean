module

public import Core.Ast.LowLevel.Accel.Space.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelSpace

open Gabbro.Core.Text Katalog

/-- One accelerator translation installed by `map`. It names the lent region,
    the right, the accelerator-only address and the generation of the space at
    installation. -/
structure Mapping where
  space : Nat
  region : Nat
  right : AccelMapRight
  address : Nat
  generation : Nat
  deriving DecidableEq, Repr

/-- The neutral accelerator-space part of the machine frame. `rowRights` are
    supplied by the selected row, `regions` are the lent regions with their
    held rights, and `tokens` are the revocations issued by `unmap`. -/
structure AccelSpaceState where
  pc : Nat := 0
  devices : List Nat := []
  rowRights : List AccelMapRight := [.read, .readWrite]
  spaces : List Nat := []
  regions : List (Nat × List AccelMapRight) := []
  mappings : List Mapping := []
  stale : List Mapping := []
  tokens : List (Nat × Nat) := []
  generations : Nat → Nat := fun _ => 0
  nextAddress : Nat := 0

/-- The rights held on a lent region, resolved from the frame. -/
def regionRights (s : AccelSpaceState) (region : Nat) : Option (List AccelMapRight) :=
  match s.regions.find? (fun p => p.1 == region) with
  | some p => some p.2
  | none => none

/-- A mapping is admitted when its right is held on the region, granted by the
    row, and the region is not mapped twice. -/
def mapAdmissible (s : AccelSpaceState) (space region : Nat) (right : AccelMapRight) : Bool :=
  decide (s.spaces.contains space = true ∧ (regionRights s region).isSome = true ∧
    ((regionRights s region).getD []).contains right = true ∧
    s.rowRights.contains right = true ∧ s.mappings.all (fun m => m.region != region) = true)

theorem mapAdmissible_iff (s : AccelSpaceState) (space region : Nat) (right : AccelMapRight) :
    mapAdmissible s space region right = true ↔
      s.spaces.contains space = true ∧
      ∃ held, regionRights s region = some held ∧ held.contains right = true ∧
        s.rowRights.contains right = true ∧ s.mappings.all (fun m => m.region != region) = true := by
  unfold mapAdmissible
  cases hreg : regionRights s region with
  | none =>
      simp only [hreg, decide_eq_true_eq, Option.isSome_none, Option.getD_none,
        Bool.false_eq_true, false_and, and_false]
      constructor
      · intro h
        cases h
      · rintro ⟨held, hnoneEq, _, _, _⟩
        cases hnoneEq
  | some held =>
      simp only [hreg, decide_eq_true_eq, Option.isSome_some, Option.getD_some, true_and]
      constructor
      · intro h
        exact ⟨h.1, held, rfl, h.2.1, h.2.2.1, h.2.2.2⟩
      · rintro ⟨hsp, held', hp, hheld, hrow, hall⟩
        cases hp
        exact ⟨hsp, hheld, hrow, hall⟩

/-- The installation, removal and revocation decisions are boolean tests on
    the frame, never on a raw device address. -/
def newSpaceAdmissible (s : AccelSpaceState) (device space : Nat) : Bool :=
  decide (s.devices.contains device = true ∧ s.spaces.contains space = false ∧
    s.rowRights ≠ [])

theorem newSpaceAdmissible_iff (s : AccelSpaceState) (device space : Nat) :
    newSpaceAdmissible s device space = true ↔
      s.devices.contains device = true ∧ s.spaces.contains space = false ∧ s.rowRights ≠ [] := by
  unfold newSpaceAdmissible
  simp only [decide_eq_true_eq]

/-- The address of a mapping names a held translation of a space. -/
def mappingAt (s : AccelSpaceState) (space address : Nat) : Option Mapping :=
  s.mappings.find? (fun m => m.space == space && m.address == address)

def unmapAdmissible (s : AccelSpaceState) (space address : Nat) : Bool :=
  (mappingAt s space address).isSome

theorem unmapAdmissible_iff (s : AccelSpaceState) (space address : Nat) :
    unmapAdmissible s space address = true ↔ ∃ m, mappingAt s space address = some m := by
  unfold unmapAdmissible
  cases h : mappingAt s space address with
  | none =>
      constructor
      · intro htrue
        cases htrue
      · rintro ⟨m, hm⟩
        cases hm
  | some m =>
      constructor
      · intro _
        exact ⟨m, rfl⟩
      · intro _
        rfl

def flushAdmissible (s : AccelSpaceState) (space token : Nat) : Bool :=
  decide (s.tokens.contains (space, token) = true)

theorem flushAdmissible_iff (s : AccelSpaceState) (space token : Nat) :
    flushAdmissible s space token = true ↔ s.tokens.contains (space, token) = true := by
  unfold flushAdmissible
  simp only [decide_eq_true_eq]

/-- A mapping carries no more than the rights held on its region and granted
    by the row. -/
def mappingRightOk (s : AccelSpaceState) (m : Mapping) : Prop :=
  ∃ held, regionRights s m.region = some held ∧ held.contains m.right = true ∧
    s.rowRights.contains m.right = true

/-- After a flush no translation of the space remains from an earlier
    generation, and the unmapped entries have been discarded. -/
def translationsGone (s : AccelSpaceState) (space : Nat) : Prop :=
  (∀ m ∈ s.mappings, m.space = space → m.generation < s.generations space) ∧
  (∀ m ∈ s.stale, m.space = space → False)

/-- A lent region can be taken back only when no active or stale translation
    names it any more. -/
def takeBackReady (s : AccelSpaceState) (region : Nat) : Prop :=
  (∀ m ∈ s.mappings, m.region ≠ region) ∧ (∀ m ∈ s.stale, m.region ≠ region)

end Gabbro.Core.Ast.LowLevel.AccelSpace
