module

public import Core.Ast.LowLevel.Exec.SharedSlot.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SharedSlot

open Gabbro.Core.Text

/-- The checked direction of a copy, never inferred from a number. -/
inductive SharedSlotDirection where
  | fromShared
  | toShared
  deriving DecidableEq

/-- The neutral authority frame of a core handling a device ring. Rings and private
    buffers are held as authority; a slot is selected by a checked number and may be
    handled at most once per handling. `sharedBytes` bounds the content of any
    device answer. The consumed log records the direction of each handled slot, so a
    device-to-private copy and a private-to-device copy are distinguishable effects. -/
structure SharedSlotState where
  pc : Nat := 0
  rings : List Nat := []
  slotCounts : List (Nat × Nat × Nat) := []
  buffers : List Nat := []
  consumed : List (Nat × Nat × SharedSlotDirection) := []
  sharedBytes : Nat := 0
  deriving DecidableEq

/-- The declared length of a slot, resolved from the held ring layout. -/
def slotLength (s : SharedSlotState) (ring slot : Nat) : Option Nat :=
  match s.slotCounts.find? (fun p => p.1 == ring && p.2.1 == slot) with
  | some p => some p.2.2
  | none => none

/-- The checker's decision for a shared-slot copy: the ring and buffer are held,
    the slot length is declared, the byte count fits the slot and the declared
    shared bound, and the slot has not been handled in this handling. -/
def sharedSlotAdmissible (s : SharedSlotState) (ring slot count buffer : Nat) : Bool :=
  match slotLength s ring slot with
  | none => false
  | some len =>
      decide (s.rings.contains ring = true ∧ s.buffers.contains buffer = true ∧
        count ≤ len ∧ count ≤ s.sharedBytes ∧
        s.consumed.any (fun handled => handled.1 == ring && handled.2.1 == slot) = false)

theorem sharedSlotAdmissible_iff (s : SharedSlotState) (ring slot count buffer : Nat) :
    sharedSlotAdmissible s ring slot count buffer = true ↔
      ∃ len, slotLength s ring slot = some len ∧ s.rings.contains ring = true ∧
        s.buffers.contains buffer = true ∧ count ≤ len ∧ count ≤ s.sharedBytes ∧
        s.consumed.any (fun handled => handled.1 == ring && handled.2.1 == slot) = false := by
  unfold sharedSlotAdmissible
  cases hlen : slotLength s ring slot with
  | none =>
      constructor
      · intro h
        cases h
      · rintro ⟨len, h, _⟩
        cases h
  | some len =>
      simp only [hlen, decide_eq_true_eq]
      constructor
      · rintro ⟨hring, hbuf, hcount, hbytes, hcons⟩
        exact ⟨len, rfl, hring, hbuf, hcount, hbytes, hcons⟩
      · rintro ⟨l, hl, hring, hbuf, hcount, hbytes, hcons⟩
        cases hl
        exact ⟨hring, hbuf, hcount, hbytes, hcons⟩

end Gabbro.Core.Ast.LowLevel.SharedSlot
