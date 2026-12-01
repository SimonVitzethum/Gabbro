/-
  File:      core/Core/Ast/Aggregate/Carrier/OsGrenze.lean
  Subject:   W2 outside-apply — the provider boundary is checked, never assumed.

  Where a guarantee used to follow from a contract of outside software — "the provider
  hands out fresh memory", "the provider hands out zeroed, disjoint memory" — it is now
  checked at the boundary, once and cheaply, or the checker refuses the program. What is
  program intent instead is user logic (GabbroProve), never an assumption of the goal.

  The substrate duties live in `Core.Ast.Aggregate.Carrier.TabellenSubstrat`:
  `FrischDisjunktAussage` (the handed-out slot is disjoint from every held region, from
  `Arena.alloc` alone) and `ErstleseNullAussage` (the boundary read rule `liesNull`
  observes zero outside the written set), connected by `FrischLiestNullAnschlussAussage`.
  This module states the open-region handover for provider regions (`table T from p`):
  an open arena hands out a slot disjoint from every tracked region, and that slot reads
  as zero through the boundary rule. A program whose held set already contains the next
  slot has no disjointness proof and is refused (`offeneRegionFrisch_nichtTrivial`).
-/
module

public import Core.Ast.Aggregate.Carrier.TabellenSubstrat

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- **The open-region handover of a provider region.** Over an open arena with all held
    regions below the counter and all writes tracked in held regions, the allocation hands
    out a slot disjoint from every held region, and that slot reads as zero through the
    boundary rule. No provider contract contributes. -/
def OffeneRegionFrischAussage : Prop :=
  ∀ (a : Arena) (gehalten : List Nat) (inhalt : Nat → UInt8) (geschrieben : List Nat),
    a.offen →
    (∀ s ∈ gehalten, s < a.belegt) →
    (∀ s ∈ geschrieben, s ∈ gehalten) →
    ∃ (slot : Nat) (a' : Arena),
      a.alloc = .weiter slot a' ∧ slot ∉ gehalten ∧ liesNull inhalt geschrieben slot = 0

theorem offeneRegionFrisch : OffeneRegionFrischAussage := by
  intro a gehalten inhalt geschrieben offen held geschriebenHaelt
  obtain ⟨slot, a', alloc, _, fremd, _⟩ := frischDisjunkt a gehalten held (Or.inr offen)
  refine ⟨slot, a', alloc, fremd, ?_⟩
  apply erstleseNull
  intro mem
  exact fremd (geschriebenHaelt slot mem)

/-- Jointly satisfiable: an open table hands out a fresh slot that reads as zero. -/
theorem offeneRegionFrisch_erfuellbar :
    ∃ (a : Arena) (gehalten : List Nat) (inhalt : Nat → UInt8) (geschrieben : List Nat)
      (slot : Nat) (a' : Arena),
      a.offen ∧ a.alloc = .weiter slot a' ∧ liesNull inhalt geschrieben slot = 0 :=
  ⟨⟨2, 5, true, [0, 1], [true, true]⟩, [0, 1], fun _ => 7, [0, 1], 5,
    ⟨2, 6, true, [0, 1], [true, true]⟩, rfl, rfl, rfl⟩

/-- The refusal case exists as data: a program whose held set already contains the next
    slot of an open table has no disjointness proof, so the checker refuses it. -/
theorem offeneRegionFrisch_nichtTrivial :
    ∃ (a : Arena) (gehalten : List Nat), a.offen ∧ a.belegt ∈ gehalten :=
  ⟨⟨2, 5, true, [0, 1], [true, true]⟩, [5], rfl, List.mem_singleton.mpr rfl⟩

end Gabbro.Core.Ast.Semantik
