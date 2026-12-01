/-
  File:      core/Core/Ast/Semantik/OsGrenze/Grenze.lean
  Subject:   W2 outside-universal — the provider boundary is checked, never assumed.

  Where a guarantee used to follow from a contract of outside software — "the provider
  hands out fresh memory", "the provider hands out zeroed, disjoint memory" — it is now
  checked at the boundary, once and cheaply, or the checker refuses the program. What is
  program intent instead is user logic (GabbroProve), never an assumption of the goal.

  `FrischDisjunktAussage`: an allocation hands out its monotone counter `belegt`, so the
  fresh slot is disjoint from every held region below it — proved from `Arena.alloc`
  alone, with no provider premise. A program whose held set already contains the next
  slot has no disjointness proof and is refused (`frischDisjunkt_nichtTrivial`).
  `ErstleseNullAussage`: the boundary read rule `liesNull` observes zero on every slot
  outside the written set; a direct read bypassing it can observe anything
  (`erstleseNull_nichtTrivial`) and only the checker excludes it. Zeroing the full
  content layer of provider regions (the `Speicher` contents behind an open region)
  stays named open work: the check shape is fixed here, its connection to region
  admission is not yet proved.
-/
module

public import Core.Ast.Aggregate.Carrier.TabellenSubstrat

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- **A fresh slot is disjoint from every held region.** The allocation hands out the
    monotone counter `belegt`; every held slot below it differs from the fresh one.
    No provider contract contributes: the proof unfolds `Arena.alloc` only. -/
def FrischDisjunktAussage : Prop :=
  ∀ (a : Arena) (gehalten : List Nat),
    (∀ s ∈ gehalten, s < a.belegt) →
    (a.belegt < a.kapazitaet ∨ a.offen) →
    ∃ (slot : Nat) (a' : Arena),
      a.alloc = .weiter slot a' ∧ slot ∉ gehalten ∧ a'.belegt = a.belegt + 1

theorem frischDisjunkt : FrischDisjunktAussage := by
  intro a gehalten held raum
  by_cases eng : a.belegt < a.kapazitaet
  · have h : a.alloc =
        .weiter a.belegt ⟨a.kapazitaet, a.belegt + 1, a.offen, a.baum, a.besetzt⟩ := by
      unfold Arena.alloc
      rw [dif_pos eng]
    refine ⟨a.belegt, _, h, ?_, rfl⟩
    intro mem
    have lt := held a.belegt mem
    omega
  · have offen : a.offen = true := by
      cases raum with
      | inl lt => exact False.elim (eng lt)
      | inr o => exact o
    have h : a.alloc =
        .weiter a.belegt ⟨a.kapazitaet, a.belegt + 1, true, a.baum, a.besetzt⟩ := by
      unfold Arena.alloc
      rw [dif_neg eng, dif_pos offen]
    refine ⟨a.belegt, _, h, ?_, rfl⟩
    intro mem
    have lt := held a.belegt mem
    omega

/-- Jointly satisfiable: an open table hands out the fresh slot above two held ones. -/
theorem frischDisjunkt_erfuellbar :
    ∃ (a : Arena) (gehalten : List Nat) (slot : Nat) (a' : Arena),
      a.offen ∧ (∀ s ∈ gehalten, s < a.belegt) ∧
        a.alloc = .weiter slot a' ∧ slot ∉ gehalten := by
  refine ⟨⟨2, 5, true, [0, 1], [true, true]⟩, [0, 1], 5,
    ⟨2, 6, true, [0, 1], [true, true]⟩, by decide, by decide, rfl, by decide⟩

/-- The refusal case exists as data: a program whose held set already contains the
    next slot has no disjointness proof, so the checker refuses it. -/
theorem frischDisjunkt_nichtTrivial :
    ∃ (a : Arena) (gehalten : List Nat), a.offen ∧ a.belegt ∈ gehalten :=
  ⟨⟨2, 5, true, [0, 1], [true, true]⟩, [5], by decide, by decide⟩

/-- The boundary read rule for provider memory: a slot outside the written set reads
    as zero. The checker admits a first read of a fresh slot only through this rule. -/
def liesNull (inhalt : Nat → UInt8) (geschrieben : List Nat) (slot : Nat) : UInt8 :=
  if slot ∈ geschrieben then inhalt slot else 0

/-- **A first read observes zero.** Every read of a slot outside the written set goes
    through `liesNull` and observes zero — no provider promise about zeroed memory. -/
def ErstleseNullAussage : Prop :=
  ∀ (inhalt : Nat → UInt8) (geschrieben : List Nat) (slot : Nat),
    slot ∉ geschrieben → liesNull inhalt geschrieben slot = 0

theorem erstleseNull : ErstleseNullAussage := by
  intro inhalt geschrieben slot frisch
  unfold liesNull
  rw [if_neg frisch]

/-- Jointly satisfiable: an unwritten slot reads as zero. -/
theorem erstleseNull_erfuellbar :
    ∃ (inhalt : Nat → UInt8) (geschrieben : List Nat) (slot : Nat),
      slot ∉ geschrieben ∧ liesNull inhalt geschrieben slot = 0 :=
  ⟨fun _ => 7, [], 0, by decide, rfl⟩

/-- A direct read bypassing the boundary rule can observe anything: only the checker
    excludes the bypass. -/
theorem erstleseNull_nichtTrivial :
    ∃ (inhalt : Nat → UInt8) (geschrieben : List Nat) (slot : Nat),
      slot ∉ geschrieben ∧ inhalt slot ≠ 0 :=
  ⟨fun _ => 7, [], 0, by decide, by decide⟩

end Gabbro.Core.Ast.Semantik
