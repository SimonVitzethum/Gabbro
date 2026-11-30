/-
  File:      core/Core/Annahme/Erklaerung/Index.lean
  Subject:   An out-of-range index refusal delivers its concrete value and bound, and the
             delivered witness falsifies the index guard (the local rule) at that position.

  PERFECT-MODEL §3.2 requires a refusal to carry the concrete reason, not a bare rejection. For
  a numeric index the reason is the value and the bound at the use site: the checker's decision
  (`decideNumber`) refuses exactly when the guard row `waechterBedarf .index (position, length)`
  fails. This module turns that decision into a witness-delivering decider, proves that every
  refusal is explained by the delivered witness, and gives a refusable and an accepted premise
  bundle over general inputs (no fixtures, no compiler run).
-/
module

public import Core.Annahme.Waechter
public import Core.Ast.Expression.Index.Meaning

@[expose] public section

namespace Gabbro.Core.Annahme.Erklaerung

open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Ast.Index

/-- A concrete witness for an index that is out of range at its use site: the numeric value, the
    collection at that site, and the proof that the value exceeds the site's bound. -/
structure IndexWitness where
  current : Collection
  position : Nat
  unproven : ¬ position < current.length

/-- The witness explains the refusal when the pinned index guard is violated at that position.
    Since `waechterBedarf .index (position, length)` is `position < length`, this is exactly
    "Local at that position is violated". -/
def ExplainsIndex (w : IndexWitness) : Prop :=
  ¬ waechterBedarf PartielleOperation.index (w.position, w.current.length)

theorem explainsIndex_iff_unproven (w : IndexWitness) :
    ExplainsIndex w ↔ ¬ w.position < w.current.length := Iff.rfl

theorem explainsIndex_of_witness (w : IndexWitness) : ExplainsIndex w := w.unproven

/-- The checker's index decider: a refused numeric index delivers its witness; an in-range index
    delivers none. -/
def refuseIndex (current : Collection) (position : Nat) : Option IndexWitness :=
  if bound : position < current.length then none
  else some ⟨current, position, bound⟩

theorem refuseIndex_none (current : Collection) (position : Nat)
    (bound : position < current.length) : refuseIndex current position = none := by
  simp only [refuseIndex]
  simp only [dif_pos bound]

theorem refuseIndex_some (current : Collection) (position : Nat)
    (unproven : ¬ position < current.length) :
    refuseIndex current position = some ⟨current, position, unproven⟩ := by
  simp only [refuseIndex]
  simp only [dif_neg unproven]

/-- Every numeric-index refusal is explained by the witness the decider delivers. -/
def RefuseIndexExplainsAussage : Prop :=
  ∀ (current : Collection) (position : Nat),
    decideNumber current position = .refused (.numericIndexUnproven position current.length) →
      ∃ w : IndexWitness, refuseIndex current position = some w ∧ ExplainsIndex w

theorem explains_index : RefuseIndexExplainsAussage := by
  intro current position h
  have unproven : ¬ position < current.length := by
    by_cases bound : position < current.length
    ·       have accepted : decideNumber current position = .accepted := by
        simp only [decideNumber]
        simp only [if_pos bound]
      rw [accepted] at h
      cases h
    · exact bound
  refine ⟨⟨current, position, unproven⟩, ?_, ?_⟩
  · exact refuseIndex_some current position unproven
  · exact unproven

/-- Refusable premise bundle over general inputs: any out-of-range position at any site gives a
    delivered witness whose guard is violated. -/
def RefuseIndexErfuellbarAussage : Prop :=
  ∀ (current : Collection) (position : Nat), ¬ position < current.length →
    ∃ w : IndexWitness, refuseIndex current position = some w ∧ ExplainsIndex w

theorem refuseIndex_erfuellbar : RefuseIndexErfuellbarAussage := by
  intro current position unproven
  exact ⟨⟨current, position, unproven⟩, refuseIndex_some current position unproven, unproven⟩

/-- Accepted premise bundle over general inputs: an in-range position is not refused. -/
def AcceptIndexErfuellbarAussage : Prop :=
  ∀ (current : Collection) (position : Nat), position < current.length →
    refuseIndex current position = none

theorem acceptIndex_erfuellbar : AcceptIndexErfuellbarAussage := by
  intro current position bound
  exact refuseIndex_none current position bound

/-- An out-of-range index explains both a guard violation and the else routing of the same
    response: the two witness kinds agree at the same concrete value and bound. -/
theorem explainsIndex_outOfRange (current : Collection) (position : Nat)
    (unproven : ¬ position < current.length) :
    ExplainsIndex ⟨current, position, unproven⟩ ∧
      indexElse current (.inRange position) .elseBranch = .elseBranch :=
  ⟨unproven, indexElse_outOfRange current position unproven .elseBranch⟩

end Gabbro.Core.Annahme.Erklaerung
