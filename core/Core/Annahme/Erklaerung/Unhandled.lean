/-
  File:      core/Core/Annahme/Erklaerung/Unhandled.lean
  Subject:   An unhandled else-channel refusal delivers the concrete outside answer that reaches
             it, and the delivered witness really routes there by the pinned index-else rule.

  PERFECT-MODEL §3.2 requires a refusal to carry the concrete reason. For an outside answer with
  no handling, the reason is the answer itself: `indexElse` routes an outside answer, or an
  out-of-range number, to the else channel. The decider below refuses only the unhandled branch
  and only when an answer actually reaches it, and then delivers that answer as the witness.
-/
module

public import Core.Ast.Expression.Index.Meaning

@[expose] public section

namespace Gabbro.Core.Annahme.Erklaerung

open Gabbro.Core.Ast.Index

/-- A concrete witness for an unhandled else channel: the site, the response that reaches it, and
    the proof that the response routes to the else branch. -/
structure UnhandledWitness where
  current : Collection
  answer : OutsideAnswer
  reachesElse : indexElse current answer .elseBranch = .elseBranch

/-- The witness explains the refusal when the response really reaches the unhandled else channel.
    The pinned rules `indexElse_outside` and `indexElse_outOfRange` establish this for exactly the
    answers the decider delivers. -/
def ExplainsUnhandled (w : UnhandledWitness) : Prop :=
  indexElse w.current w.answer .elseBranch = .elseBranch

theorem explainsUnhandled_of_witness (w : UnhandledWitness) : ExplainsUnhandled w :=
  w.reachesElse

/-- The checker's else-channel decider: a handled channel is never refused; the unhandled branch
    is refused only when a response reaches it, and the witness is that response. -/
def refuseUnhandled (current : Collection) (answer : OutsideAnswer) :
    Outcome (Idx current) → Option UnhandledWitness
  | .proceed _ => none
  | .elseBranch =>
      match answer with
      | .outside => some ⟨current, .outside, indexElse_outside current .elseBranch⟩
      | .inRange position =>
          if bound : position < current.length then none
          else some ⟨current, .inRange position,
            indexElse_outOfRange current position bound .elseBranch⟩

theorem refuseUnhandled_proceed_none (current : Collection) (answer : OutsideAnswer)
    (i : Idx current) : refuseUnhandled current answer (.proceed i) = none := rfl

theorem refuseUnhandled_outside_some (current : Collection) :
    refuseUnhandled current .outside .elseBranch =
      some ⟨current, .outside, indexElse_outside current .elseBranch⟩ := rfl

theorem refuseUnhandled_inRange_none (current : Collection) (position : Nat)
    (bound : position < current.length) :
    refuseUnhandled current (.inRange position) .elseBranch = none := by
  simp only [refuseUnhandled]
  simp only [dif_pos bound]

theorem refuseUnhandled_inRange_some (current : Collection) (position : Nat)
    (unproven : ¬ position < current.length) :
    refuseUnhandled current (.inRange position) .elseBranch =
      some ⟨current, .inRange position,
        indexElse_outOfRange current position unproven .elseBranch⟩ := by
  simp only [refuseUnhandled]
  simp only [dif_neg unproven]

/-- Every unhandled else-channel refusal is explained by the response the decider delivers. -/
def RefuseUnhandledExplainsAussage : Prop :=
  ∀ (current : Collection) (answer : OutsideAnswer) (otherwise : Outcome (Idx current)),
    otherwise = .elseBranch →
    indexElse current answer otherwise = .elseBranch →
      ∃ w : UnhandledWitness,
        refuseUnhandled current answer otherwise = some w ∧ ExplainsUnhandled w

theorem explains_unhandled : RefuseUnhandledExplainsAussage := by
  intro current answer otherwise otherwiseElse reaches
  cases otherwiseElse
  cases answer with
  | outside =>
      refine ⟨⟨current, .outside, indexElse_outside current .elseBranch⟩, ?_, ?_⟩
      · exact refuseUnhandled_outside_some current
      · exact indexElse_outside current .elseBranch
  | inRange position =>
      by_cases bound : position < current.length
      · have proceed : indexElse current (.inRange position) .elseBranch =
            .proceed ⟨position, bound⟩ := indexElse_inRange current position bound .elseBranch
        rw [proceed] at reaches
        cases reaches
      · refine ⟨⟨current, .inRange position,
            indexElse_outOfRange current position bound .elseBranch⟩, ?_, ?_⟩
        · exact refuseUnhandled_inRange_some current position bound
        · exact indexElse_outOfRange current position bound .elseBranch

/-- Refusable premise bundle over general inputs: any response that reaches the unhandled branch
    yields a delivered witness that really routes there. -/
def RefuseUnhandledErfuellbarAussage : Prop :=
  ∀ (current : Collection) (answer : OutsideAnswer),
    indexElse current answer .elseBranch = .elseBranch →
      ∃ w : UnhandledWitness,
        refuseUnhandled current answer .elseBranch = some w ∧ ExplainsUnhandled w

theorem refuseUnhandled_erfuellbar : RefuseUnhandledErfuellbarAussage := by
  intro current answer reaches
  exact explains_unhandled current answer .elseBranch rfl reaches

/-- Accepted premise bundle over general inputs: an in-range response never reaches the unhandled
    branch and is not refused. -/
def AcceptUnhandledErfuellbarAussage : Prop :=
  ∀ (current : Collection) (position : Nat), position < current.length →
    indexElse current (.inRange position) .elseBranch ≠ .elseBranch ∧
      refuseUnhandled current (.inRange position) .elseBranch = none

theorem acceptUnhandled_erfuellbar : AcceptUnhandledErfuellbarAussage := by
  intro current position bound
  refine ⟨?_, refuseUnhandled_inRange_none current position bound⟩
  rw [indexElse_inRange current position bound .elseBranch]
  intro impossible
  cases impossible

/-- Both response kinds that route to the unhandled channel are delivered: an outside answer and
    an out-of-range number. -/
theorem refuseUnhandled_responseKinds (current : Collection) (position : Nat)
    (unproven : ¬ position < current.length) :
    (∃ w : UnhandledWitness,
      refuseUnhandled current .outside .elseBranch = some w ∧ ExplainsUnhandled w) ∧
    (∃ w : UnhandledWitness,
      refuseUnhandled current (.inRange position) .elseBranch = some w ∧ ExplainsUnhandled w) := by
  refine ⟨?_, ?_⟩
  · exact ⟨⟨current, .outside, indexElse_outside current .elseBranch⟩,
      refuseUnhandled_outside_some current, indexElse_outside current .elseBranch⟩
  · exact ⟨⟨current, .inRange position,
      indexElse_outOfRange current position unproven .elseBranch⟩,
      refuseUnhandled_inRange_some current position unproven,
      indexElse_outOfRange current position unproven .elseBranch⟩

end Gabbro.Core.Annahme.Erklaerung
