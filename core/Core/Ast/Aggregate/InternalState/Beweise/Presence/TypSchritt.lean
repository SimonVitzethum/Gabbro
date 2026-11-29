/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypSchritt.lean
  Subject:   One-step transport of the running type-location invariant (brief step 1).
             Commands that do not touch locals preserve `TypLage` at the same scope;
             `blockEnde` preserves it at the shortened scope. The remaining local-changing
             forms are named explicitly as the open step. No definition or pinned statement
             changes.
 -/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypLageStart

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Commands whose direct transfer leaves the local vector untouched without a
    case split on runtime data. -/
def LaesstLokale : Befehl → Bool
  | .literal .. | .binaer .. | .wahrheitswert .. | .lesen .. | .negativ .. | .negieren ..
  | .verneinen .. | .teilen .. | .vergleichen .. | .springeWenn .. | .springe ..
  | .definiere .. | .zurueckSprung .. | .baueArray .. | .liesArray .. | .baueTupel ..
  | .liesTupelfeld .. | .baueRecord .. | .liesRecordFeld .. | .baueVariante ..
  | .textLiteral .. | .textConcat .. | .textLength .. | .optionIstBesetzt ..
  | .waehleUmgebung .. | .maskiere .. | .prioritaet .. | .sendeUnterbrechung ..
  | .leiteLeitung .. | .aussen .. => true
  | _ => false

/-- A command classified as local-free leaves the live locals unchanged. -/
theorem lokale_auswerten_unveraendert (b : Befehl) (frame : Rahmen) (live : Nat → Bool)
    (free : LaesstLokale b = true) :
    (b.auswerten frame live).lokale = frame.lokale := by
  cases b <;> simp only [LaesstLokale, Bool.false_eq_true] at free <;> try contradiction
  all_goals
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.weiter, Id.run]

/-- A local-free command transports the type-location invariant at the same scope. -/
theorem TypLage.schritt_frei (scope : Scope) {frame : Rahmen} (located : TypLage scope frame)
    (b : Befehl) (live : Nat → Bool) (free : LaesstLokale b = true) :
    TypLage scope (b.auswerten frame live) := by
  intro type ref
  rw [lokale_auswerten_unveraendert b frame live free]
  exact located ref

/-- Dropping the innermost local moves every remaining local one slot down. -/
theorem TypLage.dropKopf {scope : Scope} {frame : Rahmen} (located : TypLage scope frame) :
    TypLage (scope.drop 1) { frame with lokale := frame.lokale.drop 1 } := by
  cases scope with
  | nil =>
      intro type ref
      cases ref
  | cons head tail =>
      intro type ref
      change (∃ value : Wert type, (frame.lokale.drop 1)[ref.index]? = some (some ⟨type, value⟩)) ∨
        ((frame.lokale.drop 1)[ref.index]? = some none ∧ anfangswert type = none)
      rw [List.getElem?_drop]
      have lifted := located (.there ref : Local (head :: tail) type)
      change frame.lokale[ref.index + 1]? = _ at lifted
      simpa only [Nat.add_comm] using lifted

/-- Repeated head drops truncate the scope and the local vector together. -/
theorem TypLage.blockEndeAux (scope : Scope) (frame : Rahmen) (located : TypLage scope frame) :
    ∀ count, TypLage (scope.drop count) { frame with lokale := frame.lokale.drop count }
  | 0 => by simpa using located
  | count + 1 => by
      have first := TypLage.dropKopf located
      have rest := TypLage.blockEndeAux (scope.drop 1)
        ({ frame with lokale := frame.lokale.drop 1 }) first count
      simpa only [List.drop_drop, Nat.add_comm] using rest

theorem TypLage.blockEnde {scope scope' : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (count : Nat) (fit : count ≤ scope.length) (_scopeAfter : scope.drop count = scope') :
    TypLage scope' { frame with lokale := frame.lokale.drop count } := by
  subst _scopeAfter
  exact TypLage.blockEndeAux scope frame located count

end Gabbro.Core.Ast.InternalState
