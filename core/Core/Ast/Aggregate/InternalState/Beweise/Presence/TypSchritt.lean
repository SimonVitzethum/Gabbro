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

/-- The local-vector form of the type-location invariant. -/
def TypLageL (scope : Scope) (lokale : List (Option Dynamisch)) : Prop :=
  ∀ {type} (ref : Local scope type),
    (∃ value : Wert type, lokale[ref.index]? = some (some ⟨type, value⟩)) ∨
    (lokale[ref.index]? = some none ∧ anfangswert type = none)

/-- Dropping the innermost local moves every remaining local one slot down. -/
theorem TypLageL.dropKopf {scope : Scope} {lokale : List (Option Dynamisch)}
    (located : TypLageL scope lokale) : TypLageL (scope.drop 1) (lokale.drop 1) := by
  cases scope with
  | nil =>
      intro type ref
      cases ref
  | cons head tail =>
      intro type ref
      rw [List.getElem?_drop]
      rw [show 1 + ref.index = ref.index + 1 by omega]
      exact located (.there ref : Local (head :: tail) type)

/-- Repeated head drops truncate the scope and the local vector together. -/
theorem TypLageL.dropAux (scope : Scope) (lokale : List (Option Dynamisch))
    (located : TypLageL scope lokale) :
    ∀ count, TypLageL (scope.drop count) (lokale.drop count)
  | 0 => by
      rw [show scope.drop 0 = scope by cases scope <;> rfl]
      rw [show lokale.drop 0 = lokale by cases lokale <;> rfl]
      exact located
  | count + 1 => by
      have scopeEq : scope.drop (count + 1) = (scope.drop 1).drop count := by
        rw [← List.drop_drop]
        rw [List.drop_drop, List.drop_drop, Nat.add_comm]
      have lokaleEq : lokale.drop (count + 1) = (lokale.drop 1).drop count := by
        rw [← List.drop_drop]
        rw [List.drop_drop, List.drop_drop, Nat.add_comm]
      rw [scopeEq, lokaleEq]
      have first : TypLageL (scope.drop 1) (lokale.drop 1) := TypLageL.dropKopf located
      exact TypLageL.dropAux (scope.drop 1) (lokale.drop 1) first count

theorem TypLage.blockEnde {scope scope' : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (count : Nat) (_fit : count ≤ scope.length) (scopeAfter : scope.drop count = scope') :
    TypLage scope' { frame with lokale := frame.lokale.drop count } := by
  change TypLageL scope' (frame.lokale.drop count)
  rw [← scopeAfter]
  exact TypLageL.dropAux scope frame.lokale located count

end Gabbro.Core.Ast.InternalState
