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

/-- Commands whose direct transfer leaves the local vector untouched. -/
def LaesstLokale (b : Befehl) : Bool :=
  match b with
  | .binden .. | .zuweisen .. | .blockEnde .. | .bindeWert .. | .rufe .. | .rueckVoid
  | .zurueck .. | .forAnfang .. | .forNaechster .. | .starte .. | .bindeTupel ..
  | .setzeRecordFeld .. | .waehleVariante .. | .definiereRecord .. | .definiereVariante ..
  | .definiereTraeger .. | .definiereEffektgruppe .. | .bindeRegion .. | .zugriff ..
  | .faden .. | .ende => false
  | _ => true

/-- A command classified as local-free leaves the live locals unchanged. -/
theorem lokale_auswerten_unveraendert (b : Befehl) (frame : Rahmen) (live : Nat → Bool)
    (free : LaesstLokale b = true) :
    (b.auswerten frame live).lokale = frame.lokale := by
  cases b <;>
    simp only [LaesstLokale, Bool.false_eq_true] at free <;>
    try contradiction
  all_goals
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.weiter, Rahmen.halt,
      Rahmen.installSchema, Rahmen.setzeMass, Rahmen.pass, Id.run]
  all_goals
    repeat split
    all_goals
      first
      | rfl
      | exact (Zugriffsform.uebertrag_lokal _ _ _).1
      | exact (Fadenform.uebertrag_lokal _ _ _).1
      | (try simp only [Rahmen.halt]); rfl

/-- A local-free command transports the type-location invariant at the same scope. -/
theorem TypLage.schritt_frei (scope : Scope) {frame : Rahmen} (located : TypLage scope frame)
    (b : Befehl) (live : Nat → Bool) (free : LaesstLokale b = true) :
    TypLage scope (b.auswerten frame live) := by
  intro type ref
  rw [lokale_auswerten_unveraendert b frame live free]
  exact located ref

/-- Lift a resolved local of a dropped scope back into the enclosing scope. -/
def Local.underDrop : ∀ {count : Nat} {scope : Scope} {type : Ty .value},
    count ≤ scope.length → Local (scope.drop count) type → Local scope type
  | 0, _, _, _, ref => ref
  | count + 1, [], _, fit, _ => by omega
  | count + 1, _ :: tail, _, _, ref => .there (Local.underDrop (scope := tail) (by omega) ref)
termination_by count => count

theorem Local.underDrop_index {count : Nat} {scope : Scope} {type : Ty .value}
    (fit : count ≤ scope.length) (ref : Local (scope.drop count) type) :
    (Local.underDrop fit ref).index = ref.index + count := by
  induction count generalizing scope with
  | zero => rfl
  | succ count ih =>
      cases scope with
      | nil => omega
      | cons _ tail =>
          change (Local.underDrop (scope := tail) (by omega) ref).index + 1 = ref.index + (count + 1)
          have := ih (scope := tail) (by omega) ref
          omega

/-- A block end truncates the scope and the local vector by the same count. -/
theorem TypLage.blockEnde {scope scope' : Scope} {frame : Rahmen} (located : TypLage scope frame)
    (count : Nat) (fit : count ≤ scope.length)
    (scopeAfter : scope.drop count = scope') :
    TypLage scope' ((Befehl.auswerten (.blockEnde count) frame).lokale |> fun lokale =>
      { frame with lokale := lokale }) := by
  subst scopeAfter
  intro type ref
  change (frame.lokale.drop count)[ref.index]? = _
  rw [List.getElem?_drop]
  have lifted := located (Local.underDrop fit ref)
  rw [Local.underDrop_index fit ref] at lifted
  simpa only [Nat.add_comm] using lifted

end Gabbro.Core.Ast.InternalState
