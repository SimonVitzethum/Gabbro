/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Funktionen.lean
  Subject:   What an executed command does to the installed function list: every
             command but a definition header preserves it, and a header installs
             exactly one function whose entry is one past the header.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsEintritt

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem layoutZugriff_funktionen (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem layoutFaden_funktionen (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem layoutEintrittArgumente_funktionen (frame : Rahmen) (types : List (Ty .value))
    (entry : Rahmen) (h : frame.eintrittArgumente types = some entry) :
    entry.funktionen = frame.funktionen := by
  unfold Rahmen.eintrittArgumente at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · cases h

private theorem layoutRuf_funktionen (frame : Rahmen) (name : Identifier)
    (sources : List (Ty .value)) (bind : Option (Ty .value)) :
    (frame.ruf name sources bind).funktionen = frame.funktionen := by
  unfold Rahmen.ruf
  dsimp only
  simp only [Id.run, Rahmen.halt]
  repeat' first | rfl | split

private theorem layoutStarte_funktionen (frame : Rahmen) (name : Identifier) :
    ((Befehl.starte name).auswerten frame).funktionen = frame.funktionen := by
  unfold Befehl.auswerten
  dsimp only
  have pureRahmen (r : Rahmen) : (pure r : Id Rahmen) = r := rfl
  simp only [Id.run, pureRahmen, Rahmen.halt, layoutRuf_funktionen]
  repeat' first | rfl | split
  all_goals
    rw [layoutRuf_funktionen]
    exact layoutEintrittArgumente_funktionen _ _ _ (by assumption)

/-- Executing a command leaves the installed functions untouched, except that a
    definition header installs exactly `⟨name, pc + 1, …⟩` at the front. -/
theorem funktionen_auswerten (b : Befehl) (r : Rahmen) (live : Nat → Bool) :
    (b.auswerten r live).funktionen =
      match b with
      | .definiere name ps res g skip m calls eff =>
          ⟨name, r.pc + 1, ps, res, g, m, calls, eff⟩ :: r.funktionen
      | _ => r.funktionen := by
  cases b with
  | definiere name ps res g skip m calls eff => rfl
  | zugriff z => exact layoutZugriff_funktionen z r 0
  | faden z => exact layoutFaden_funktionen z r 0
  | starte name => exact layoutStarte_funktionen r name
  | _ =>
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [Befehl.auswerten, Id.run, pureRahmen, Rahmen.schreibe, Rahmen.weiter,
        Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr,
        Rahmen.setzeMass, Rahmen.bindeRegion, layoutRuf_funktionen]
      repeat' first | rfl | split

/-- A command that is not a definition header leaves the installed functions untouched. -/
theorem funktionen_auswerten_identisch (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : ∀ name ps res g skip m calls eff,
      b ≠ Befehl.definiere name ps res g skip m calls eff) :
    (b.auswerten r live).funktionen = r.funktionen := by
  rw [funktionen_auswerten]
  cases b <;> simp only [reduceCtorEq]
  · rename_i name ps res g skip m calls eff
    exact (h name ps res g skip m calls eff rfl).elim

end Gabbro.Core.Ast.InternalState
