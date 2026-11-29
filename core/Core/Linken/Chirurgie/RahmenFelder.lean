module

public import Core.Linken.Chirurgie.SegmentDaten

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Only `definiere` changes a context's function table. The case split follows the instruction
    constructors; each surviving branch is a record update that leaves the field untouched. -/
theorem auswerten_funktionen_erhaelt (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : ∀ name ps res globals skip measure calls effects,
      b ≠ .definiere name ps res globals skip measure calls effects) :
    (b.auswerten r live).funktionen = r.funktionen := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
    Rahmen.weiter, Rahmen.ruf, Rahmen.rueckkehr, Rahmen.setzeMass, Rahmen.pass,
    Zugriffsform.uebertrag, Fadenform.uebertrag, Befehl.uebertrag, Rahmen.bindeRegion,
    Rahmen.bindeGelesen, Rahmen.eintrittArgumente, Id.run, id_eq] at h ⊢
  all_goals
    first
    | exact (h _ _ _ _ _ _ _ _ rfl).elim
    | repeat' first | rfl | split | simp_all

/-- A `definiere` installs exactly one function, whose address is the successor of the defining
    slot. The function body begins there, so every installed address is a one-after-define position. -/
theorem definiere_funktionen (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
    (globals skip : Nat) (measure : Bool) (calls : List Rufstelle)
    (effects : Option (List CarrierEffect)) (r : Rahmen) (live : Nat → Bool) :
    (Befehl.auswerten (.definiere name ps res globals skip measure calls effects) r live).funktionen =
      ⟨name, r.pc + 1, ps, res, globals, measure, calls, effects⟩ :: r.funktionen := rfl

/-- A call either refuses (keeping the continuation stack) or pushes exactly one continuation whose
    resume position is the successor of the call slot. -/
theorem ruf_fortsetzungen (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) :
    (r.ruf name args bind).fortsetzungen = r.fortsetzungen ∨
      ∃ k, (r.ruf name args bind).fortsetzungen = k :: r.fortsetzungen ∧ k.pc = r.pc + 1 := by
  unfold Rahmen.ruf
  dsimp only [Id.run]
  repeat' first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, rfl⟩ | split

/-- A `starte` runs a static preamble over the function table and then calls. Every early exit keeps
    the continuation stack; the call itself is covered by the same one-continuation shape. -/
theorem starte_fortsetzungen (r : Rahmen) (name : Identifier) (live : Nat → Bool) :
    (Befehl.auswerten (.starte name) r live).fortsetzungen = r.fortsetzungen ∨
      ∃ k, (Befehl.auswerten (.starte name) r live).fortsetzungen = k :: r.fortsetzungen ∧
        k.pc = r.pc + 1 := by
  unfold Befehl.auswerten Rahmen.ruf
  dsimp only [Id.run]
  repeat' first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, rfl⟩ | split

end Gabbro.Core.Linken
