module

public import Core.Linken.Chirurgie.SegmentDaten

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Only `definiere` changes a context's function table. -/
theorem auswerten_funktionen_erhaelt (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : ∀ name ps res globals skip measure calls effects,
      b ≠ .definiere name ps res globals skip measure calls effects) :
    (b.auswerten r live).funktionen = r.funktionen := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
    Rahmen.weiter, Rahmen.ruf, Rahmen.rueckkehr, Rahmen.setzeMass, Rahmen.pass,
    Zugriffsform.uebertrag, Fadenform.uebertrag, Befehl.uebertrag, Rahmen.bindeRegion,
    Id.run, id_eq] at h ⊢
  all_goals
    first
    | exact (h _ _ _ _ _ _ _ _ rfl).elim
    | repeat split <;> rfl

end Gabbro.Core.Linken
