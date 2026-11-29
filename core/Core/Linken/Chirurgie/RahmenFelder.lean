module

public import Core.Linken.Chirurgie.SegmentDaten

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A call never removes a function definition: every early exit keeps the table and the successful
    transfer writes back the same table. -/
theorem ruf_funktionen (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) : (r.ruf name args bind).funktionen = r.funktionen := by
  unfold Rahmen.ruf
  simp only [Rahmen.halt, Id.run, id_eq]
  repeat' first | rfl | split

/-- The entry-data construction keeps the function table of its frame. -/
theorem eintrittArgumente_funktionen (r : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : r.eintrittArgumente types = some entry) : entry.funktionen = r.funktionen := by
  unfold Rahmen.eintrittArgumente at h
  by_cases hnil : types = []
  · simp only [hnil, if_true] at h
    cases h
    rfl
  · simp only [hnil, if_false] at h
    by_cases hok : types.all (fun x => x == Ty.ownedRegion) &&
        decide (types.length ≤ r.arrivalRegions.length) = true
    · simp only [hok, if_true] at h
      cases h
      rfl
    · simp only [hok, if_false] at h
      cases h

/-- A start keeps the function table: its preamble only refuses, and the final call keeps the
    table of the frame handed to it. -/
theorem starte_funktionen (r : Rahmen) (name : Identifier) (live : Nat → Bool) :
    (Befehl.auswerten (.starte name) r live).funktionen = r.funktionen := by
  unfold Befehl.auswerten
  dsimp only [Id.run]
  cases hnd : (r.funktionen.map fun f => f.name.val).Nodup with
  | false => simp only [hnd, Bool.not_eq_true, ↓reduceIte]; rfl
  | true =>
    cases hrek : r.funktionen.find? (fun f => !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | some _ => simp only [hnd, hrek, ↓reduceIte]; rfl
    | none =>
      cases hbad : (r.funktionen.flatMap Funktion.ruft).find? (fun call => !(call.passt r.funktionen)) with
      | some _ => simp only [hnd, hrek, hbad, ↓reduceIte]; rfl
      | none =>
        cases htgt : Funktion.finde r.funktionen name with
        | none => simp only [hnd, hrek, hbad, htgt, ↓reduceIte]; rfl
        | some target =>
          cases hent : r.eintrittArgumente target.parameter with
          | none => simp only [hnd, hrek, hbad, htgt, hent, ↓reduceIte]; rfl
          | some entry =>
            simp only [hnd, hrek, hbad, htgt, hent, Bool.not_eq_true, ↓reduceIte]
            rw [ruf_funktionen]
            exact eintrittArgumente_funktionen r target.parameter entry hent

/-- Only `definiere` changes a context's function table. The case split follows the instruction
    constructors; `starte` is discharged by its own lemma and each remaining branch is a record
    update that leaves the field untouched. -/
theorem auswerten_funktionen_erhaelt (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : ∀ name ps res globals skip measure calls effects,
      b ≠ .definiere name ps res globals skip measure calls effects) :
    (b.auswerten r live).funktionen = r.funktionen := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
    Rahmen.weiter, Rahmen.ruf, Rahmen.rueckkehr, Rahmen.setzeMass, Rahmen.pass,
    Zugriffsform.uebertrag, Fadenform.uebertrag, Befehl.uebertrag, Rahmen.bindeRegion,
    Rahmen.bindeGelesen, starte_funktionen, Id.run, id_eq] at h ⊢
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
