module

public import Core.Linken.Chirurgie.SegmentDaten

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The entry-data construction keeps every frame field but the locals and temporaries. -/
theorem eintrittArgumente_felder (r : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : r.eintrittArgumente types = some entry) :
    entry.funktionen = r.funktionen ∧ entry.fortsetzungen = r.fortsetzungen ∧ entry.pc = r.pc := by
  unfold Rahmen.eintrittArgumente at h
  by_cases hnil : types = []
  · simp only [hnil, if_true] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · simp only [hnil, if_false] at h
    by_cases hok : types.all (fun x => x == Ty.ownedRegion) && types.length ≤ r.arrivalRegions.length
    · simp only [hok, if_true] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · simp only [hok, if_false] at h
      cases h

theorem eintrittArgumente_funktionen (r : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : r.eintrittArgumente types = some entry) : entry.funktionen = r.funktionen :=
  (eintrittArgumente_felder r types entry h).1

theorem eintrittArgumente_fortsetzungen (r : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : r.eintrittArgumente types = some entry) : entry.fortsetzungen = r.fortsetzungen :=
  (eintrittArgumente_felder r types entry h).2.1

theorem eintrittArgumente_pc (r : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : r.eintrittArgumente types = some entry) : entry.pc = r.pc :=
  (eintrittArgumente_felder r types entry h).2.2

/-- A call never removes a function definition: every early exit keeps the table and the successful
    transfer writes back the same table. -/
theorem ruf_funktionen (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) : (r.ruf name args bind).funktionen = r.funktionen := by
  unfold Rahmen.ruf
  simp only [Rahmen.halt, Id.run]
  repeat' first | rfl | split

/-- A call either refuses (keeping the continuation stack) or pushes exactly one continuation whose
    resume position is the successor of the call slot. -/
theorem ruf_fortsetzungen (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) :
    (r.ruf name args bind).fortsetzungen = r.fortsetzungen ∨
      ∃ k, (r.ruf name args bind).fortsetzungen = k :: r.fortsetzungen ∧ k.pc = r.pc + 1 := by
  unfold Rahmen.ruf
  dsimp only [Id.run]
  repeat' first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, rfl⟩ | split

/-- A start keeps the function table and the continuation stack: its preamble only refuses, and the
    final call keeps both fields of the frame handed to it. -/
theorem starte_auswerten (r : Rahmen) (name : Identifier) (live : Nat → Bool) :
    (Befehl.auswerten (.starte name) r live).funktionen = r.funktionen ∧
      ((Befehl.auswerten (.starte name) r live).fortsetzungen = r.fortsetzungen ∨
        ∃ k, (Befehl.auswerten (.starte name) r live).fortsetzungen = k :: r.fortsetzungen ∧
          k.pc = r.pc + 1) := by
  by_cases hn : (r.funktionen.map fun f => f.name.val).Nodup
  · cases h2 : r.funktionen.find? (fun f => !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | some _ =>
      constructor
      · simp only [Befehl.auswerten, hn, h2, Rahmen.halt, Id.run]; rfl
      · left; simp only [Befehl.auswerten, hn, h2, Rahmen.halt, Id.run]; rfl
    | none =>
      cases h3 : (r.funktionen.flatMap Funktion.ruft).find? (fun call => !(call.passt r.funktionen)) with
      | some _ =>
        constructor
        · simp only [Befehl.auswerten, hn, h2, h3, Rahmen.halt, Id.run]; rfl
        · left; simp only [Befehl.auswerten, hn, h2, h3, Rahmen.halt, Id.run]; rfl
      | none =>
        cases h4 : Funktion.finde r.funktionen name with
        | none =>
          constructor
          · simp only [Befehl.auswerten, hn, h2, h3, h4, Rahmen.halt, Id.run]; rfl
          · left; simp only [Befehl.auswerten, hn, h2, h3, h4, Rahmen.halt, Id.run]; rfl
        | some target =>
          cases h5 : r.eintrittArgumente target.parameter with
          | none =>
            constructor
            · simp only [Befehl.auswerten, hn, h2, h3, h4, h5, Rahmen.halt, Id.run]; rfl
            · left; simp only [Befehl.auswerten, hn, h2, h3, h4, h5, Rahmen.halt, Id.run]; rfl
          | some entry =>
            have hausw : Befehl.auswerten (.starte name) r live =
                entry.ruf name target.parameter target.result := by
              simp only [Befehl.auswerten, hn, h2, h3, h4, h5, Rahmen.halt, Id.run]
              rfl
            constructor
            · rw [hausw, ruf_funktionen]
              exact eintrittArgumente_funktionen r target.parameter entry h5
            · rw [hausw]
              rcases ruf_fortsetzungen entry name target.parameter target.result with hkeep | ⟨k, hk, hkpc⟩
              · left
                rw [hkeep]
                exact eintrittArgumente_fortsetzungen r target.parameter entry h5
              · right
                refine ⟨k, ?_, ?_⟩
                · rw [hk]
                  exact congrArg (fun stack => k :: stack)
                    (eintrittArgumente_fortsetzungen r target.parameter entry h5)
                · rw [← eintrittArgumente_pc r target.parameter entry h5]
                  exact hkpc
  · constructor
    · simp only [Befehl.auswerten, hn, Rahmen.halt, Id.run]; rfl
    · left; simp only [Befehl.auswerten, hn, Rahmen.halt, Id.run]; rfl

/-- Only `definiere` changes a context's function table. -/
theorem auswerten_funktionen_erhaelt (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : ∀ name ps res globals skip measure calls effects,
      b ≠ .definiere name ps res globals skip measure calls effects) :
    (b.auswerten r live).funktionen = r.funktionen := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
    Rahmen.weiter, Rahmen.ruf, Rahmen.rueckkehr, Rahmen.setzeMass, Rahmen.pass,
    Zugriffsform.uebertrag, Fadenform.uebertrag, Befehl.uebertrag, Rahmen.bindeRegion,
    Rahmen.bindeGelesen, ruf_funktionen, Id.run] at h ⊢
  all_goals
    first
    | exact (h _ _ _ _ _ _ _ _ rfl).elim
    | exact (starte_auswerten r _ live).1
    | repeat' first | rfl | split | simp_all

/-- A `definiere` installs exactly one function, whose address is the successor of the defining
    slot. -/
theorem definiere_funktionen (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
    (globals skip : Nat) (measure : Bool) (calls : List Rufstelle)
    (effects : Option (List CarrierEffect)) (r : Rahmen) (live : Nat → Bool) :
    (Befehl.auswerten (.definiere name ps res globals skip measure calls effects) r live).funktionen =
      ⟨name, r.pc + 1, ps, res, globals, measure, calls, effects⟩ :: r.funktionen := rfl

/-- Every instruction but a call, a start and a return leaves the continuation stack untouched. -/
theorem auswerten_fortsetzungen_erhaelt (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : (∀ name args bind, b ≠ .rufe name args bind) ∧
      (∀ name, b ≠ .starte name) ∧ (∀ src typ, b ≠ .zurueck src typ) ∧ b ≠ .rueckVoid) :
    (b.auswerten r live).fortsetzungen = r.fortsetzungen := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
    Rahmen.weiter, Rahmen.rueckkehr, Rahmen.setzeMass, Rahmen.pass,
    Zugriffsform.uebertrag, Fadenform.uebertrag, Befehl.uebertrag, Rahmen.bindeRegion,
    Rahmen.bindeGelesen, Id.run] at h ⊢
  all_goals
    first
    | exact (h.1 _ _ _ rfl).elim
    | exact (h.2.1 _ rfl).elim
    | exact (h.2.2.1 _ _ rfl).elim
    | exact h.2.2.2 rfl
    | repeat' first | rfl | split | simp_all

/-- Only calls and starts add a continuation and returns pop one; every other instruction keeps the
    stack. The added continuation resumes at the successor of its instruction. -/
theorem auswerten_fortsetzungen_erhaelt_oder_neu (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : (∀ name args bind, b ≠ .rufe name args bind) ∧
      (∀ name, b ≠ .starte name) ∧ (∀ src typ, b ≠ .zurueck src typ) ∧ b ≠ .rueckVoid) :
    (b.auswerten r live).fortsetzungen = r.fortsetzungen ∨
      ∃ k, (b.auswerten r live).fortsetzungen = k :: r.fortsetzungen ∧ k.pc = r.pc + 1 := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
    Rahmen.weiter, Rahmen.rueckkehr, Rahmen.setzeMass, Rahmen.pass,
    Zugriffsform.uebertrag, Fadenform.uebertrag, Befehl.uebertrag, Rahmen.bindeRegion,
    Rahmen.bindeGelesen, Id.run] at h ⊢
  all_goals
    first
    | exact (h.1 _ _ _ rfl).elim
    | exact (h.2.1 _ rfl).elim
    | exact (h.2.2.1 _ _ rfl).elim
    | exact h.2.2.2 rfl
    | exact (starte_auswerten r _ live).2
    | repeat' first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, rfl⟩ | split | simp_all

end Gabbro.Core.Linken
