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
    Id.run, id_eq] at h ⊢
  all_goals
    first
    | exact (h _ _ _ _ _ _ _ _ rfl).elim
    | repeat split <;> rfl

/-- A `definiere` installs exactly one function, whose address is the successor of the defining
    slot. The function body begins there, so every installed address is a one-after-define position. -/
theorem definiere_funktionen (name : Identifier) (ps : List (Ty .value)) (res : Option (Ty .value))
    (globals skip : Nat) (measure : Bool) (calls : List Rufstelle)
    (effects : Option (List CarrierEffect)) (r : Rahmen) (live : Nat → Bool) :
    (Befehl.auswerten (.definiere name ps res globals skip measure calls effects) r live).funktionen =
      ⟨name, r.pc + 1, ps, res, globals, measure, calls, effects⟩ :: r.funktionen := rfl

/-- A call either refuses (keeping the continuation stack) or pushes exactly one continuation whose
    resume position is the successor of the call slot. Unfolding the evaluation exposes the four
    decision points; each is discharged by naming its scrutinee. -/
theorem ruf_fortsetzungen (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) :
    (r.ruf name args bind).fortsetzungen = r.fortsetzungen ∨
      (r.ruf name args bind).fortsetzungen =
        ⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen, r.funktion, r.mass, bind⟩ ::
          r.fortsetzungen := by
  unfold Rahmen.ruf
  simp only [Id.run, id_eq]
  cases hf : Funktion.finde r.funktionen name with
  | none => simp only [hf, Option.bind_none, ↓reduceIte]
  | some callee =>
    cases ha : r.rufArgumente 0 args callee.parameter with
    | none => simp only [hf, ha, Option.bind_none, ↓reduceIte]
    | some vals =>
      cases hb : bind with
      | none =>
        by_cases hrec : (⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen, r.funktion,
            r.mass, none⟩ :: r.fortsetzungen).any
            (fun k => (k.funktion.map Subtype.val) == some name.val) && !callee.misstAbstieg
        · simp only [hf, ha, hb, hrec, Bool.and_eq_true]
          exact Or.inl rfl
        · simp only [hf, ha, hb, hrec, Bool.and_eq_true]
          exact Or.inr rfl
      | some target =>
        cases hres : callee.result with
        | none => simp only [hf, ha, hb, hres, Option.bind_none, ↓reduceIte]
        | some source =>
          cases hfit : tyFits source target with
          | false => simp only [hf, ha, hb, hres, hfit, Bool.not_eq_true, ↓reduceIte]
          | true =>
            by_cases hrec : (⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen, r.funktion,
                r.mass, some target⟩ :: r.fortsetzungen).any
                (fun k => (k.funktion.map Subtype.val) == some name.val) && !callee.misstAbstieg
            · simp only [hf, ha, hb, hres, hfit, Bool.not_eq_true, hrec, ↓reduceIte]
              exact Or.inl rfl
            · simp only [hf, ha, hb, hres, hfit, Bool.not_eq_true, hrec, ↓reduceIte]
              exact Or.inr rfl

/-- A `starte` runs a static preamble over the function table and then calls. Every early exit keeps
    the continuation stack; the call itself is covered by `ruf_fortsetzungen`. -/
theorem starte_fortsetzungen (r : Rahmen) (name : Identifier) (live : Nat → Bool) :
    (Befehl.auswerten (.starte name) r live).fortsetzungen = r.fortsetzungen ∨
      ∃ args bind,
        (Befehl.auswerten (.starte name) r live).fortsetzungen =
          (r.ruf name args bind).fortsetzungen := by
  unfold Befehl.auswerten Rahmen.ruf
  simp only [Id.run, id_eq]
  cases hnd : (r.funktionen.map fun f => f.name.val).Nodup with
  | false => simp only [hnd, Bool.not_eq_true, ↓reduceIte]; exact Or.inl rfl
  | true =>
    cases hrek : r.funktionen.find? (fun f => !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | some bad => simp only [hnd, hrek, ↓reduceIte]; exact Or.inl rfl
    | none =>
      cases hbad : (r.funktionen.flatMap Funktion.ruft).find? (fun call => !(call.passt r.funktionen)) with
      | some bad => simp only [hnd, hrek, hbad, ↓reduceIte]; exact Or.inl rfl
      | none =>
        cases htgt : Funktion.finde r.funktionen name with
        | none => simp only [hnd, hrek, hbad, htgt, ↓reduceIte]; exact Or.inl rfl
        | some target =>
          cases hent : r.eintrittArgumente target.parameter with
          | none => simp only [hnd, hrek, hbad, htgt, hent, ↓reduceIte]; exact Or.inl rfl
          | some entry =>
            simp only [hnd, hrek, hbad, htgt, hent, ↓reduceIte]
            right
            refine ⟨target.parameter, target.result, ?_⟩
            rfl

end Gabbro.Core.Linken
