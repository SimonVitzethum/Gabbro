module

public import Core.Linken.Chirurgie.PrivatEintritt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A successful lookup names a function in the table. -/
theorem finde_mem (funktionen : List Funktion) (name : Identifier) (f : Funktion)
    (h : Funktion.finde funktionen name = some f) : f ∈ funktionen := by
  unfold Funktion.finde at h
  exact List.mem_of_find?_eq_some h

/-- A call either halts or transfers to the address of a function in the acting frame's table. -/
theorem ruf_pc_oder_halt (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) :
    (∃ f ∈ r.funktionen, (r.ruf name args bind).pc = f.adresse) ∨
      (r.ruf name args bind).stopp ≠ none := by
  unfold Rahmen.ruf
  dsimp only [Id.run]
  repeat' split
  all_goals
    first
    | right; simp only [Rahmen.halt, Id.run, pure]
    | left; refine ⟨_, ?_, rfl⟩
      exact finde_mem _ _ _ (by simpa only [Funktion.finde] using ‹Funktion.finde _ _ = some _›)

/-- A start's call is a call on the entry frame: it either halts or transfers to a function address
    of that frame. -/
theorem starte_pc_oder_halt (r : Rahmen) (name : Identifier) (live : Nat → Bool) :
    (∃ f ∈ r.funktionen, (Befehl.auswerten (.starte name) r live).pc = f.adresse) ∨
      (Befehl.auswerten (.starte name) r live).stopp ≠ none := by
  by_cases hn : (r.funktionen.map fun f => f.name.val).Nodup
  · cases h2 : r.funktionen.find? (fun f => !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | some _ => right; simp only [Befehl.auswerten, hn, h2, Rahmen.halt, Id.run, pure, if_false, not_true_eq_false]
    | none =>
      cases h3 : (r.funktionen.flatMap Funktion.ruft).find? (fun call => !(call.passt r.funktionen)) with
      | some _ => right; simp only [Befehl.auswerten, hn, h2, h3, Rahmen.halt, Id.run, pure, if_false, not_true_eq_false]
      | none =>
        cases h4 : Funktion.finde r.funktionen name with
        | none => right; simp only [Befehl.auswerten, hn, h2, h3, h4, Rahmen.halt, Id.run, pure, if_false, not_true_eq_false]
        | some target =>
          cases h5 : r.eintrittArgumente target.parameter with
          | none => right; simp only [Befehl.auswerten, hn, h2, h3, h4, h5, Rahmen.halt, Id.run, pure, if_false, not_true_eq_false]
          | some entry =>
            have hausw : Befehl.auswerten (.starte name) r live =
                entry.ruf name target.parameter target.result := by
              simp only [Befehl.auswerten, hn, h2, h3, h4, h5, Rahmen.halt, Id.run]
              rfl
            rw [hausw]
            have hres := ruf_pc_oder_halt entry name target.parameter target.result
            have hfenk := eintrittArgumente_funktionen r target.parameter entry h5
            rcases hres with ⟨f, hf, hpc⟩ | hhalt
            · left
              refine ⟨f, ?_, hpc⟩
              rw [hfenk] at hf
              exact hf
            · right
              intro hs
              exact hhalt (by simpa only [Rahmen.halt] using hs)
  · right; simp only [Befehl.auswerten, hn, Rahmen.halt, Id.run, pure, if_false, not_false_eq_true]

/-- A return with a continuation resumes at that continuation's position. -/
theorem rueckkehr_pc (r : Rahmen) (result : Option Dynamisch) (k : Fortsetzung)
    (stack : List Fortsetzung) (hstack : r.fortsetzungen = k :: stack) :
    (r.rueckkehr result).pc = k.pc := by
  rw [Rahmen.rueckkehr, hstack]

end Gabbro.Core.Linken
