module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Ast.Semantik.Runtime.Klasse.Schritt
public import Core.Ast.Semantik.Runtime.Faden.Form

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem nichtAktivStopp (r : Rahmen) (reason : Abschluss)
    (reply : Option Dynamisch) :
    ¬ { r with stopp := some reason, rueckgabe := reply }.Aktiv := by
  intro h
  cases h.1

private theorem fadenLinear {form : Fadenform} {r : Rahmen} {v : Int} :
    ¬ (form.uebertrag r v).Aktiv ∨
      ((form.uebertrag r v).pc = r.pc + 1 ∧
       (form.uebertrag r v).fortsetzungen = r.fortsetzungen ∧
       (form.uebertrag r v).funktion = r.funktion ∧
       (form.uebertrag r v).zaehler = r.zaehler) := by
  cases form with
  | beende quelle =>
      exact Or.inl (by simpa only [Fadenform.uebertrag] using
        nichtAktivStopp r Abschluss.fertig r.rueckgabe)
  | wechsle kern kind =>
      dsimp only [Fadenform.uebertrag, Rahmen.weiter]
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  | kernStart kern kind =>
      dsimp only [Fadenform.uebertrag, Rahmen.weiter]
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  | starte ziel eintritt typ uebergabe =>
      dsimp only [Fadenform.uebertrag, Rahmen.bindeGelesen]
      split
      · dsimp only [Rahmen.schreibe]
        exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl (nichtAktivStopp r Abschluss.ungueltigerWert r.rueckgabe)
  | verbinde ziel kind typ =>
      dsimp only [Fadenform.uebertrag, Rahmen.bindeGelesen]
      split
      · dsimp only [Rahmen.schreibe]
        exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl (nichtAktivStopp r Abschluss.ungueltigerWert r.rueckgabe)

/-- A linear instruction either ends its frame or advances by exactly one
    instruction, leaving the continuation stack, the owning function and the
    counter layout untouched. -/
theorem kostenLinearRahmen {b : Befehl} {r : Rahmen} {live : Nat → Bool} {v : Int}
    (art : kostenTaktart b = .linear) :
    ¬ (b.uebertrag r live v).Aktiv ∨
      ((b.uebertrag r live v).pc = r.pc + 1 ∧
       (b.uebertrag r live v).fortsetzungen = r.fortsetzungen ∧
       (b.uebertrag r live v).funktion = r.funktion ∧
       (b.uebertrag r live v).zaehler = r.zaehler) := by
  cases b <;> simp only [kostenTaktart] at art
  all_goals try cases art
  all_goals
    first
    | dsimp only [Befehl.uebertrag, Befehl.auswerten]
      exact Or.inl (nichtAktivStopp r Abschluss.fertig r.lokale.head?.join)
    | dsimp only [Befehl.uebertrag, Befehl.auswerten, Rahmen.schreibe,
        Rahmen.installSchema, Rahmen.weiter, Rahmen.halt]
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    | dsimp only [Befehl.uebertrag]
      exact fadenLinear
    | dsimp only [Befehl.uebertrag, Befehl.auswerten, Rahmen.bindeRegion, Id.run]
      split <;> try split <;> try split <;> try split
      all_goals try dsimp only [Rahmen.schreibe, Rahmen.halt]
      all_goals first
        | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
        | exact Or.inl (nichtAktivStopp r Abschluss.ungueltigerWert r.rueckgabe)
        | exact Or.inl (nichtAktivStopp r Abschluss.ungueltigerBereich r.rueckgabe)

end Gabbro.Core.Beobachtung
