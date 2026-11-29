module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLageUebertrag

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem bindeGelesen_felder (r : Rahmen) (ziel : Nat) (typ : Ty .value) (v : Int) :
    (r.bindeGelesen ziel typ v).funktion = r.funktion ∧
      (r.bindeGelesen ziel typ v).fortsetzungen = r.fortsetzungen := by
  unfold Rahmen.bindeGelesen
  split <;> simp only [Rahmen.schreibe, Rahmen.halt] <;> exact ⟨trivial, trivial⟩

private theorem bindeGelesen_pc (r : Rahmen) (ziel : Nat) (typ : Ty .value) (v : Int) :
    (r.bindeGelesen ziel typ v).pc = r.pc ∨ (r.bindeGelesen ziel typ v).pc = r.pc + 1 := by
  unfold Rahmen.bindeGelesen
  split
  · simp only [Rahmen.schreibe]
    exact Or.inr trivial
  · simp only [Rahmen.halt]
    exact Or.inl trivial

private theorem zugriffLage (u : Ast.Unit) {r : Rahmen} {z : Zugriffsform} {v : Int}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some (.zugriff z)) :
    LaderLage u (z.uebertrag r v) := by
  have fields : (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
    cases z with
    | lade ziel region index typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_felder r ziel typ v
    | speichere region index quelle modus => exact ⟨rfl, rfl⟩
    | tausche ziel region index quelle typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_felder r ziel typ v
    | vergleicheTausche ziel region index erwartet neu typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_felder r ziel typ v
    | holeUndAddiere ziel region index betrag typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_felder r ziel typ v
    | erwarte ziel region index erwartet typ modus =>
        simp only [Zugriffsform.uebertrag]
        by_cases same : v = erwartet
        · rw [if_pos same]
          exact bindeGelesen_felder r ziel typ v
        · rw [if_neg same]
          exact ⟨rfl, rfl⟩
    | veroeffentliche region index quelle modus => exact ⟨rfl, rfl⟩
    | zaun modus => exact ⟨rfl, rfl⟩
  have pcStep : (z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1 := by
    cases z with
    | lade ziel region index typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_pc r ziel typ v
    | speichere region index quelle modus => exact Or.inr rfl
    | tausche ziel region index quelle typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_pc r ziel typ v
    | vergleicheTausche ziel region index erwartet neu typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_pc r ziel typ v
    | holeUndAddiere ziel region index betrag typ modus =>
        simpa only [Zugriffsform.uebertrag] using bindeGelesen_pc r ziel typ v
    | erwarte ziel region index erwartet typ modus =>
        simp only [Zugriffsform.uebertrag]
        by_cases same : v = erwartet
        · rw [if_pos same]
          exact bindeGelesen_pc r ziel typ v
        · rw [if_neg same]
          exact Or.inl rfl
    | veroeffentliche region index quelle modus => exact Or.inr rfl
    | zaun modus => exact Or.inr rfl
  rcases pcStep with hp | hp
  · exact laderLage_formFelder u here fields.1 fields.2 hp
  · exact laderLage_formFelderSucc u here fields.1 fields.2 hp lookup
      (by intro n ps res g skip m calls eff eq; cases eq)
      (by intro h; cases h)

private theorem fadenLage (u : Ast.Unit) {r : Rahmen} {z : Fadenform} {v : Int}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some (.faden z)) :
    LaderLage u (z.uebertrag r v) := by
  have fields : (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
    cases z with
    | starte ziel eintritt typ uebergabe =>
        simpa only [Fadenform.uebertrag] using bindeGelesen_felder r ziel typ v
    | beende quelle => exact ⟨rfl, rfl⟩
    | verbinde ziel kind typ =>
        simpa only [Fadenform.uebertrag] using bindeGelesen_felder r ziel typ v
    | wechsle kern kind => exact ⟨rfl, rfl⟩
    | kernStart kern kind => exact ⟨rfl, rfl⟩
  have pcStep : (z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1 := by
    cases z with
    | starte ziel eintritt typ uebergabe =>
        simpa only [Fadenform.uebertrag] using bindeGelesen_pc r ziel typ v
    | beende quelle => exact Or.inl rfl
    | verbinde ziel kind typ =>
        simpa only [Fadenform.uebertrag] using bindeGelesen_pc r ziel typ v
    | wechsle kern kind => exact Or.inr rfl
    | kernStart kern kind => exact Or.inr rfl
  rcases pcStep with hp | hp
  · exact laderLage_formFelder u here fields.1 fields.2 hp
  · exact laderLage_formFelderSucc u here fields.1 fields.2 hp lookup
      (by intro n ps res g skip m calls eff eq; cases eq)
      (by intro h; cases h)

theorem LaderLage.uebertrag (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some b)
    {live : Nat → Bool} {v : Int} : LaderLage u (b.uebertrag r live v) := by
  by_cases haccess : ∃ z, b = .zugriff z
  · rcases haccess with ⟨z, rfl⟩
    simpa only [Befehl.uebertrag] using zugriffLage u here lookup (z := z) (v := v)
  · by_cases hfaden : ∃ z, b = .faden z
    · rcases hfaden with ⟨z, rfl⟩
      simpa only [Befehl.uebertrag] using fadenLage u here lookup (z := z) (v := v)
    · have heq : b.uebertrag r live v = b.auswerten r live := by
        cases b with
        | zugriff z => exact (haccess ⟨z, rfl⟩).elim
        | faden z => exact (hfaden ⟨z, rfl⟩).elim
        | _ => rfl
      rw [heq]
      exact laderLage_auswerten u here lookup


end Gabbro.Core.Beobachtung
