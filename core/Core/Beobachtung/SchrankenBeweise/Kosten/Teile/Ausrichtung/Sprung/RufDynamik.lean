module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RufProfil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.VorwaertsRestDynamik

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A stopped frame keeps no executable continuation and no residual budget. -/
private theorem rufRahmen_nichtAktiv {u : Ast.Unit} {r : Rahmen} (inactive : ¬ r.Aktiv) :
    rahmenRestbudget u r = some 0 := by
  unfold rahmenRestbudget
  rw [Rahmen.Aktiv] at inactive
  by_cases stopped : r.stopp = none
  · have returned : r.rueckgabe ≠ none := by
      intro same
      exact inactive ⟨stopped, same⟩
    cases marker : r.rueckgabe with
    | none => exact (returned marker).elim
    | some _ => simp only [stopped, marker, Option.isSome_none, Option.isSome_some,
        Bool.false_or, Bool.true_or, if_true]
  · cases marker : r.stopp with
    | none => exact (stopped marker).elim
    | some _ => simp only [marker, Option.isSome_some, Bool.true_or, if_true]

private theorem rufHalt_nichtAktiv (r : Rahmen) (reason : Abschluss) : ¬ (r.halt reason).Aktiv := by
  rw [Rahmen.Aktiv]
  simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and]
  intro h
  cases h

/-- A successful call pushes exactly one continuation of the caller and moves
    to the callee. The continuation inherits the caller's counter state. -/
theorem rufFortsetzung_ausWert {b : Befehl} (art : kostenTaktart b = .ruf)
    (r : Rahmen) (live : Nat → Bool) (active : (b.auswerten r live).Aktiv) :
    ∃ k : Fortsetzung, (b.auswerten r live).fortsetzungen = k :: r.fortsetzungen ∧
      k.pc = r.pc + 1 ∧ k.funktion = r.funktion ∧ k.zaehler = r.zaehler := by
  cases b with
  | rufe name args bind =>
      simp only [kostenTaktart] at art
      simp only [Befehl.auswerten] at active ⊢
      unfold Rahmen.ruf at active ⊢
      simp only [Id.run] at active ⊢
      repeat' first
        | (exfalso; exact rufHalt_nichtAktiv _ _ active)
        | split
        | (refine ⟨_, ?_, rfl, rfl, rfl⟩; rfl)
  | starte name =>
      simp only [kostenTaktart] at art
      simp only [Befehl.auswerten] at active ⊢
      simp only [Id.run] at active ⊢
      repeat' first
        | (exfalso; exact rufHalt_nichtAktiv _ _ active)
        | split
        | (refine ⟨_, ?_, rfl, rfl, rfl⟩; rfl)
  | _ => simp only [kostenTaktart] at art; cases art

end Gabbro.Core.Beobachtung
