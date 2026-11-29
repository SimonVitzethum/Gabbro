module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequentialBasics
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestortPositiv

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem aktiv_nichtBeendet {r : Rahmen} (active : r.Aktiv) :
    (r.stopp.isSome || r.rueckgabe.isSome) = false := by
  rw [Rahmen.Aktiv] at active
  rcases active with ⟨stopped, returned⟩
  simp only [stopped, returned, Option.isSome_none, Bool.false_or]

private theorem rahmenRestbudget_nichtAktiv {u : Ast.Unit} {r : Rahmen}
    (inactive : ¬ r.Aktiv) : rahmenRestbudget u r = some 0 := by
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

/-- The profile and the reservation of an active frame decompose out of a
    defined residual budget. -/
theorem zustandRestbudget_ort {u : Ast.Unit} {c : Kontext} {s : Zustand} {rest : Nat}
    (active : (s.lokal c).Aktiv) (budget : zustandRestbudget u c s = some rest) :
    ∃ depth saved current,
      gespeichertesRestbudget u (s.lokal c).fortsetzungen = some (depth, saved) ∧
      kostenRestAmOrt u depth (s.lokal c).pc (s.lokal c).funktion (s.lokal c).zaehler =
        some current ∧ rest = saved + current := by
  rw [zustandRestbudget, rahmenRestbudget, aktiv_nichtBeendet active] at budget
  rw [if_neg Bool.false_eq_true_eq_False] at budget
  cases stackBudget : gespeichertesRestbudget u (s.lokal c).fortsetzungen with
  | none =>
      simp only [stackBudget, Option.bind_eq_bind, Option.bind_none] at budget
      cases budget
  | some pair =>
      cases pair with
      | mk depth saved =>
          rw [stackBudget] at budget
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def] at budget
          cases here : kostenRestAmOrt u depth (s.lokal c).pc (s.lokal c).funktion
              (s.lokal c).zaehler with
          | none =>
              rw [here] at budget
              cases budget
          | some current =>
              rw [here] at budget
              simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                Option.pure_def] at budget
              subst rest
              exact ⟨depth, saved, current, rfl, here, rfl⟩

/-- The debit of a sequential tick follows from the successor-row release.
    The transfer shape is supplied by the caller, so one lemma serves every
    sequential instruction class. -/
theorem kostenRestAbnahme_sequential {u : Ast.Unit} {c : Kontext} {s after : Zustand}
    {rest : Nat} {b : Befehl}
    (outcome : ¬ (after.lokal c).Aktiv ∨
      ((after.lokal c).Aktiv ∧ (after.lokal c).pc = (s.lokal c).pc + 1 ∧
       (after.lokal c).fortsetzungen = (s.lokal c).fortsetzungen ∧
       (after.lokal c).funktion = (s.lokal c).funktion ∧
       (after.lokal c).zaehler = (s.lokal c).zaehler))
    (active : (s.lokal c).Aktiv)
    (budget : zustandRestbudget u c s = some rest)
    (head : (programm u).code[(s.lokal c).pc]? = some b)
    (sequential : sequentialArt b)
    (release : ∀ depth pc name counts current,
      kostenRestAmOrt u depth pc name counts = some current →
      (programm u).code[pc]? = some b → sequentialArt b →
      ∃ next, kostenRestAmOrt u depth (pc + 1) name counts = some next ∧
        next + 1 ≤ current) :
    ∃ next, zustandRestbudget u c after = some next ∧ next + 1 ≤ rest := by
  obtain ⟨depth, saved, current, stackBudget, here, restEq⟩ :=
    zustandRestbudget_ort active budget
  rcases outcome with halted | moved
  · refine ⟨0, ?_, ?_⟩
    · simpa only [zustandRestbudget] using rahmenRestbudget_nichtAktiv halted
    · have positive := kostenRestAmOrt_ge_eins here
      omega
  · rcases moved with ⟨activeOut, pcEq, stackEq, funEq, countEq⟩
    obtain ⟨nextRow, nextHere, drop⟩ := release depth (s.lokal c).pc
      (s.lokal c).funktion (s.lokal c).zaehler current here head sequential
    refine ⟨saved + nextRow, ?_, ?_⟩
    · rw [zustandRestbudget, rahmenRestbudget, aktiv_nichtBeendet activeOut]
      rw [if_neg Bool.false_eq_true_eq_False]
      rw [pcEq, stackEq, funEq, countEq]
      simp only [stackBudget, nextHere, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
    · omega

end Gabbro.Core.Beobachtung
