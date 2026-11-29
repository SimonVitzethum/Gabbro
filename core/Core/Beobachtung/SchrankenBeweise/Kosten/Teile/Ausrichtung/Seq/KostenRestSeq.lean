module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBand
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequentialRest
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequenziellerRahmen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The one-tick debit for a sequential instruction whose successor still has
    a row. The no-successor case is handled by the halted outcome. -/
theorem kostenRestAbnahme_seqMitFolger {u : Ast.Unit} {c : Kontext} {s after : Zustand}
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
      pc + 1 < (programm u).code.length →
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
    obtain ⟨depthOut, savedOut, _, stackOut, hereOut, _⟩ :=
      zustandRestbudget_ort activeOut (by
        unfold zustandRestbudget
        rw [rahmenRestbudget, Rahmen.Aktiv] at activeOut ⊢
        simp only [activeOut.1, activeOut.2, Bool.true_or, Bool.false_or, if_false]
        have runs : ∃ pair, gespeichertesRestbudget u (after.lokal c).fortsetzungen = some pair := by
          unfold zustandRestbudget at budget
          rw [rahmenRestbudget, Rahmen.Aktiv] at budget
          simp only [active.1, active.2, Bool.false_or, Bool.false_eq_true, if_false] at budget
          split at budget <;> rename_i p <;> simp at budget
          · exact ⟨p, rfl⟩
          · cases budget
        obtain ⟨pair, pairEq⟩ := runs
        rw [pairEq]
        split <;> rename_i q <;> simp [*])
    have depthEq : depthOut = depth := by
      rw [stackEq] at stackOut
      cases stackBudget : gespeichertesRestbudget u (s.lokal c).fortsetzungen with
      | none => cases stackBudget at stackOut
      | some pairS =>
          cases pairS with
          | mk d sv =>
              rw [stackBudget] at stackOut
              exact Option.some.inj stackOut |>.1
    subst depthOut
    have pcBound : (s.lokal c).pc + 1 < (programm u).code.length := by
      unfold kostenRestAmOrt at hereOut
      split at hereOut
      · rename_i rows
        have idx : (after.lokal c).pc < rows.length := by
          split at hereOut
          · rename_i slot
            exact (List.getElem?_eq_some_iff.mp slot).1
          · cases hereOut
        rw [unitRestProfil_laenge] at idx
        rw [pcEq] at idx
        exact idx
      · cases hereOut
    obtain ⟨nextRow, nextHere, drop⟩ := release depth (s.lokal c).pc
      (s.lokal c).funktion (s.lokal c).zaehler current here head sequential pcBound
    refine ⟨saved + nextRow, ?_, ?_⟩
    · unfold zustandRestbudget
      rw [rahmenRestbudget, Rahmen.Aktiv] at activeOut ⊢
      simp only [activeOut.1, activeOut.2, Bool.true_or, Bool.false_or, if_false] at *
      rw [pcEq, stackEq, funEq, countEq]
      simp only [stackBudget, nextHere]
    · omega

/-- A sequential band of the whole program yields the release premise. -/
theorem seqBand_release {u : Ast.Unit} {depth pc : Nat} {owner name : Option Identifier}
    {counts : Nat → Option Nat} {current : Nat} {b : Befehl}
    {rows : List (Option KostenRestOrt)} {top footer : KostenRestZeile}
    (profile : unitRestProfil u depth = some rows)
    (band : SeqBand (programm u).code rows top footer owner)
    (here : kostenRestAmOrt u depth pc name counts = some current)
    (head : (programm u).code[pc]? = some b) (seq : sequentialArt b)
    (pcBound : pc + 1 < (programm u).code.length) :
    ∃ next, kostenRestAmOrt u depth (pc + 1) name counts = some next ∧ next + 1 ≤ current := by
  obtain ⟨row, rowAt, rowEq⟩ : ∃ row, rows[pc]? = some (some ⟨owner, row⟩) ∧
      row.wert counts = current := by
    unfold kostenRestAmOrt at here
    rw [profile] at here
    cases slot : rows[pc]? with
    | none =>
        simp only [slot, Option.bind_eq_bind, Option.bind_none, Option.join_none] at here
        cases here
    | some placeOpt =>
        cases placeOpt with
        | none =>
            simp only [slot, Option.some_bind, Option.bind_none, Option.join_none] at here
            cases here
        | some place =>
            simp only [slot, Option.some_bind, Option.bind_some, Option.join_some] at here
            by_cases matches : place.name.map Subtype.val = name.map Subtype.val
            · simp only [matches, if_true, Option.some.injEq] at here
              exact ⟨place.zeile, slot, here.symm⟩
            · simp only [matches, if_false] at here
              cases here
  obtain ⟨next, nextAt, drop⟩ := band.2.1 pc b counts pcBound head seq
  refine ⟨next.wert counts, ?_, ?_⟩
  · unfold kostenRestAmOrt
    rw [profile, nextAt]
    simp only [Option.some_bind, Option.bind_some, Option.join_some, if_pos rfl]
  · rw [← rowEq]
    exact drop

end Gabbro.Core.Beobachtung
