module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBand
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequentialRest

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem seqAktiv_nichtBeendet {r : Rahmen} (active : r.Aktiv) :
    (r.stopp.isSome || r.rueckgabe.isSome) = false := by
  rw [Rahmen.Aktiv] at active
  rcases active with ⟨stopped, returned⟩
  simp only [stopped, returned, Option.isSome_none, Bool.false_or]

private theorem seqRahmenRestbudget_nichtAktiv {u : Ast.Unit} {r : Rahmen}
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

/-- The one-tick debit for a sequential instruction with a successor row. The
    terminal instruction ends the frame and is handled by the halted outcome. -/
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
    (pcBound : (s.lokal c).pc + 1 < (programm u).code.length)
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
    · simpa only [zustandRestbudget] using seqRahmenRestbudget_nichtAktiv halted
    · have positive := kostenRestAmOrt_ge_eins here
      omega
  · rcases moved with ⟨activeOut, pcEq, stackEq, funEq, countEq⟩
    obtain ⟨nextRow, nextHere, drop⟩ := release depth (s.lokal c).pc
      (s.lokal c).funktion (s.lokal c).zaehler current here head sequential pcBound
    refine ⟨saved + nextRow, ?_, ?_⟩
    · unfold zustandRestbudget
      rw [rahmenRestbudget, seqAktiv_nichtBeendet activeOut]
      rw [if_neg Bool.false_eq_true_eq_False]
      rw [pcEq, stackEq, funEq, countEq]
      simp only [stackBudget, nextHere, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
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
  obtain ⟨row, next, hrow, hnext, drop⟩ := band.2.1 pc b counts pcBound head seq
  have placeData : ∃ place, rows[pc]? = some (some place) ∧
      place.name.map Subtype.val = name.map Subtype.val ∧
      place.zeile.wert counts = current := by
    unfold kostenRestAmOrt at here
    rw [profile] at here
    generalize hs : rows[pc]? = slot at here
    cases slot with
    | none => simp at here
    | some placeOpt =>
        cases placeOpt with
        | none => simp at here
        | some place =>
            simp at here
            by_cases hname : place.name.map Subtype.val = name.map Subtype.val
            · simp [hname] at here
              exact ⟨place, hs, hname, here⟩
            · simp [hname] at here
  obtain ⟨place, slot, hnamePlace, placeWert⟩ := placeData
  have placeEq : place = ⟨owner, row⟩ := by
    have eq : some (some place) = some (some ⟨owner, row⟩) := slot.symm.trans hrow
    exact Option.some.inj (Option.some.inj eq)
  have nameEq : place.name = owner := congrArg KostenRestOrt.name placeEq
  have zeileEq : place.zeile = row := congrArg KostenRestOrt.zeile placeEq
  have how : owner.map Subtype.val = name.map Subtype.val := by
    rw [← nameEq]
    exact hnamePlace
  have rowWert : row.wert counts = current := by
    rw [← zeileEq]
    exact placeWert
  refine ⟨next.wert counts, ?_, ?_⟩
  · unfold kostenRestAmOrt
    rw [profile]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.join_some]
    rw [hnext]
    simp only [Option.some.injEq]
    rw [if_pos how]
  · rw [← rowWert]
    exact drop

end Gabbro.Core.Beobachtung
