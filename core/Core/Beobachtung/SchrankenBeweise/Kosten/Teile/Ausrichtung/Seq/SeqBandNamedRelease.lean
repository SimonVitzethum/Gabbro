module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandNamed

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A named band of the whole program supplies the one-tick release at any
    aligned sequential instruction that has a successor in the code. -/
theorem seqBandNamed_release {u : Ast.Unit} {depth pc : Nat} {name : Option Identifier}
    {counts : Nat → Option Nat} {current : Nat} {b : Befehl}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows)
    (band : SeqBandNamed (programm u).code rows)
    (here : kostenRestAmOrt u depth pc name counts = some current)
    (head : (programm u).code[pc]? = some b) (seq : sequentialArt b)
    (pcBound : pc + 1 < (programm u).code.length) :
    ∃ next, kostenRestAmOrt u depth (pc + 1) name counts = some next ∧ next + 1 ≤ current := by
  have atPlace : ∃ place, rows[pc]? = some (some place) ∧
      place.name.map Subtype.val = name.map Subtype.val := by
    unfold kostenRestAmOrt at here
    rw [profile] at here
    simp only [Option.bind_eq_bind, Option.bind_some] at here
    cases hrow : rows[pc]? with
    | none =>
        simp only [hrow, Option.join_none, Option.bind_none] at here
        cases here
    | some slot =>
        cases slot with
        | none =>
            simp only [hrow, Option.join_none, Option.bind_none] at here
            cases here
        | some place =>
            rw [hrow] at here
            simp only [Option.join_some, Option.bind_some] at here
            by_cases eqn : place.name.map Subtype.val = name.map Subtype.val
            · simp only [if_pos eqn, Option.some.injEq] at here
              exact ⟨place, rfl, eqn⟩
            · simp only [if_neg eqn] at here
              cases here
  obtain ⟨place, atHere, nameEq⟩ := atPlace
  obtain ⟨p', atNext, sprung⟩ := band.2 pc b counts pcBound head seq place atHere
  have valueEq : place.zeile.wert counts = current := by
    unfold kostenRestAmOrt at here
    rw [profile] at here
    simp only [Option.bind_eq_bind, Option.bind_some] at here
    rw [atHere] at here
    simp only [Option.join_some, Option.bind_some] at here
    rw [if_pos nameEq, Option.some.injEq] at here
    exact here
  refine ⟨p'.zeile.wert counts, ?_, ?_⟩
  · unfold kostenRestAmOrt
    rw [profile]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.join_some]
    rw [atNext]
    simp only [Option.join_some, Option.bind_some]
    rw [sprung.1, nameEq]
    rw [if_pos rfl]
  · rw [← valueEq]
    exact sprung.2

end Gabbro.Core.Beobachtung
