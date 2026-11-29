module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A defined lookup exposes the aligned profile slot and its owner. -/
theorem kostenRestAmOrt_zeilenform {u : Ast.Unit} {depth pc : Nat}
    {name : Option Identifier} {counts : Nat → Option Nat} {v : Nat}
    (value : kostenRestAmOrt u depth pc name counts = some v) :
    ∃ rows place, unitRestProfil u depth = some rows ∧ rows[pc]? = some (some place) ∧
      place.name.map Subtype.val = name.map Subtype.val ∧ place.zeile.wert counts = v := by
  unfold kostenRestAmOrt at value
  cases profile : unitRestProfil u depth with
  | none => simp only [profile, Option.bind_eq_bind, Option.bind_none] at value; cases value
  | some rows =>
      simp only [profile, Option.bind_eq_bind, Option.bind_some] at value
      cases slot : rows[pc]? with
      | none => simp only [slot, Option.bind_eq_bind, Option.bind_none] at value; cases value
      | some place =>
          simp only [slot, Option.bind_eq_bind, Option.bind_some] at value
          cases place with
          | none => cases value
          | some place =>
              simp only [Option.join_some, Option.bind_eq_bind, Option.bind_some] at value
              split at value
              · rename_i agrees
                refine ⟨rows, place, rfl, slot, agrees, ?_⟩
                exact Option.some.inj value
              · cases value

/-- An active frame with a defined budget exposes the saved part, the depth,
    the current row and its value. -/
theorem zustandRestbudget_aktiv {u : Ast.Unit} {c : Kontext} {s : Zustand} {rest : Nat}
    (active : (s.lokal c).Aktiv) (budget : zustandRestbudget u c s = some rest) :
    ∃ depth saved current,
      gespeichertesRestbudget u (s.lokal c).fortsetzungen = some (depth, saved) ∧
      kostenRestAmOrt u depth (s.lokal c).pc (s.lokal c).funktion (s.lokal c).zaehler =
        some current ∧ rest = saved + current := by
  unfold zustandRestbudget rahmenRestbudget at budget
  rw [Rahmen.Aktiv] at active
  rcases active with ⟨stopped, returned⟩
  have notStopped : ((s.lokal c).stopp.isSome || (s.lokal c).rueckgabe.isSome) = false := by
    rw [stopped, returned]
    rfl
  rw [notStopped] at budget
  simp only [Bool.false_eq_true, if_false] at budget
  change (gespeichertesRestbudget u (s.lokal c).fortsetzungen).bind
      (fun pair => (kostenRestAmOrt u pair.1 (s.lokal c).pc (s.lokal c).funktion
        (s.lokal c).zaehler).bind (fun current => some (pair.2 + current))) = some rest at budget
  rw [Option.bind_eq_some_iff] at budget
  obtain ⟨⟨depth, saved⟩, hstack, budget⟩ := budget
  rw [Option.bind_eq_some_iff] at budget
  obtain ⟨current, hhere, budget⟩ := budget
  simp only [Option.some.injEq] at budget
  exact ⟨depth, saved, current, hstack, hhere, budget.symm⟩

end Gabbro.Core.Beobachtung
