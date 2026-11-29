module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestortPositiv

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

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A loaded forward tick exposes the acting frame's depth, saved part and
    current row. The profile slot at the source is aligned with the frame's
    own function and carries at least one tick. -/
theorem sprungTakt_budgetzerlegung {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {c : Kontext} {s after : Zustand}
    {b : Befehl} {spurv : SchrittSpur Zelle Int} {rest : Nat}
    (tick : KostenEigentakt ρ t c s after b)
    (seen : ρ.zeit.spur t = some (.kontext c (), spurv))
    (budget : zustandRestbudget u.baum c s = some rest) :
    (s.lokal c).Aktiv ∧
    ∃ depth saved row rows place,
      gespeichertesRestbudget u.baum (s.lokal c).fortsetzungen = some (depth, saved) ∧
      kostenRestAmOrt u.baum depth (s.lokal c).pc (s.lokal c).funktion
        (s.lokal c).zaehler = some row ∧
      unitRestProfil u.baum depth = some rows ∧
      rows[(s.lokal c).pc]? = some (some place) ∧
      place.name.map Subtype.val = (s.lokal c).funktion.map Subtype.val ∧
      place.zeile.wert (s.lokal c).zaehler = row ∧
      rest = saved + row ∧ 1 ≤ row := by
  obtain ⟨_, namedB, _, _, _, head, active, _, _⟩ := kostenKopf_imTakt tick.erster seen
  have sameB : namedB = b := Option.some.inj (head.symm.trans tick.kopf)
  subst b
  obtain ⟨depth, saved, row, hstack, here, restEq⟩ :=
    zustandRestbudget_aktiv active budget
  obtain ⟨rows, place, profile, slot, owner, value⟩ := kostenRestAmOrt_zeilenform here
  have positive := kostenRestAmOrt_ge_eins here
  exact ⟨active, depth, saved, row, rows, place, hstack, here, profile, slot, owner, value,
    restEq, positive⟩

end Gabbro.Core.Beobachtung
