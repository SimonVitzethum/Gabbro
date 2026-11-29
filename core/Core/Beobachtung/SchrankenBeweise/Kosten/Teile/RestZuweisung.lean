module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestZeilenFolge

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The remaining profile supply for a sequential assignment: the unit profile
    owns a row at the acting frame's counter, and the successor row is either
    absent after a halt or charges one tick less with the same loop passes. -/
def zuweisungZeilenPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (c : Kontext) (s after : Zustand)
    (b : Befehl) (t : Nat) (ρ : Lauf (einheitMitSchranken P u)),
    KostenEigentakt ρ t c s after b → kostenTaktart b = .zuweisung →
    ∃ (saved : Nat) (paesse : List (Nat × Nat)) (row next : KostenRestZeile)
      (counts : Nat → Option Nat),
      ((∃ src idx ty, b = .zuweisen src idx ty) ∨
        ∃ src idx name labels types fin, b = .setzeRecordFeld src idx name labels types fin) ∧
      zustandRestbudget u.baum c s = some (saved + row.wert counts) ∧
      1 ≤ row.fest ∧ row.paesse = paesse ∧
      ((zustandRestbudget u.baum c after = some 0) ∨
        (zustandRestbudget u.baum c after = some (saved + next.wert counts) ∧
          next.paesse = paesse ∧ next.fest + 1 ≤ row.fest))

/-- The assignment tick obligation follows from the profile row supply by row
    arithmetic: the loop-pass sum is the same on both rows. -/
theorem kostenRestZuweisung_ausZeilen (zeilen : zuweisungZeilenPflicht) :
    KostenRestZuweisungAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨saved, paesse, row, next, counts, form, budgetVor, hfest, hpa, outcome⟩ :=
    zeilen P u c s after b t ρ tick art
  have restEq : rest = saved + row.wert counts :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halt | moved
  · refine ⟨0, halt, ?_⟩
    rw [restEq]
    unfold KostenRestZeile.wert
    omega
  · obtain ⟨budgetNach, hnpa, hnfest⟩ := moved
    refine ⟨saved + next.wert counts, budgetNach, ?_⟩
    rw [restEq]
    unfold KostenRestZeile.wert
    rw [hpa, hnpa]
    omega

end Gabbro.Core.Beobachtung
