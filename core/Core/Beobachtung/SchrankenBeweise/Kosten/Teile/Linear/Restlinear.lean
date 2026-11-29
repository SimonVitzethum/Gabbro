module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Linear.RestlinearRahmen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The row supply a linear tick needs. The spent budget is a saved part plus
    one live row. The successor either stops, or keeps the saved part and the
    counters while its row releases at least one tick. -/
def linearZeilenPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (c : Kontext) (s after : Zustand)
    (b : Befehl) (t : Nat) (ρ : Lauf (einheitMitSchranken P u)),
    KostenEigentakt ρ t c s after b → kostenTaktart b = .linear →
    ∃ (saved : Nat) (row : KostenRestZeile) (nextRow : KostenRestZeile)
      (counts : Nat → Option Nat),
      zustandRestbudget u.baum c s = some (saved + row.wert counts) ∧
      1 ≤ row.wert counts ∧
      (zustandRestbudget u.baum c after = some 0 ∨
        (zustandRestbudget u.baum c after = some (saved + nextRow.wert counts) ∧
         nextRow.fest + 1 ≤ row.fest ∧ nextRow.paesse = row.paesse))

/-- The linear tick obligation follows once the profile supplies these rows. -/
theorem kostenRestLinear_ausZeilen (zeilen : linearZeilenPflicht) :
    KostenRestLinearAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨saved, row, nextRow, counts, budgetVor, rowPos, outcome⟩ :=
    zeilen P u c s after b t ρ tick art
  have restEq : rest = saved + row.wert counts :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halted | live
  · refine ⟨0, halted, ?_⟩
    rw [restEq]
    omega
  · obtain ⟨budgetNach, fest, paesse⟩ := live
    refine ⟨saved + nextRow.wert counts, budgetNach, ?_⟩
    rw [restEq]
    unfold KostenRestZeile.wert
    rw [← paesse]
    omega

end Gabbro.Core.Beobachtung
