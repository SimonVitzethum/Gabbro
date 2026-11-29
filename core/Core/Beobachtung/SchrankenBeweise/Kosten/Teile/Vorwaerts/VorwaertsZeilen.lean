module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The profile supply needed at a forward edge: the acting frame's row has at
    least one reserved tick, and the reached row either does not exist after a
    halt or charges one tick less on the same saved continuation budget. -/
def vorwaertsZeilenPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (c : Kontext) (s after : Zustand)
    (b : Befehl) (t : Nat) (ρ : Lauf (einheitMitSchranken P u)),
    KostenEigentakt ρ t c s after b → kostenTaktart b = .vorwaertskante →
    ∃ (saved : Nat) (row next : KostenRestZeile) (counts : Nat → Option Nat),
      zustandRestbudget u.baum c s = some (saved + row.wert counts) ∧
      1 ≤ row.fest ∧
      ((zustandRestbudget u.baum c after = some 0) ∨
        (zustandRestbudget u.baum c after = some (saved + next.wert counts) ∧
          next.wert counts + 1 ≤ row.wert counts))

/-- The forward-edge tick obligation follows from the static row supply by
    row arithmetic; no semantic information beyond the two cuts is needed. -/
theorem kostenRestVorwaertskante_ausZeilen (zeilen : vorwaertsZeilenPflicht) :
    KostenRestVorwaertskanteAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨saved, row, next, counts, budgetVor, hfest, outcome⟩ :=
    zeilen P u c s after b t ρ tick art
  have restEq : rest = saved + row.wert counts :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halt | moved
  · refine ⟨0, halt, ?_⟩
    rw [restEq]
    unfold KostenRestZeile.wert
    omega
  · obtain ⟨budgetNach, bound⟩ := moved
    refine ⟨saved + next.wert counts, budgetNach, ?_⟩
    rw [restEq]
    omega

end Gabbro.Core.Beobachtung
