module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The remaining profile step: at a loop test the unit profile supplies one
    row owning the pass, and the reached successor row is charged to it. Once
    these rows are known, the tick obligation follows from the row arithmetic. -/
def schleifenTestZeilenPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (c : Kontext) (s after : Zustand)
    (b : Befehl) (t : Nat) (ρ : Lauf (einheitMitSchranken P u)),
    KostenEigentakt ρ t c s after b → kostenTaktart b = .schleifenTest →
    ∃ (pc skip cycle n saved : Nat) (tailP : List (Nat × Nat))
      (atTest bodyRow exitRow : KostenRestZeile)
      (counts counts' : Nat → Option Nat),
      ((∃ src handler, b = .whileTest src skip handler) ∨
        ∃ handler, b = .forTest skip handler) ∧
      zustandRestbudget u.baum c s = some (saved + atTest.wert counts) ∧
      atTest.paesse = (pc, cycle) :: tailP ∧ 2 ≤ cycle ∧ 1 ≤ atTest.fest ∧
      counts pc = some (n + 1) ∧
      ((zustandRestbudget u.baum c after = some 0) ∨
        (zustandRestbudget u.baum c after = some (saved + exitRow.wert counts') ∧
          exitRow.paesse = tailP ∧ exitRow.fest + 1 ≤ atTest.fest ∧
          (∀ q, (counts' q).getD 0 ≤ (counts q).getD 0)) ∨
        (zustandRestbudget u.baum c after = some (saved + bodyRow.wert counts') ∧
          bodyRow.paesse = atTest.paesse ∧ bodyRow.fest + 1 ≤ atTest.fest + cycle ∧
          counts' pc = some n ∧
          (∀ q, (counts' q).getD 0 ≤ (counts q).getD 0)))

/-- The loop-test tick obligation follows from the profile-row supply and the
    arithmetic of one consumed pass. -/
theorem kostenRestSchleifenTest_ausZeilen (zeilen : schleifenTestZeilenPflicht) :
    KostenRestSchleifenTestAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨pc, skip, cycle, n, saved, tailP, atTest, bodyRow, exitRow, counts, counts',
    _, budgetVor, hpa, hcycle, hfest, readVor, outcome⟩ :=
    zeilen P u c s after b t ρ tick art
  have restEq : rest = saved + atTest.wert counts :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halt | exited | entered
  · refine ⟨0, halt, ?_⟩
    rw [restEq]
    have wertPos : 1 ≤ atTest.wert counts := by
      unfold KostenRestZeile.wert
      omega
    omega
  · obtain ⟨budgetNach, hepa, hefest, hle⟩ := exited
    refine ⟨saved + exitRow.wert counts', budgetNach, ?_⟩
    rw [restEq]
    have step := kostenRestZeile_testAusgang atTest exitRow counts counts' pc cycle n
      tailP hpa hepa hefest readVor hle
    omega
  · obtain ⟨budgetNach, hbpa, hbfest, readNach, hle⟩ := entered
    refine ⟨saved + bodyRow.wert counts', budgetNach, ?_⟩
    rw [restEq]
    have step := kostenRestZeile_testSchritt atTest bodyRow counts counts' pc cycle n
      tailP hpa hbpa hbfest readVor readNach hle
    omega

end Gabbro.Core.Beobachtung
