module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestSchritt

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Ast.Semantik

private theorem pass_update_le {counts : Nat → Option Nat} {pc : Nat} {value : Option Nat}
    (atTest : value.getD 0 ≤ (counts pc).getD 0) :
    ∀ q, (Function.update counts pc value q).getD 0 ≤ (counts q).getD 0 := by
  intro q
  by_cases same : q = pc
  · subst q
    simpa only [Function.update_self] using atTest
  · rw [Function.update_of_ne same]

/-- The runtime pass transfer spends one actual residual tick. The caller
    supplies the aligned position lookups for the continuation and body
    at the depth exposed by the pre-state stack. -/
theorem kostenRestTest_pass {u : Ast.Unit} {r : Rahmen} {rest depth saved : Nat}
    (active : r.Aktiv)
    (stack : gespeichertesRestbudget u r.fortsetzungen = some (depth, saved))
    (testRow bodyRow exitRow : KostenRestZeile)
    (cycle skip : Nat) (outer : List (Nat × Nat))
    (shape : testRow.paesse = (r.pc, cycle) :: outer)
    (entryShape : bodyRow.paesse = testRow.paesse)
    (entryTicks : bodyRow.fest + 1 ≤ testRow.fest + cycle)
    (exitShape : exitRow.paesse = outer) (exitTicks : exitRow.fest + 1 ≤ testRow.fest)
    (before : kostenRestAmOrt u depth r.pc r.funktion r.zaehler =
      some (testRow.wert r.zaehler))
    (atBody : ∀ counts, kostenRestAmOrt u depth (r.pc + 1) r.funktion counts =
      some (bodyRow.wert counts))
    (atExit : ∀ counts, kostenRestAmOrt u depth (r.pc + skip) r.funktion counts =
      some (exitRow.wert counts))
    (takePass : Bool) (handler : Option Identifier)
    (budget : rahmenRestbudget u r = some rest) :
    ∃ next, rahmenRestbudget u (r.pass takePass skip handler) = some next ∧ next + 1 ≤ rest := by
  apply rahmenRestbudget_lokalerSchritt active budget
  intro running
  cases takePass with
  | false =>
    refine ⟨rfl, ?_⟩
    intro d saved' current actual atCurrent
    obtain rfl : depth = d := congrArg Prod.fst (Option.some.inj (stack.symm.trans actual))
    obtain rfl : testRow.wert r.zaehler = current := Option.some.inj (before.symm.trans atCurrent)
    let counts := Function.update r.zaehler r.pc none
    exact ⟨_, atExit counts, kostenRestZeile_testAusgang testRow exitRow r.zaehler counts
      r.pc cycle outer shape exitShape exitTicks (pass_update_le (Nat.zero_le _))⟩
  | true =>
    cases count : r.zaehler r.pc with
    | none =>
      have stopped : (r.pass true skip handler).stopp = some (.ueberlauf handler) := by
        simp only [Rahmen.pass, Bool.not_true, Bool.false_eq_true, if_false, count, Rahmen.halt]
      cases stopped.symm.trans running.1
    | some n =>
      cases n with
      | zero =>
        have stopped : (r.pass true skip handler).stopp = some (.ueberlauf handler) := by
          simp only [Rahmen.pass, Bool.not_true, Bool.false_eq_true, if_false, count, Rahmen.halt]
        cases stopped.symm.trans running.1
      | succ n =>
        have next : r.pass true skip handler =
            { r with pc := r.pc + 1, zaehler := Function.update r.zaehler r.pc (some n) } := by
          simp only [Rahmen.pass, Bool.not_true, Bool.false_eq_true, if_false, count]
        rw [next]
        refine ⟨rfl, ?_⟩
        intro d saved' current actual atCurrent
        obtain rfl : depth = d := congrArg Prod.fst (Option.some.inj (stack.symm.trans actual))
        obtain rfl : testRow.wert r.zaehler = current := Option.some.inj (before.symm.trans atCurrent)
        let counts := Function.update r.zaehler r.pc (some n)
        have mono : ∀ q, (counts q).getD 0 ≤ (r.zaehler q).getD 0 := by
          apply pass_update_le
          simp only [count, Option.getD_some]
          exact Nat.le_succ n
        exact ⟨_, atBody counts, kostenRestZeile_testSchritt testRow bodyRow r.zaehler counts
          r.pc cycle n outer shape entryShape entryTicks count (Function.update_self ..) mono⟩

end Gabbro.Core.Beobachtung
