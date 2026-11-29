module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenStartZeilen

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Ast.Semantik

/-- A new loop counter is fresh for the enclosing pass list. Updating it can
    therefore consume a static pass reservation without increasing an outer
    loop's contribution. -/
theorem kostenRestZeile_startSchritt (base : KostenRestZeile)
    (counts : Nat → Option Nat) (test cond body cleanup passes n : Nat)
    (fresh : ∀ p ∈ base.paesse, p.1 ≠ test) (bounded : n ≤ passes) :
    let cycle := body + 1 + cond + 1
    let entry : KostenRestZeile := ⟨1 + cleanup + base.fest + cond, (test, cycle) :: base.paesse⟩
    entry.wert (Function.update counts test (some n)) + 1 ≤
      (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts := by
  let cycle := body + 1 + cond + 1
  let entry : KostenRestZeile := ⟨1 + cleanup + base.fest + cond, (test, cycle) :: base.paesse⟩
  let updated := Function.update counts test (some n)
  change entry.wert updated + 1 ≤
    (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts
  have outer :
      (base.paesse.map fun (pc, cost) => (updated pc).getD 0 * cost) =
      (base.paesse.map fun (pc, cost) => (counts pc).getD 0 * cost) := by
    apply List.map_congr_left
    intro pair member
    rcases pair with ⟨pc, cost⟩
    dsimp only [updated]
    rw [Function.update_of_ne (fresh _ member)]
  have passesPay := Nat.mul_le_mul_right cycle bounded
  have read : updated test = some n := Function.update_self test (some n) counts
  rw [kostenRestZeile_wert_zahle]
  simp only [KostenRestZeile.wert, entry, List.map_cons, List.sum_cons, read, Option.getD_some]
  rw [outer]
  unfold schleifenTestRest
  dsimp only [cycle] at *
  omega

/-- The counted setup installs only the fresh counter, preserving the
    continuation budget. The current row pays for the first active row at the
    same call depth. -/
theorem kostenRestStart_installiert {u : Ast.Unit} {r after : Rahmen} {rest depth saved : Nat}
    (active : r.Aktiv)
    (stack : gespeichertesRestbudget u r.fortsetzungen = some (depth, saved))
    (base : KostenRestZeile) (test cond body cleanup passes n : Nat)
    (fresh : ∀ p ∈ base.paesse, p.1 ≠ test) (bounded : n ≤ passes)
    (before : kostenRestAmOrt u depth r.pc r.funktion r.zaehler =
      some ((base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert r.zaehler))
    (sameStack : after.fortsetzungen = r.fortsetzungen)
    (sameName : after.funktion = r.funktion) (nextPC : after.pc = r.pc + 1)
    (counts : after.zaehler = Function.update r.zaehler test (some n))
    (atNext : ∀ z, kostenRestAmOrt u depth (r.pc + 1) r.funktion z =
      some ((⟨1 + cleanup + base.fest + cond,
        (test, body + 1 + cond + 1) :: base.paesse⟩ : KostenRestZeile).wert z))
    (budget : rahmenRestbudget u r = some rest) :
    ∃ next, rahmenRestbudget u after = some next ∧ next + 1 ≤ rest := by
  apply rahmenRestbudget_lokalerSchritt active budget
  intro _
  refine ⟨sameStack, ?_⟩
  intro d saved' current actual here
  obtain rfl : depth = d := congrArg Prod.fst (Option.some.inj (stack.symm.trans actual))
  have currentEq := Option.some.inj (before.symm.trans here)
  rw [← currentEq, nextPC, sameName, counts]
  exact ⟨_, atNext _, kostenRestZeile_startSchritt base r.zaehler test cond body cleanup passes n
    fresh bounded⟩

/-- A range whose bounds are empty skips the whole loop without changing
    any counter. The reachable continuation may use less than the reserved tail. -/
theorem kostenRestZeile_startLeer (base next : KostenRestZeile)
    (counts : Nat → Option Nat) (cond cleanup body passes : Nat)
    (samePasses : next.paesse = base.paesse) (bounded : next.fest ≤ base.fest) :
    next.wert counts + 1 ≤
      (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts := by
  rw [kostenRestZeile_wert_zahle]
  simp only [KostenRestZeile.wert, samePasses]
  omega

end Gabbro.Core.Beobachtung
