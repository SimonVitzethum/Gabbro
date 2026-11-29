module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopBau

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A single setup instruction supplies the start side at its own address. -/
private theorem supply_start_single {name : Option Identifier} {start src dist : Nat}
    {base : KostenRestZeile} {test cond body cleanup passes : Nat}
    {successor : KostenRestZeile} {suffix : List (Option KostenRestOrt)}
    (addr : test = start + dist)
    (fresh : ∀ p ∈ base.paesse, p.1 ≠ test)
    (shape : successor =
      ⟨1 + cleanup + base.fest + cond, (test, body + 1 + cond + 1) :: base.paesse⟩)
    (atSuccessor : ([some ⟨name, base.zahle (cond + schleifenTestRest cond body cleanup passes)⟩] ++ suffix)[1]? =
      some (some ⟨name, successor⟩)) :
    LoopSupplyOrtBasis start [.setzePasszahl src dist]
      [some ⟨name, base.zahle (cond + schleifenTestRest cond body cleanup passes)⟩] suffix := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    intro i inst lookup iart place here
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst inst
        simp only [kostenTaktart] at iart
        cases iart
    | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup
  refine ⟨rfl, ?_⟩
  intro i b lookup art place here
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup here
      subst b
      cases here
      refine ⟨base, test, cond, body, cleanup, passes, rfl, fresh, ?_, ?_, ?_⟩
      · intro src' distance' eq
        cases eq
        omega
      · simpa only [Nat.zero_add, shape] using atSuccessor
      · intro lower upper index skip shadow missing eq
        cases eq
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup

/-- A single test instruction supplies the test side at its own address. -/
private theorem supply_test_single {name : Option Identifier} {start : Nat}
    {b : Befehl} {testRow bodyRow exitRow : KostenRestZeile} {cycle : Nat}
    {outer : List (Nat × Nat)} {suffix : List (Option KostenRestOrt)}
    (art : kostenTaktart b = .schleifenTest)
    (shape : testRow.paesse = (start, cycle) :: outer)
    (bodyShape : bodyRow.paesse = testRow.paesse)
    (bodyTicks : bodyRow.fest + 1 ≤ testRow.fest + cycle)
    (exitShape : exitRow.paesse = outer)
    (exitTicks : exitRow.fest + 1 ≤ testRow.fest)
    (atBody : ([some ⟨name, testRow⟩] ++ suffix)[1]? = some (some ⟨name, bodyRow⟩))
    (atExit : ([some ⟨name, testRow⟩] ++ suffix)[kostenTestWeite b]? =
      some (some ⟨name, exitRow⟩)) :
    LoopSupplyOrtBasis start [b] [some ⟨name, testRow⟩] suffix := by
  rcases (kostenTaktart_schleifenTest_iff b).mp art with
    ⟨src, skip, handler, rfl⟩ | ⟨skip, handler, rfl⟩
  · unfold LoopSupplyOrtBasis
    refine ⟨?_, ?_⟩
    · refine ⟨rfl, ?_⟩
      intro i inst lookup iart place here
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup here
          subst inst
          cases here
          exact ⟨bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks,
            exitShape, exitTicks, by simpa only [Nat.zero_add] using atBody,
            by simpa only [kostenTestWeite, Nat.zero_add] using atExit⟩
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup
    · refine ⟨rfl, ?_⟩
      intro i inst lookup iart place here
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
          subst inst
          simp only [kostenTaktart] at iart
          cases iart
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup
  · unfold LoopSupplyOrtBasis
    refine ⟨?_, ?_⟩
    · refine ⟨rfl, ?_⟩
      intro i inst lookup iart place here
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup here
          subst inst
          cases here
          exact ⟨bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks,
            exitShape, exitTicks, by simpa only [Nat.zero_add] using atBody,
            by simpa only [kostenTestWeite, Nat.zero_add] using atExit⟩
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup
    · refine ⟨rfl, ?_⟩
      intro i inst lookup iart place here
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
          subst inst
          simp only [kostenTaktart] at iart
          cases iart
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup

end Gabbro.Core.Beobachtung
