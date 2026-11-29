module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestSchritt

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Ast.Semantik
open Katalog Maschine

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

/-- Debit a real test tick from the rows at the depth of its active frame.
    A false condition clears its counter, a true condition spends one pass,
    and a failed operand or machine refusal ends the frame. -/
theorem kostenRestSchleifenTest_imTakt
    {P : Plattform} {u : UnitMitSchranken} {ρ : Lauf (einheitMitSchranken P u)}
    {t skip : Nat} {c : Kontext} {s after : Zustand} {b : Befehl}
    (tick : KostenEigentakt ρ t c s after b)
    (test : (∃ src handler, b = .whileTest src skip handler) ∨
      ∃ handler, b = .forTest skip handler)
    (aligned : let r := s.lokal c
      ∀ depth current,
        kostenRestAmOrt u.baum depth r.pc r.funktion r.zaehler = some current →
        ∃ (testRow bodyRow exitRow : KostenRestZeile) (cycle : Nat) (outer : List (Nat × Nat)),
          testRow.paesse = (r.pc, cycle) :: outer ∧
          bodyRow.paesse = testRow.paesse ∧ bodyRow.fest + 1 ≤ testRow.fest + cycle ∧
          exitRow.paesse = outer ∧ exitRow.fest + 1 ≤ testRow.fest ∧
          testRow.wert r.zaehler = current ∧
          (∀ counts, kostenRestAmOrt u.baum depth (r.pc + 1) r.funktion counts =
            some (bodyRow.wert counts)) ∧
          (∀ counts, kostenRestAmOrt u.baum depth (r.pc + skip) r.funktion counts =
            some (exitRow.wert counts))) :
    KostenRestAbnahme u.baum c s after := by
  let r := s.lokal c
  apply tick.restAbnahme_ausUebertrag (next := b.auswerten r)
  · rcases test with ⟨src, handler, rfl⟩ | ⟨handler, rfl⟩ <;> intro _ <;> rfl
  intro active rest budget
  obtain ⟨depth, saved, current, stack, here, _⟩ := (rahmenRestbudget_aktiv_iff active).mp budget
  obtain ⟨testRow, bodyRow, exitRow, cycle, outer, shape, enterShape, enterTicks,
    exitShape, exitTicks, evaluated, atBody, atExit⟩ := aligned depth current here
  have before : kostenRestAmOrt u.baum depth r.pc r.funktion r.zaehler =
      some (testRow.wert r.zaehler) := here.trans (congrArg some evaluated.symm)
  have pays := fun takePass handler =>
    kostenRestTest_pass active stack testRow bodyRow exitRow cycle skip outer shape enterShape
      enterTicks exitShape exitTicks before atBody atExit takePass handler budget
  have stops (reason : Abschluss) :
      ∃ next, rahmenRestbudget u.baum (r.halt reason) = some next ∧ next + 1 ≤ rest :=
    rahmenRestbudget_lokalerSchritt active budget (fun live => by cases live.1)
  rcases test with ⟨src, handler, rfl⟩ | ⟨handler, rfl⟩
  · cases checked : (r.temp src).bind alsBoolean with
    | none =>
      simpa only [Befehl.auswerten, checked] using stops .ungueltigerWert
    | some cond =>
      simpa only [Befehl.auswerten, checked] using pays cond (some handler)
  · cases readIndex : r.lokale.head?.join.bind alsGanzzahl with
    | none =>
      simpa only [Befehl.auswerten, Id.run, Id.run_pure, pure, readIndex] using stops .ungueltigerWert
    | some index =>
      cases readUpper : r.obergrenzen r.pc with
      | none =>
        simpa only [Befehl.auswerten, Id.run, Id.run_pure, pure, readIndex, readUpper] using stops .ungueltigerWert
      | some upper =>
        simpa only [Befehl.auswerten, Id.run, Id.run_pure, pure, readIndex, readUpper] using
          pays (decide (index.zahl.wert < upper.zahl.wert)) handler

end Gabbro.Core.Beobachtung
