/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/MassLageTransfer.lean
  Subject:   Local transport lemmas for the mass-placement invariant at the
             measure check, a direct call and a return.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassLageRegion

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A successful measure check installs a measure and lands in the body of the
    kernel that owns the check. -/
theorem setzeMass_imRumpf {u : Ast.Unit} {r next : Rahmen} {slot : Nat} {name : Identifier}
    (head : (programm u).code[r.pc]? = some (.pruefeMass slot))
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (named : r.funktion = some name)
    (active : (r.setzeMass slot).Aktiv) (nextEq : next = r.setzeMass slot) :
    ∃ (kern : FunktionsKern) (m : Measure kern.koerper.1),
      kern.mass = some m ∧ next.mass.isSome ∧ next.funktion = some name ∧
      MassImRumpf u kern m next.pc := by
  have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
  obtain ⟨codeName, codeKern, m, found, declared, body⟩ :=
    pruefeMass_nachfolger_imRumpf (u := u) head nodup
  obtain ⟨stackEq, pcEq, funEq, countEq⟩ :=
    Rahmen.setzeMass_aktivFelder (r := r) (slot := slot) active
  subst next
  have installed : (r.setzeMass slot).mass.isSome := by
    rw [Rahmen.setzeMass, Id.run]
    cases named' : r.funktion with
    | none => rw [named'] at named; cases named
    | some owner =>
      cases read : r.zahl slot with
      | none => simp only [Rahmen.setzeMass, Id.run, named', read, Rahmen.Aktiv, Rahmen.halt, pureRahmen, reduceCtorEq] at active; exact False.elim active.1
      | some value =>
        by_cases negative : value.zahl.wert < 0
        · simp only [Rahmen.setzeMass, Id.run, named', read, if_pos negative, Rahmen.Aktiv, Rahmen.halt, pureRahmen, reduceCtorEq] at active
          exact False.elim active.1
        · cases previous : r.fortsetzungen.find?
              (fun k => (k.funktion.map Subtype.val) == some owner.val) with
          | none =>
            simp only [named', read, if_neg negative, previous, pureRahmen, Option.isSome_some]
          | some saved =>
            cases measure : saved.mass with
            | none =>
              simp only [Rahmen.setzeMass, Id.run, named', read, if_neg negative, previous, measure, Rahmen.Aktiv,
                Rahmen.halt, pureRahmen, reduceCtorEq] at active
              exact False.elim active.1
            | some old =>
              by_cases excessive : old ≤ value.zahl.wert.toNat
              · simp only [Rahmen.setzeMass, Id.run, named', read, if_neg negative, previous, measure, if_pos excessive,
                  Rahmen.Aktiv, Rahmen.halt, pureRahmen, reduceCtorEq] at active
                exact False.elim active.1
              · simp only [named', read, if_neg negative, previous, measure, if_neg excessive,
                  pureRahmen, Option.isSome_some]
  refine ⟨codeKern, m, declared, installed, ?_, ?_⟩
  · rw [funEq, named]
  · rw [pcEq]
    exact body

end Gabbro.Core.Beobachtung
