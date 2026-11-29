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

/-- A successful direct call saves the caller at its successor position with the
    caller's measure, and enters the callee at its declared address with no
    measure installed. -/
theorem ruf_gespeicherteFelder (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (success : (r.ruf name args bind).funktion = some name) :
    (r.ruf name args bind).fortsetzungen =
        ⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen,
          r.funktion, r.mass, bind⟩ :: r.fortsetzungen ∧
      (r.ruf name args bind).mass = none ∧
      ∃ callee, Funktion.finde r.funktionen name = some callee ∧
        (r.ruf name args bind).pc = callee.adresse ∧
        (callee.misstAbstieg = false →
          ¬ (r.ruf name args bind).fortsetzungen.any
            (fun k => (k.funktion.map Subtype.val) == some name.val)) := by
  unfold Rahmen.ruf at success ⊢
  cases found : Funktion.finde r.funktionen name with
  | none =>
    simp only [found, Id.run, Rahmen.halt] at success ⊢
    rw [success]
    simp only [Rahmen.halt, reduceCtorEq]
  | some callee =>
    simp only [found, Id.run]
    cases arguments : r.rufArgumente 0 args callee.parameter with
    | none =>
      simp only [arguments, Option.bind_eq_bind, Option.bind_none, Rahmen.halt] at success ⊢
      rw [success]
      simp only [Rahmen.halt, reduceCtorEq]
    | some values =>
      simp only [arguments, Option.bind_eq_bind, Option.bind_some]
      cases bindResult : bind with
      | none =>
        simp only [bindResult] at success ⊢
        split at success
        · rename_i consider
          simp only [consider, Bool.not_eq_true] at success ⊢
          split at success
          · rename_i recursion
            have halted : (r.ruf name args bind).funktion = r.funktion := by rfl
            simp only [Rahmen.halt, recursion, Bool.false_eq_true, if_true] at success
            simp only [Rahmen.halt, recursion, Bool.false_eq_true, if_true] at halted
            rw [success] at halted
            simp only [Rahmen.halt] at halted
            exact False.elim (by cases halted <;> simp at *)
          · simp only [if_false, reduceCtorEq] at success ⊢
            exact ⟨rfl, rfl, ⟨callee, found, rfl, ?_⟩⟩
      | some target =>
        cases result : callee.result with
        | none =>
          simp only [bindResult, result, Option.bind_eq_bind, Option.bind_none, Rahmen.halt] at success ⊢
          rw [success]
          simp only [Rahmen.halt, reduceCtorEq]
        | some source =>
          by_cases fits : tyFits source target
          · simp only [bindResult, result, fits, Bool.false_eq_true, if_false] at success ⊢
            split at success
            · rename_i recursion
              simp only [recursion, Bool.not_eq_true] at success ⊢
              split at success
              · exact False.elim (by simpa only [Rahmen.halt, reduceCtorEq] using success)
              · simp only [if_false, reduceCtorEq] at success ⊢
                exact ⟨rfl, rfl, ⟨callee, found, rfl, ?_⟩⟩
          · simp only [bindResult, result, fits, Bool.false_eq_true, if_true, Rahmen.halt] at success ⊢
            rw [success]
            simp only [Rahmen.halt, reduceCtorEq]

end Gabbro.Core.Beobachtung
