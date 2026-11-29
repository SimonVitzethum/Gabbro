/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/CallSitePastPrologue.lean
  Subject:   A direct call never lies in a measure prologue, and the entry
             address of a measured function lies in that function's prologue.
             These local layout facts are the pc part of the freshness
             invariant for saved continuations. No definition, model or pinned
             statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassLageRegion
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.Lage.MeasureFreeBodies
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.Lage.MeasuredHeader
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RufeHerkunft
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A direct-call instruction is never a measure check. -/
theorem rufeIstNichtPruefeMass (callee : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) (slot : Nat) :
    Befehl.rufe callee args bind ≠ Befehl.pruefeMass slot := by
  intro h
  cases h

private theorem measurePrologCode (m : Measure scope) :
    (measurePrologue (some m)).code = (expr 0 m.expression).code ++ [.pruefeMass 0] := by
  simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel, List.append_assoc]

/-- A reached direct call is not inside the measure prologue of the active
    measured function. -/
theorem rufNichtImProlog {u : Ast.Unit} {pc : Nat} {callee : Identifier}
    {args : List (Ty .value)} {bind : Option (Ty .value)}
    (head : (programm u).code[pc]? = some (Befehl.rufe callee args bind))
    {name : Identifier} {kern : FunktionsKern} {m : Measure kern.koerper.1}
    (found : findeKern u.2 name = some kern) (declared : kern.mass = some m) :
    ¬ MassImProlog u kern m pc := by
  intro prolog
  obtain ⟨pre, post, header, layout, lo, hi⟩ := prolog
  rw [measurePrologCode m] at layout hi
  simp only [List.length_append, List.length_singleton] at hi
  let exprLen := (expr 0 m.expression).code.length
  by_cases inExpr : pc < pre.length + 1 + exprLen
  · have exprAt : (expr 0 m.expression).code[pc - (pre ++ [header]).length]? =
        some (Befehl.rufe callee args bind) := by
      rw [layout] at head
      rw [List.getElem?_append_left (by
        simp only [List.length_append, List.length_singleton]
        omega)] at head
      rw [List.getElem?_append_right (by
        simp only [List.length_append, List.length_singleton]
        omega)] at head
      rw [List.getElem?_append_left (by
        dsimp only [exprLen] at inExpr ⊢
        simp only [List.length_append, List.length_singleton] at inExpr ⊢
        omega)] at head
      exact head
    have noCall := ausdruck_keinRufe 0 m.expression [] callee args bind
      (pc - (pre ++ [header]).length) exprAt
    rcases noCall with ⟨site, mem, _⟩
    cases mem
  · have pcEq : pc = pre.length + 1 + exprLen := by omega
    have checkAt : (programm u).code[pc]? = some (Befehl.pruefeMass 0) := by
      rw [pcEq, layout]
      rw [List.getElem?_append_left (by
        simp only [List.length_append, List.length_singleton]
        omega)]
      rw [List.getElem?_append_right (by
        simp only [List.length_append, List.length_singleton]
        omega)]
      have idx : pre.length + 1 + exprLen - (pre ++ [header]).length = exprLen := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [idx]
      rw [List.getElem?_append_right (Nat.le_refl _)]
      rw [Nat.sub_self]
      rfl
    rw [head] at checkAt
    exact rufeIstNichtPruefeMass callee args bind 0 (Option.some.inj checkAt)

/-- A measured kernel has an entry address in its own measure prologue. -/
theorem kernEintrittImProlog {u : Ast.Unit} {name : Identifier}
    {kern : FunktionsKern} {m : Measure kern.koerper.1}
    (found : findeKern u.2 name = some kern) (declared : kern.mass = some m) :
    ∃ d, MassImProlog u kern m (d + 1) := by
  obtain ⟨pre, post, header, layout⟩ := findeKern_measurePrologue (u := u) found declared
  refine ⟨pre.length, ?_⟩
  refine ⟨pre, post, header, layout, ?_, ?_⟩
  · omega
  · rw [measurePrologCode]
    simp only [List.length_append, List.length_singleton]
    omega

end Gabbro.Core.Beobachtung
