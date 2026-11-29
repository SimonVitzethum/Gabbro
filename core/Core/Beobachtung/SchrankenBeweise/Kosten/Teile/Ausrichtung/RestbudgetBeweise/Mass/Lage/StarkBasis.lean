/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/StarkBasis.lean
  Subject:   The strong mass-placement invariant and its local consequences.
             No definition, model or pinned statement changes; this adds one
             invariant predicate and lemmas about it in new files.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassLageRegion
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KernInvariante

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The placement invariant strengthened at the active frame: a saved
    continuation of a measured function carries a measure, an unmeasured name
    is saved at most once, and a measured active frame carries its measure
    exactly after its own check, never inside its measure prologue. -/
def MassLageStark (u : Ast.Unit) (r : Rahmen) : Prop :=
  (∀ k ∈ r.fortsetzungen, ∀ name kern, k.funktion = some name →
      findeKern u.2 name = some kern → kern.mass.isSome → k.mass.isSome) ∧
  (∀ k ∈ r.fortsetzungen, ∀ name kern, k.funktion = some name →
      findeKern u.2 name = some kern → kern.mass = none →
      gespeicherteNameAnzahl name.val r.fortsetzungen ≤ 1) ∧
  (∀ name kern m, r.funktion = some name → findeKern u.2 name = some kern →
      kern.mass = some m →
      (MassImProlog u kern m r.pc → r.mass = none) ∧
      (MassImRumpf u kern m r.pc → r.mass.isSome))

private theorem measurePrologCode (m : Measure scope) :
    (measurePrologue (some m)).code = (expr 0 m.expression).code ++ [.pruefeMass 0] := by
  simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel, List.append_assoc]

/-- The check emitted by a found measured kernel lies in that kernel's own
    prologue, at the known layout position. -/
theorem findeKern_check_imProlog {u : Ast.Unit} {name : Identifier}
    {kern : FunktionsKern} {m : Measure kern.koerper.1}
    (found : findeKern u.2 name = some kern) (declared : kern.mass = some m) :
    ∃ pc, MassImProlog u kern m pc ∧ (programm u).code[pc]? = some (.pruefeMass 0) := by
  obtain ⟨pre, post, header, layout⟩ := findeKern_measurePrologue (u := u) found declared
  let exprLen := (expr 0 m.expression).code.length
  let pc := (pre ++ [header]).length + exprLen
  have pcEq : pc = pre.length + 1 + exprLen := by
    dsimp only [pc, exprLen]
    simp only [List.length_append, List.length_singleton]
  have prologLen : (measurePrologue (some m)).code.length = exprLen + 1 := by
    dsimp only [exprLen]
    rw [measurePrologCode]
    simp only [List.length_append, List.length_singleton]
  refine ⟨pc, ?_, ?_⟩
  · refine ⟨pre, post, header, layout, ?_, ?_⟩
    · rw [pcEq]
      omega
    · rw [pcEq]
      simp only [List.length_append, List.length_singleton]
      rw [prologLen]
      omega
  · rw [layout, pcEq]
    rw [List.getElem?_append_left (by
      simp only [List.length_append, List.length_singleton]
      omega)]
    rw [List.getElem?_append_right (by
      simp only [List.length_append, List.length_singleton]
      omega)]
    have idx : pre.length + 1 + exprLen - (pre ++ [header]).length = exprLen := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [idx, measurePrologCode]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

/-- The strong invariant yields the placement condition once each reached
    check is known to lie in the prologue of its active function. -/
theorem MassLageStark.zuMassLage {u : Ast.Unit} {r : Rahmen}
    (kernel : KernInvariante u r)
    (atCheck : ∀ name kern m slot, r.funktion = some name →
      findeKern u.2 name = some kern → kern.mass = some m →
      (programm u).code[r.pc]? = some (Befehl.pruefeMass slot) →
      MassImProlog u kern m r.pc)
    (strong : MassLageStark u r) : MassLage u r := by
  refine ⟨?_, strong.2.1, ?_⟩
  · intro k kmem name named
    obtain ⟨kern, found⟩ := kernel.2 k kmem name named
    exact ⟨kern, found, fun measured => strong.1 k kmem name kern named found measured⟩
  · intro name kern slot named found measured head
    cases value : kern.mass with
    | none =>
        have impossible : False := by
          simpa only [value, Option.isSome_none, Bool.false_eq_true] using measured
        exact False.elim impossible
    | some m =>
        exact (strong.2.2 name kern m named found value).1
          (atCheck name kern m slot named found value head)

end Gabbro.Core.Beobachtung
