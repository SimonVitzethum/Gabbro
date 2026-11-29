/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/ScopeBeiNullBlock.lean
  Subject:   The scope at the entry address of a function body: the measure prologue
             emits no scopes, and the enclosing `.mitScope` fixes the declared scope.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.ScopeBeiNull

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

theorem measurePrologue_qs_nil (measure : Option (Measure scope)) :
    (measurePrologue measure).quellScopes = [] := by
  cases measure with
  | none => rfl
  | some m =>
      simp only [measurePrologue]
      exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 m.expression) rfl

theorem functionCode_scopeAtZero {result} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    (functionCode result measure body).quellScopeAt 0 = some scope := by
  let q := (measurePrologue measure).anhaengen (bracedBlock body)
  have hinner : layoutNull scope q := by
    cases measure with
    | none =>
        apply layoutNull_anhaengen_nil_head
        · rfl
        · exact bracedBlock_scopeAtNull body
    | some m =>
        change layoutNull scope ((measurePrologue (some m)).anhaengen (bracedBlock body))
        apply layoutNull_anhaengen_nil_head
        · simp only [measurePrologue]
          exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 m.expression) rfl
        · exact bracedBlock_scopeAtNull body
  let p := q.anhaengen (.einzel .rueckVoid)
  have hq : 0 < q.code.length := by
    have hb := bracedBlock_code_pos body
    simp only [q, Fragment.anhaengen, List.length_append]
    omega
  have hp : layoutNull scope p := layoutNull_anhaengen_of_head q (.einzel .rueckVoid) scope hq hinner
  have hfull : layoutNull scope (p.mitScope scope) := layoutNull_mitScope p scope hp
  have hpos : 0 < (p.mitScope scope).code.length := by
    simp only [Fragment.mitScope_code, p, Fragment.anhaengen, List.length_append, Fragment.einzel,
      List.length_cons, List.length_nil]
    omega
  change (p.mitScope scope).quellScopeAt 0 = some scope
  let pred := fun row : Nat × Nat × Scope => decide (row.1 ≤ 0) && decide (0 < row.2.1)
  have hfind : (p.mitScope scope).quellScopes.find? pred ≠ none := by
    intro hnone
    have hforall := List.find?_eq_none.mp hnone
    have hrowmem : (0, p.code.length, scope) ∈ (p.mitScope scope).quellScopes := by
      simp only [Fragment.mitScope, List.mem_append, List.mem_singleton, or_true]
    have hpred : pred (0, p.code.length, scope) = true := by
      simp only [pred, Nat.zero_le, decide_true, Bool.true_and]
      exact decide_eq_true hpos
    exact hforall (0, p.code.length, scope) hrowmem hpred
  cases hf : (p.mitScope scope).quellScopes.find? pred with
  | none => exact (hfind hf).elim
  | some row =>
      have hrow : (p.mitScope scope).quellScopeAt 0 = some row.2.2 := by
        unfold Fragment.quellScopeAt
        change (((p.mitScope scope).quellScopes.find? pred).map
          (fun row : Nat × Nat × Scope => row.2.2)) = _
        rw [hf]
        rfl
      have heq : row.2.2 = scope := hfull row.2.2 hrow
      rw [hrow, heq]

end Gabbro.Core.Ast.InternalState
