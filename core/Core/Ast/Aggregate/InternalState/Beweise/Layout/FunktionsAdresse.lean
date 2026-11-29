/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/FunktionsAdresse.lean
  Subject:   The typed source scope at a function entry address: the body's first
             instruction is elaborated in the declared function scope.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Funktionen
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

theorem layoutAnhaengen_qs_nil {a b : Fragment}
    (ha : a.quellScopes = []) (hb : b.quellScopes = []) : (a.anhaengen b).quellScopes = [] := by
  simp only [Fragment.anhaengen, ha, hb, List.map_nil, List.append_nil]

mutual

theorem layoutExpr_qs_nil (slot : Nat) (tree : Expr scope type) :
    (expr slot tree).quellScopes = [] := by
  match tree with
  | .lit value => rfl
  | .binary op left right =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot left) (layoutExpr_qs_nil (slot + 1) right)) rfl
  | .trueLit => rfl
  | .falseLit => rfl
  | .variable ref visible ordinary => rfl
  | .negativeLit value => rfl
  | .neg operand => exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot operand) rfl
  | .not operand => exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot operand) rfl
  | .div left right nonzero =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot left) (layoutExpr_qs_nil (slot + 1) right)) rfl
  | .compare op left right =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot left) (layoutExpr_qs_nil (slot + 1) right)) rfl
  | .logic op left right =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot left) rfl)
        (layoutExpr_qs_nil slot right)
  | .arrayValue items principal fits =>
      exact layoutAnhaengen_qs_nil (layoutItemCode_qs_nil slot items) rfl
  | .arrayIndex base index lower upper =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot base) (layoutExpr_qs_nil (slot + 1) index)) rfl
  | .tupleValue first second rest =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil
          (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot first) (layoutExpr_qs_nil (slot + 1) second))
          (layoutItemCode_qs_nil (slot + 2) rest)) rfl
  | .tupleField base index => exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot base) rfl
  | .recordValue ref args fields fits =>
      exact layoutAnhaengen_qs_nil (layoutLabeledCode_qs_nil slot args) rfl
  | .recordField base field index written =>
      exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot base) rfl
  | .variantValue ref label index written ordinary available payload =>
      exact layoutAnhaengen_qs_nil (layoutCaseCode_qs_nil slot payload) rfl
  | .textLiteral decoded => rfl
  | .textConcat left right =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot left) (layoutExpr_qs_nil (slot + 1) right)) rfl
  | .textIndex base offset =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot base) (layoutExpr_qs_nil (slot + 1) offset)) rfl
  | .substring base first last =>
      exact layoutAnhaengen_qs_nil
        (layoutAnhaengen_qs_nil
          (layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot base) (layoutExpr_qs_nil (slot + 1) first))
          (layoutExpr_qs_nil (slot + 2) last)) rfl
  | .textLength base => exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot base) rfl
  | .optionIsSome ref visible ordinary => exact layoutAnhaengen_qs_nil rfl rfl

theorem layoutItemCode_qs_nil (slot : Nat) (items : ExprItems scope types) :
    (itemCode slot items).quellScopes = [] := by
  match items with
  | .empty => rfl
  | .next head tail =>
      exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot head) (layoutItemCode_qs_nil (slot + 1) tail)

theorem layoutLabeledCode_qs_nil (slot : Nat) (items : LabeledItems scope labels types) :
    (labeledCode slot items).quellScopes = [] := by
  match items with
  | .empty => rfl
  | .next label head tail =>
      exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot head) (layoutLabeledCode_qs_nil (slot + 1) tail)

theorem layoutCaseCode_qs_nil (slot : Nat) (payload : CasePayload scope type) :
    (caseCode slot payload).quellScopes = [] := by
  match payload with
  | .nullary parenthesized => rfl
  | .value expression => exact layoutExpr_qs_nil slot expression

end

theorem layoutArgsCode_qs_nil (slot : Nat) (args : List (TypedExpr scope)) :
    (argsCode slot args).quellScopes = [] := by
  induction args generalizing slot with
  | nil => rfl
  | cons value rest ih =>
      exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil slot value.2) (ih (slot + 1))

theorem layoutExpr_bounded (slot : Nat) (tree : Expr scope type) : ScopesBounded (expr slot tree) := by
  intro row member
  rw [layoutExpr_qs_nil slot tree] at member
  cases member

mutual

theorem layoutExpr_code_pos (slot : Nat) (tree : Expr scope type) : 0 < (expr slot tree).code.length := by
  match tree with
  | .lit value => simp only [expr, Fragment.einzel, List.length_cons, Nat.succ_pos]
  | .trueLit => simp only [expr, Fragment.einzel, List.length_cons, Nat.succ_pos]
  | .falseLit => simp only [expr, Fragment.einzel, List.length_cons, Nat.succ_pos]
  | .variable ref visible ordinary => simp only [expr, Fragment.einzel, List.length_cons, Nat.succ_pos]
  | .negativeLit value => simp only [expr, Fragment.einzel, List.length_cons, Nat.succ_pos]
  | .textLiteral decoded => simp only [expr, Fragment.einzel, List.length_cons, Nat.succ_pos]
  | .binary op left right =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hl := layoutExpr_code_pos slot left
      omega
  | .div left right nonzero =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hl := layoutExpr_code_pos slot left
      omega
  | .compare op left right =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hl := layoutExpr_code_pos slot left
      omega
  | .logic op left right =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hl := layoutExpr_code_pos slot left
      omega
  | .neg operand =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have ho := layoutExpr_code_pos slot operand
      omega
  | .not operand =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have ho := layoutExpr_code_pos slot operand
      omega
  | .arrayValue items principal fits =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      omega
  | .arrayIndex base index lower upper =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hb := layoutExpr_code_pos slot base
      omega
  | .tupleValue first second rest =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hf := layoutExpr_code_pos slot first
      omega
  | .tupleField base index =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hb := layoutExpr_code_pos slot base
      omega
  | .recordValue ref args fields fits =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      omega
  | .recordField base field index written =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hb := layoutExpr_code_pos slot base
      omega
  | .variantValue ref label index written ordinary available payload =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      omega
  | .textConcat left right =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hl := layoutExpr_code_pos slot left
      omega
  | .textIndex base offset =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hb := layoutExpr_code_pos slot base
      omega
  | .substring base first last =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hb := layoutExpr_code_pos slot base
      omega
  | .textLength base =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      have hb := layoutExpr_code_pos slot base
      omega
  | .optionIsSome ref visible ordinary =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_cons, List.length_nil]
      omega

end

/-- At position zero every emitted scope equals the given boundary scope. -/
def layoutNull (S : Scope) (p : Fragment) : Prop :=
  ∀ T, p.quellScopeAt 0 = some T → T = S

theorem layoutNull_nil (p : Fragment) (hp : p.quellScopes = []) (S : Scope) : layoutNull S p := by
  intro T h
  unfold Fragment.quellScopeAt at h
  rw [hp] at h
  cases h

theorem layoutQuellScopeAt_anhaengen_links2 (a b : Fragment) {i : Nat} (hi : i < a.code.length) :
    (a.anhaengen b).quellScopeAt i = a.quellScopeAt i := by
  let atLeft := fun (row : Nat × Nat × Scope) => decide (row.1 ≤ i) && decide (i < row.2.1)
  let shifted := fun (row : Nat × Nat × Scope) =>
    (a.code.length + row.1, a.code.length + row.2.1, row.2.2)
  have rightNone : (b.quellScopes.map shifted).find? atLeft = none := by
    apply List.find?_eq_none.mpr
    intro row member
    obtain ⟨inner, innerMember, rfl⟩ := List.mem_map.mp member
    have outside : ¬ a.code.length + inner.1 ≤ i := by omega
    simp only [atLeft, shifted, outside, decide_false, Bool.false_and,
      Bool.false_eq_true, not_false_eq_true]
  unfold Fragment.quellScopeAt
  simp only [Fragment.anhaengen, List.find?_append]
  change ((a.quellScopes.find? atLeft).or ((b.quellScopes.map shifted).find? atLeft)).map
      (fun row => row.2.2) = _
  rw [rightNone, Option.or_none]

theorem layoutNull_anhaengen_of_head (a b : Fragment) (S : Scope)
    (haPos : 0 < a.code.length) (ha : layoutNull S a) : layoutNull S (a.anhaengen b) := by
  intro T h
  rw [layoutQuellScopeAt_anhaengen_links2 a b haPos] at h
  exact ha T h

theorem layoutNull_anhaengen_nil_head (a b : Fragment) (S : Scope)
    (haNil : a.quellScopes = []) (hb : layoutNull S b) : layoutNull S (a.anhaengen b) := by
  intro T h
  by_cases haPos : 0 < a.code.length
  · rw [layoutQuellScopeAt_anhaengen_links2 a b haPos] at h
    exact layoutNull_nil a haNil S T h
  · have haEmpty : a.code.length = 0 := by omega
    have eqs : (a.anhaengen b).quellScopeAt 0 = b.quellScopeAt 0 := by
      unfold Fragment.quellScopeAt
      simp only [Fragment.anhaengen, haNil, List.nil_append, List.map_map,
        Function.comp_apply, haEmpty, Nat.zero_add]
      have shiftId : (fun x : Nat × Nat × Scope => (x.1, x.2.1, x.2.2)) = id := by
        funext x
        cases x
        rfl
      rw [shiftId, List.map_id]
    rw [eqs] at h
    exact hb T h

theorem layoutNull_mitScope (p : Fragment) (S : Scope) (h : layoutNull S p) :
    layoutNull S (p.mitScope S) := by
  intro T ht
  let pred := fun row : Nat × Nat × Scope => decide (row.1 ≤ 0) && decide (0 < row.2.1)
  unfold Fragment.quellScopeAt at ht
  simp only [Fragment.mitScope, List.find?_append] at ht
  change ((p.quellScopes.find? pred).or ([(0, p.code.length, S)].find? pred)).map
      (fun row : Nat × Nat × Scope => row.2.2) = some T at ht
  cases hfind : p.quellScopes.find? pred with
  | none =>
      by_cases hpos : 0 < p.code.length
      · have hpred : pred (0, p.code.length, S) = true := by
          simp only [pred, Nat.zero_le, decide_true, Bool.true_and, hpos, decide_eq_true_eq]
        have happ : [(0, p.code.length, S)].find? pred = some (0, p.code.length, S) := by
          rw [List.find?_cons, hpred]
        simp only [hfind, Option.none_or, happ, Option.map_some] at ht
        exact (Option.some.inj ht).symm
      · have hpred : pred (0, p.code.length, S) = false := by
          have hn : ¬ 0 < p.code.length := by omega
          simp only [pred, Nat.zero_le, decide_true, Bool.true_and, hn, decide_false,
            Bool.and_false]
        have happ : [(0, p.code.length, S)].find? pred = none := by
          rw [List.find?_cons, hpred, List.find?_nil]
        simp only [hfind, Option.none_or, happ, Option.map_none] at ht
        cases ht
  | some row =>
      simp only [hfind, Option.some_or, Option.map_some] at ht
      have hrow : p.quellScopeAt 0 = some row.2.2 := by
        unfold Fragment.quellScopeAt
        change (p.quellScopes.find? pred).map (fun row : Nat × Nat × Scope => row.2.2) = _
        rw [hfind]
        rfl
      exact (Option.some.inj ht).symm.trans (h row.2.2 hrow)

end Gabbro.Core.Ast.InternalState
