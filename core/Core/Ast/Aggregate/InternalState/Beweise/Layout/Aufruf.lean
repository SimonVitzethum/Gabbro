/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Aufruf.lean
  Subject:   Static height of the continuation that a direct call saves. The
             `rufe` at the end of a call fragment resumes one position later,
             with the caller's locals and the declared result binding.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Transport

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The continuation that a successful call pushes, spelled out at the caller's
    position. Its fields are exactly those stored by `Rahmen.ruf`. -/
def KontVonRuf (frame : Rahmen) (bind : Option (Ty .value)) : Fortsetzung :=
  ⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler, frame.obergrenzen,
    frame.funktion, frame.mass, bind⟩

/-- A successful call leaves precisely the spelled-out continuation on top of
    the stack; every refusal keeps the old stack and halts. -/
theorem ruf_fortsetzungen (frame : Rahmen) (name : Identifier)
    (sources : List (Ty .value)) (bind : Option (Ty .value))
    (ok : (frame.ruf name sources bind).stopp = none) :
    (frame.ruf name sources bind).fortsetzungen =
      KontVonRuf frame bind :: frame.fortsetzungen := by
  unfold Rahmen.ruf at ok ⊢
  cases hc : Funktion.finde frame.funktionen name with
  | none =>
      simp only [hc, Id.run, Rahmen.halt, reduceCtorEq] at ok
  | some callee =>
      simp only [hc, Id.run, KontVonRuf] at ok ⊢
      cases ha : frame.rufArgumente 0 sources callee.parameter with
      | none =>
          simp only [ha, Rahmen.halt, reduceCtorEq] at ok
      | some args =>
          simp only [ha] at ok ⊢
          cases hbind : bind with
          | none =>
              simp only [hbind, Id.run] at ok ⊢
              split at ok
              · simp only [Rahmen.halt, reduceCtorEq] at ok
              · rename_i hcond
                simp only [hcond] at ok ⊢
                rfl
          | some target =>
              simp only [hbind, Id.run] at ok ⊢
              cases hres : callee.result with
              | none =>
                  simp only [hres, Rahmen.halt, reduceCtorEq] at ok
              | some source =>
                  simp only [hres] at ok ⊢
                  split at ok
                  · simp only [Rahmen.halt, reduceCtorEq] at ok
                  · split at ok
                    · simp only [Rahmen.halt, reduceCtorEq] at ok
                    · rename_i hcond1 hcond2
                      simp only [hcond1, hcond2] at ok ⊢
                      rfl

/-- Expression and operand fragments carry no typed source scopes; only
    enclosing `mitScope` rows describe their positions. -/
mutual

theorem expr_quellScopes_leer (slot : Nat) (e : Expr scope type) :
    (expr slot e).quellScopes = [] := by
  cases e with
  | lit value => rfl
  | binary op left right =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | trueLit => rfl
  | falseLit => rfl
  | variable ref _ _ => rfl
  | negativeLit value => rfl
  | neg operand =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | not operand =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | div left right _ =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | compare op left right =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | logic op left right =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | arrayValue items _ _ =>
      simp only [expr, Fragment.anhaengen, itemCode_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | arrayIndex base index _ _ =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | tupleValue first second rest =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer,
        itemCode_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | tupleField base _ _ =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | recordValue ref args fields _ =>
      simp only [expr, Fragment.anhaengen, labeledCode_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | recordField base _ _ _ =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | variantValue ref _ _ _ _ _ payload =>
      simp only [expr, Fragment.anhaengen, caseCode_quellScopes_leer, Fragment.einzel, List.nil_append]
  | textLiteral decoded => rfl
  | textConcat left right =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | textIndex base offset =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | substring base first last =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | textLength base =>
      simp only [expr, Fragment.anhaengen, expr_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]
  | optionIsSome ref _ _ =>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.einzel, List.nil_append, List.map_nil]

theorem itemCode_quellScopes_leer (slot : Nat) (items : ExprItems scope types) :
    (itemCode slot items).quellScopes = [] := by
  cases items with
  | empty => rfl
  | next head tail =>
      simp only [itemCode, Fragment.anhaengen, expr_quellScopes_leer,
        itemCode_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]

theorem labeledCode_quellScopes_leer (slot : Nat) (args : LabeledItems scope labels types) :
    (labeledCode slot args).quellScopes = [] := by
  cases args with
  | empty => rfl
  | next _ head tail =>
      simp only [labeledCode, Fragment.anhaengen, expr_quellScopes_leer,
        labeledCode_quellScopes_leer, Fragment.einzel, List.nil_append, List.map_nil]

theorem caseCode_quellScopes_leer (slot : Nat) (payload : CasePayload scope type) :
    (caseCode slot payload).quellScopes = [] := by
  cases payload with
  | nullary => rfl
  | value expression =>
      simp only [caseCode, expr_quellScopes_leer]

end

theorem argsCode_quellScopes_leer (slot : Nat) (args : List (TypedExpr scope)) :
    (argsCode slot args).quellScopes = [] := by
  induction args generalizing slot with
  | nil => rfl
  | cons value rest ih =>
      simp only [argsCode, Fragment.anhaengen, expr_quellScopes_leer, ih, List.nil_append, List.map_nil]

theorem callCode_quellScopes_leer (call : DirectCall scope) (bind : Option (Ty .value)) :
    (callCode call bind).quellScopes = [] := by
  simp only [callCode, Fragment.anhaengen, argsCode_quellScopes_leer,
    Fragment.einzel, List.nil_append, List.map_nil]

/-- The single scope row of a call fragment is its enclosing scope. -/
theorem stmt_directCall_quellScopeAt {result : Option (Ty .value)} {before : Scope}
    (call : DirectCall before) {j : Nat}
    (hj : j < (stmt (result := result) (.directCall call)).code.length) :
    (stmt (result := result) (.directCall call)).quellScopeAt j = some before := by
  simp only [stmt] at hj ⊢
  unfold Fragment.quellScopeAt
  change (((callCode call none).quellScopes ++
      [(0, (callCode call none).code.length, before)]).find?
      (fun row : Nat × Nat × Scope => decide (row.1 ≤ j) && decide (j < row.2.1))).map
      (fun row : Nat × Nat × Scope => row.2.2) = some before
  rw [callCode_quellScopes_leer]
  simp only [List.nil_append, List.find?_cons]
  have hj' : j < (callCode call none).code.length := by
    simpa only [Fragment.mitScope_code] using hj
  have hpred : decide (0 ≤ j) && decide (j < (callCode call none).code.length) = true := by
    exact Bool.and_eq_true.mpr ⟨decide_eq_true (Nat.zero_le j), decide_eq_true hj'⟩
  rw [hpred]
  rfl

end Gabbro.Core.Ast.InternalState
