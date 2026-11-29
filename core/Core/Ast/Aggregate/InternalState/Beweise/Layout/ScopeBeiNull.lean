/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/ScopeBeiNull.lean
  Subject:   The typed source scope at position zero of elaborated statements,
             blocks and function bodies. Nested entries begin past the preceding
             expression or head command, so the entry scope is the one at zero.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.FunktionsAdresse

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

theorem bracedBlock_code_pos {result} {before : Scope} (b : BracedBlock result before) :
    0 < (bracedBlock b).code.length := by
  cases b with
  | braces body =>
      simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]
      omega

theorem accessCode_code_pos {before after : Scope} (form : Access before after) :
    0 < (accessCode form).code.length := by
  cases form <;>
    simp only [accessCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
      List.length_cons, List.length_nil] <;> omega

theorem callCode_code_pos (call : DirectCall scope) (bind : Option (Ty .value)) :
    0 < (callCode call bind).code.length := by
  simp only [callCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
    List.length_cons, List.length_nil]
  omega

theorem optionCode_code_pos (slot : Nat) (value : OptionInitializer scope count) :
    0 < (optionCode slot value).code.length := by
  cases value <;>
    simp only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil] <;> omega

theorem stmt_code_pos {result} {before after : Scope} (t : Stmt result before after) :
    0 < (stmt t).code.length := by
  match t with
  | .letValue name _ value =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .assignVar _ _ _ value _ =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | @Stmt.ret _ _ _ _ _ value _ =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .ite condition yes no =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .retVoid _ => simp only [stmt, Fragment.mitScope_code, Fragment.einzel, List.length_cons, List.length_nil]; omega
  | .letMutable _ _ _ _ value _ =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .directCall call =>
      simp only [stmt, Fragment.mitScope_code]; exact callCode_code_pos call none
  | .bindDirect _ _ written _ call =>
      simp only [stmt, Fragment.mitScope_code]; exact callCode_code_pos call (some written.type)
  | .whileBounded condition bound _ _ _ body =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | @Stmt.forRange _ _ low _ _ high _ _ _ _ _ _ body =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .tupleBind _ _ _ value =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .assignField _ _ _ _ _ _ value _ =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .letMutableValue _ _ value =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .variantMatch value arms =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .letOption _ _ _ _ _ value =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, List.length_append,
        Fragment.einzel, List.length_cons, List.length_nil]
      have hv := optionCode_code_pos 0 value; omega
  | .retOption _ value =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, List.length_append,
        Fragment.einzel, List.length_cons, List.length_nil]
      have hv := optionCode_code_pos 0 value; omega
  | .letRegion _ _ _ _ _ _ =>
      simp only [stmt, Fragment.mitScope_code, Fragment.einzel, List.length_cons, List.length_nil]; omega
  | .forever _ body =>
      simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .access form =>
      simp only [stmt, Fragment.mitScope_code]; exact accessCode_code_pos form
  | .emit _ _ _ => simp only [stmt, Fragment.mitScope_code, Fragment.einzel, List.length_cons, List.length_nil]; omega
  | .release _ _ _ _ _ => simp only [stmt, Fragment.mitScope_code, releaseFragment, Fragment.einzel, List.length_cons, List.length_nil]; omega
  | .narrowElse _ _ _ _ _ _ _ =>
      simp only [stmt, Fragment.mitScope_code, narrowCode, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_cons, List.length_nil]; omega

private theorem narrowFailureCode_qs_nil (failure : NarrowFailure result scope) :
    (narrowFailureCode failure).quellScopes = [] := by
  cases failure with
  | void _ => rfl
  | value _ payload _ =>
      simp only [narrowFailureCode]
      exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 payload) rfl

private theorem accessCode_qs_nil {before after : Scope} (form : Access before after) :
    (accessCode form).quellScopes = [] := by
  cases form <;>
    simp only [accessCode, Fragment.anhaengen, Fragment.einzel, layoutExpr_qs_nil,
      List.map_nil, List.nil_append, List.append_nil]

private theorem layoutNull_mitScope_nil (p : Fragment) (S : Scope) (hp : p.quellScopes = []) :
    layoutNull S (p.mitScope S) :=
  layoutNull_mitScope p S (layoutNull_nil p hp S)

private theorem layoutNull_anhaengen_nil_rechts (a b : Fragment) (S : Scope)
    (ha : layoutNull S a) (hbNil : b.quellScopes = []) : layoutNull S (a.anhaengen b) := by
  intro T h
  unfold Fragment.quellScopeAt at h
  simp only [Fragment.anhaengen, hbNil, List.map_nil, List.append_nil, List.find?_append,
    List.find?_nil, Option.or_none] at h
  exact ha T h

mutual

def stmtMass {result} {before after : Scope} (t : Stmt result before after) : Nat :=
  match t with
  | .ite _ yes no => 1 + bracedMass yes + bracedMass no
  | .whileBounded _ _ _ _ _ body => 1 + bracedMass body
  | @Stmt.forRange _ _ _ _ _ _ _ _ _ _ _ _ body => 1 + bracedMass body
  | .forever _ body => 1 + bracedMass body
  | _ => 1

def blockMass {result} {before after : Scope} (b : Block result before after) : Nat :=
  match b with
  | .done => 0
  | .step first rest => 1 + stmtMass first + blockMass rest

def bracedMass {result} {before : Scope} (b : BracedBlock result before) : Nat :=
  match b with
  | .braces body => 1 + blockMass body

end

theorem layoutNull_fuel (result) : ∀ n,
    (∀ {before after : Scope} (t : Stmt result before after),
      stmtMass t ≤ n → layoutNull before (stmt t)) ∧
    (∀ {before after : Scope} (b : Block result before after),
      blockMass b ≤ n → layoutNull before (block b)) ∧
    (∀ {before : Scope} (b : BracedBlock result before),
      bracedMass b ≤ n → layoutNull before (bracedBlock b)) := by
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro before after t ht
        cases t <;> simp only [stmtMass] at ht <;> omega
      · intro before after b ht
        cases b with
        | done => apply layoutNull_nil; rfl
        | step first rest => simp only [blockMass] at ht; omega
      · intro before b ht
        cases b with
        | braces body => simp only [bracedMass, blockMass] at ht; omega
  | succ n ih =>
      rcases ih with ⟨ihStmt, ihBlock, ihBraced⟩
      refine ⟨?_, ?_, ?_⟩
      · intro before after t ht
        match t with
        | .letValue name _ value =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl
        | .assignVar _ _ _ value _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl
        | @Stmt.ret _ _ _ _ _ value _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl
        | .ite condition yes no =>
            simp only [stmt]
            apply layoutNull_mitScope
            apply layoutNull_anhaengen_of_head
            · simp only [Fragment.anhaengen, Fragment.einzel, List.length_append,
                List.length_cons, List.length_nil]
              have hc := layoutExpr_code_pos 0 condition; omega
            · apply layoutNull_anhaengen_nil_rechts
              · apply layoutNull_anhaengen_of_head
                · simp only [Fragment.anhaengen, Fragment.einzel, List.length_append,
                    List.length_cons, List.length_nil]
                  have hc := layoutExpr_code_pos 0 condition; omega
                · exact layoutNull_nil _ (layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 condition) rfl) before
              · rfl
        | .retVoid _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            rfl
        | .letMutable _ _ _ _ value _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl
        | .directCall call =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutArgsCode_qs_nil 0 call.args) rfl
        | .bindDirect _ _ _ _ call =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutArgsCode_qs_nil 0 call.args) rfl
        | .whileBounded condition bound _ _ _ _ =>
            simp only [stmt]
            apply layoutNull_mitScope
            apply layoutNull_anhaengen_nil_rechts
            · apply layoutNull_anhaengen_of_head
              · simp only [Fragment.anhaengen, List.length_append, Fragment.einzel,
                  List.length_cons, List.length_nil]
                have hb := layoutExpr_code_pos 0 bound; omega
              · apply layoutNull_nil
                exact layoutAnhaengen_qs_nil
                  (layoutAnhaengen_qs_nil
                    (layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 bound) rfl)
                    (layoutExpr_qs_nil 0 condition)) rfl
            · rfl
        | @Stmt.forRange _ _ low _ _ high _ _ lo hi _ _ body =>
            simp only [stmt]
            apply layoutNull_mitScope
            apply layoutNull_anhaengen_of_head
            · simp only [Fragment.anhaengen, List.length_append, Fragment.mitScope_code,
                Fragment.einzel, List.length_cons, List.length_nil]
              have hl := layoutExpr_code_pos 0 lo
              have hh := layoutExpr_code_pos 1 hi; omega
            · apply layoutNull_anhaengen_of_head
              · simp only [Fragment.anhaengen, List.length_append, Fragment.mitScope_code,
                  Fragment.einzel, List.length_cons, List.length_nil]
                have hl := layoutExpr_code_pos 0 lo
                have hh := layoutExpr_code_pos 1 hi; omega
              · apply layoutNull_anhaengen_of_head
                · simp only [Fragment.anhaengen, List.length_append, Fragment.mitScope_code,
                    Fragment.einzel, List.length_cons, List.length_nil]
                  have hl := layoutExpr_code_pos 0 lo
                  have hh := layoutExpr_code_pos 1 hi; omega
                · apply layoutNull_anhaengen_of_head
                  · simp only [Fragment.anhaengen, Fragment.einzel, List.length_append,
                      List.length_cons, List.length_nil]
                    have hl := layoutExpr_code_pos 0 lo
                    have hh := layoutExpr_code_pos 1 hi; omega
                  · apply layoutNull_nil
                    exact layoutAnhaengen_qs_nil
                      (layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 lo) (layoutExpr_qs_nil 1 hi)) rfl
        | .tupleBind _ _ _ value =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl
        | .assignField _ _ _ _ _ _ value _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl
        | .letMutableValue _ _ value =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl
        | .variantMatch value _ =>
            simp only [stmt]
            apply layoutNull_mitScope
            apply layoutNull_anhaengen_of_head
            · simp only [Fragment.anhaengen, Fragment.einzel, List.length_append,
                List.length_cons, List.length_nil]
              have hv := layoutExpr_code_pos 0 value; omega
            · exact layoutNull_nil _ (layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl) before
        | .letOption _ _ _ _ _ value =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            cases value with
            | absent =>
                simp only [optionCode, optionOperand, Fragment.anhaengen, Fragment.leer,
                  Fragment.einzel, List.map_nil, List.nil_append]
            | present value _ =>
                simp only [optionCode, optionOperand]
                exact layoutAnhaengen_qs_nil
                  (layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl) rfl
        | .retOption _ value =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            cases value with
            | absent =>
                simp only [optionCode, optionOperand, Fragment.anhaengen, Fragment.leer,
                  Fragment.einzel, List.map_nil, List.nil_append]
            | present value _ =>
                simp only [optionCode, optionOperand]
                exact layoutAnhaengen_qs_nil
                  (layoutAnhaengen_qs_nil (layoutExpr_qs_nil 0 value) rfl) rfl
        | .letRegion _ _ _ _ _ _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            rfl
        | .forever _ body =>
            simp only [stmt]
            apply layoutNull_mitScope
            apply layoutNull_anhaengen_nil_rechts
            · simp only [stmtMass] at ht
              exact ihBraced body (by omega)
            · rfl
        | .access form =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            exact accessCode_qs_nil form
        | .emit _ _ _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            rfl
        | .release _ _ _ _ _ =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            rfl
        | .narrowElse _ _ _ _ _ _ failure =>
            simp only [stmt]
            apply layoutNull_mitScope_nil
            simp only [narrowCode]
            exact layoutAnhaengen_qs_nil
              (layoutAnhaengen_qs_nil rfl (narrowFailureCode_qs_nil failure)) rfl
      · intro before after b ht
        cases b with
        | done => apply layoutNull_nil; rfl
        | step first rest =>
            simp only [blockMass] at ht
            exact layoutNull_anhaengen_of_head (stmt first) (block rest) before
              (stmt_code_pos first) (ihStmt first (by omega))
      · intro before b ht
        cases b with
        | braces body =>
            cases body with
            | done =>
                simp only [bracedBlock, block]
                apply layoutNull_anhaengen_nil_head
                · rfl
                · apply layoutNull_mitScope
                  apply layoutNull_nil
                  rfl
            | step first rest =>
                simp only [bracedBlock, bracedMass, blockMass] at ht ⊢
                apply layoutNull_anhaengen_of_head
                · simp only [block, Fragment.anhaengen, List.length_append]
                  have hp := stmt_code_pos first
                  omega
                · exact ihBlock (.step first rest) (by simp only [blockMass]; omega)

theorem stmt_scopeAtNull {result} {before after : Scope} (t : Stmt result before after) :
    layoutNull before (stmt t) :=
  (layoutNull_fuel result (stmtMass t)).1 t le_rfl

theorem block_scopeAtNull {result} {before after : Scope} (b : Block result before after) :
    layoutNull before (block b) :=
  (layoutNull_fuel result (blockMass b)).2.1 b le_rfl

theorem bracedBlock_scopeAtNull {result} {before : Scope} (b : BracedBlock result before) :
    layoutNull before (bracedBlock b) :=
  (layoutNull_fuel result (bracedMass b)).2.2 b le_rfl

end Gabbro.Core.Ast.InternalState
