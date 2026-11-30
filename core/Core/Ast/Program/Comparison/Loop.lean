module

public import Core.Ast.Program.Comparison.Common

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

namespace StatementComparison

  local macro "deny_statement" equality:ident : tactic =>
    `(tactic|
      (exfalso
       first
       | (cases (List.cons.inj $equality).1; done)
       | (cases (List.cons.inj (List.cons.inj $equality).2).1; done)
       | (cases (List.cons.inj (List.cons.inj (List.cons.inj $equality).2).2).1; done)
       | cases (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj $equality).2).2).2).1))

theorem whileBounded (nonnegative : 0 ≤ lo) (overflow : Identifier)
    (bound : Expr scope (.int lo hi)) (staticBound : bound.static)
    (condRead : ExprReads scope 0 input (condition : Expr scope .bool) (keyword "bounded" :: boundInput))
    (boundRead : ExprReads scope 0 boundInput bound
      (keyword "ops" :: keyword "on_exceeded" :: .word overflow.val :: bodyInput))
    (bodyRead : BlockReads result scope bodyInput body rest)
    (bodyDet : ∀ {b suffix}, BlockReads result scope bodyInput b suffix → body = b ∧ rest = suffix)
    (other : StmtReads result scope (keyword "while" :: input) b suffix) :
    (⟨scope, .whileBounded condition bound staticBound nonnegative overflow body⟩ :
      Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "while" :: input) = tokens at other
  cases other with
  | whileBounded _ otherOverflow _ _ otherCond otherBound otherBody =>
    cases (List.cons.inj eq).2
    obtain ⟨sameCond, boundSuffix⟩ := condRead.deterministic otherCond
    cases sameCond
    cases (List.cons.inj boundSuffix).2
    obtain ⟨sameBound, bodySuffix⟩ := boundRead.deterministic otherBound
    cases sameBound
    have tail := (List.cons.inj (List.cons.inj bodySuffix).2).2
    cases Subtype.ext (Token.word.inj (List.cons.inj tail).1)
    cases (List.cons.inj tail).2
    obtain ⟨rfl, rfl⟩ := bodyDet otherBody
    exact ⟨rfl, rfl⟩
  | assignVar _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at condRead
    exact condRead.not_assignment.elim
  | assignField _ _ _ _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at condRead
    exact condRead.not_dot.elim
  | directCall callRead =>
    cases callRead
    rename_i call _ _
    exact (callNotReserved call "while" (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) eq.symm).elim
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

theorem forever (label : Option Identifier)
    (labelRead : LoopLabelReads input label bodyInput)
    (bodyRead : BlockReads result scope bodyInput body rest)
    (bodyDet : ∀ {b suffix}, BlockReads result scope bodyInput b suffix → body = b ∧ rest = suffix)
    (other : StmtReads result scope (keyword "forever" :: input) b suffix) :
    (⟨scope, .forever label body⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "forever" :: input) = tokens at other
  cases other with
  | forever otherLabel otherLabelRead otherBody =>
    cases (List.cons.inj eq).2
    obtain ⟨sameLabel, bodySame⟩ := labelRead.deterministic otherLabelRead
    cases sameLabel
    cases bodySame
    obtain ⟨rfl, rfl⟩ := bodyDet otherBody
    exact ⟨rfl, rfl⟩
  | assignVar _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at labelRead
    exact labelRead.not_assignment.elim
  | assignField _ _ _ _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at labelRead
    exact labelRead.not_dot.elim
  | directCall callRead =>
    cases callRead
    rename_i call _ _
    exact (callNotReserved call "forever" foreverReserved eq.symm).elim
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | release => exact ((of_decide_eq_false rfl) (List.cons.inj eq).1).elim
  | _ => deny_statement eq

theorem forRange (name : Identifier) (ordinary : ordinaryLocal name)
    (body : BracedBlock result (rangeBinding name low high :: scope))
    (lower : Expr scope (.int low lowHi)) (upper : Expr scope (.int highLo high))
    (static : lower.static ∧ upper.static)
    (lowerRead : ExprReads scope 0 input lower (openRange :: highInput))
    (upperRead : ExprReads scope 0 highInput upper tail)
    (handlerRead : OverflowReads tail handler bodyInput)
    (bodyRead : BlockReads result (rangeBinding name low high :: scope) bodyInput body rest)
    (bodyDet : ∀ {b suffix}, BlockReads result (rangeBinding name low high :: scope)
      bodyInput b suffix → body = b ∧ rest = suffix)
    (other : StmtReads result scope (keyword "for" :: .word name.val :: keyword "in" :: input) b suffix) :
    (⟨scope, .forRange name ordinary lower upper static handler body⟩ :
      Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "for" :: Token.word name.val :: keyword "in" :: input) = tokens at other
  cases other with
  | forRange otherName _ _ _ _ _ otherLower otherUpper otherHandler otherBody =>
    obtain ⟨nameEq, rangeInput⟩ := binderHead_eq eq
    cases nameEq
    cases rangeInput
    obtain ⟨sameLower, upperInput⟩ := lowerRead.deterministic otherLower
    cases sameLower
    cases (List.cons.inj upperInput).2
    obtain ⟨sameUpper, rfl⟩ := upperRead.deterministic otherUpper
    cases sameUpper
    obtain ⟨rfl, rfl⟩ := handlerRead.deterministic otherHandler
    obtain ⟨rfl, rfl⟩ := bodyDet otherBody
    exact ⟨rfl, rfl⟩
  | directCall callRead => cases callRead; deny_statement eq
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

end StatementComparison

end Gabbro.Core.Ast
