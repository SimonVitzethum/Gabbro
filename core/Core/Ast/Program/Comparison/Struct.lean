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

theorem assignField (ref : Local scope (recordValueType name labels types)) (visible : ref.visible)
    (writable : ref.binding.mutable = true) (field : Identifier) (index : Fin types.length)
    (checked : RecordFieldAt labels field index.val) (fits : Fits source (types.get index))
    (valueRead : ExprReads scope 0 input (value : Expr scope source) (semicolon :: rest))
    (other : StmtReads result scope (.word ref.binding.name.val :: dot :: .word field.val :: assignment :: input) b suffix) :
    (⟨scope, .assignField ref visible writable field index checked value fits⟩ :
      Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (Token.word ref.binding.name.val :: dot :: Token.word field.val :: assignment :: input) = tokens at other
  cases other with
  | assignField otherRef otherVisible _ otherField otherIndex otherChecked _ otherValue =>
    have sameRef := Local.visible_unique ref otherRef visible otherVisible (Token.word.inj (List.cons.inj eq).1)
    have sameType := congrArg Sigma.fst sameRef
    injection sameType with hn hl ht
    cases hn
    cases identifierList_injective hl
    cases tupleType_injective ht
    cases sameRef
    have fieldTail := (List.cons.inj (List.cons.inj eq).2).2
    cases Subtype.ext (Token.word.inj (List.cons.inj fieldTail).1)
    have sameIndex : index = otherIndex :=
      Fin.ext (identifierPosition_unique checked.1 checked.2 otherChecked.2)
    cases sameIndex
    cases (List.cons.inj (List.cons.inj fieldTail).2).2
    obtain ⟨same, suffix⟩ := valueRead.deterministic otherValue
    cases same
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  | ret _ _ otherValue =>
    rw [← (List.cons.inj eq).2] at otherValue
    exact otherValue.not_dot.elim
  | ite otherCond _ _ =>
    rw [← (List.cons.inj eq).2] at otherCond
    exact otherCond.not_dot.elim
  | whileBounded _ _ _ _ otherCond _ _ =>
    rw [← (List.cons.inj eq).2] at otherCond
    exact otherCond.not_dot.elim
  | forever _ otherLabel _ =>
    rw [← (List.cons.inj eq).2] at otherLabel
    exact otherLabel.not_dot.elim
  | access otherAccess =>
    rw [← (List.cons.inj eq).2] at otherAccess
    cases otherAccess
  | variantMatch otherValue _ =>
    rw [← (List.cons.inj eq).2] at otherValue
    exact otherValue.not_dot.elim
  | retOption _ otherValue =>
    rw [← (List.cons.inj eq).2] at otherValue
    cases otherValue
  | tupleBind _ patternRead _ _ => cases patternRead; deny_statement eq
  | directCall callRead => cases callRead; deny_statement eq
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

theorem variantMatch
    (valueRead : ExprReads scope 0 input (value : Expr scope (variantValueType name labels payloads)) (openBrace :: armsInput))
    (armsRead : VariantArmsRead result scope false armsInput arms rest)
    (armsDet : ∀ {b suffix}, VariantArmsRead result scope false armsInput
      (labels := labels) (payloads := payloads) b suffix → arms = b ∧ rest = suffix)
    (other : StmtReads result scope (keyword "match" :: input) b suffix) :
    (⟨scope, .variantMatch value arms⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "match" :: input) = tokens at other
  cases other with
  | variantMatch otherValue otherArms =>
    cases (List.cons.inj eq).2
    obtain ⟨same, suffix⟩ := valueRead.deterministic otherValue
    obtain ⟨rfl, rfl, rfl⟩ := variantValueType_injective (congrArg Sigma.fst same)
    cases same
    cases (List.cons.inj suffix).2
    obtain ⟨rfl, rfl⟩ := armsDet otherArms
    exact ⟨rfl, rfl⟩
  | assignVar _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at valueRead
    exact valueRead.not_assignment.elim
  | assignField _ _ _ _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at valueRead
    exact valueRead.not_dot.elim
  | directCall callRead =>
    cases callRead
    rename_i call _ _
    exact (callNotReserved call "match" (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) eq.symm).elim
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

end StatementComparison

end Gabbro.Core.Ast
