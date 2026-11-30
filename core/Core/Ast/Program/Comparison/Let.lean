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

theorem letMutable (name : Identifier) (ordinary : ordinaryLocal name)
    (written : WrittenType) (valid : written.valid scope) (fits : Fits type written.type)
    (typeRead : TypeReads scope input written (assignment :: rhs))
    (valueRead : ExprReads scope 0 rhs (value : Expr scope type) (semicolon :: rest))
    (other : StmtReads result scope (letKeyword :: keyword "mut" :: .word name.val :: colon :: input) b suffix) :
    (⟨_, .letMutable name ordinary written valid value fits⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (letKeyword :: keyword "mut" :: Token.word name.val :: colon :: input) = tokens at other
  cases other with
  | letMutable otherName _ otherWritten _ _ otherType otherValue =>
    obtain ⟨nameEq, typeInput⟩ := binderHead_eq (List.cons.inj eq).2
    cases nameEq
    cases typeInput
    obtain ⟨rfl, rhsEq⟩ := typeRead.deterministic otherType
    cases (List.cons.inj rhsEq).2
    obtain ⟨same, suffix⟩ := valueRead.deterministic otherValue
    cases same
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  | letOption mutable otherName otherOrdinary _ _ otherType otherValue =>
    cases mutable
    · have forbidden := Token.word.inj (List.cons.inj (List.cons.inj eq).2).1
      exact (otherOrdinary.1 forbidden.symm).elim
    · obtain ⟨_, typeInput⟩ := binderHead_eq (List.cons.inj eq).2
      cases typeInput
      obtain ⟨_, rhsEq⟩ := typeRead.deterministic otherType
      cases (List.cons.inj rhsEq).2
      exact (otherValue.disjointExpr valueRead).elim
  | directCall callRead => cases callRead; deny_statement eq
  | tupleBind _ patternRead _ _ => cases patternRead; deny_statement eq
  | _ => deny_statement eq

theorem bindDirect (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
    (written : WrittenType) (valid : written.valid scope)
    (typeRead : TypeReads scope input written (assignment :: rhs))
    (callRead : CallReads scope rhs call (semicolon :: rest))
    (other : StmtReads result scope (letKeyword :: .word name.val :: colon :: input) b suffix) :
    (⟨_, .bindDirect name ordinary written valid call⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (letKeyword :: Token.word name.val :: colon :: input) = tokens at other
  cases other with
  | bindDirect otherName _ _ _ otherType otherCall =>
    obtain ⟨nameEq, typeInput⟩ := binderHead_eq eq
    cases nameEq
    cases typeInput
    obtain ⟨rfl, rhsEq⟩ := typeRead.deterministic otherType
    cases (List.cons.inj rhsEq).2
    obtain ⟨rfl, suffix⟩ := callRead.deterministic otherCall
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  | letOption mutable _ _ _ _ otherType otherValue =>
    cases mutable
    · obtain ⟨_, typeInput⟩ := binderHead_eq eq
      cases typeInput
      obtain ⟨_, rhsEq⟩ := typeRead.deterministic otherType
      cases (List.cons.inj rhsEq).2
      exact (otherValue.disjointCall callRead).elim
    · deny_statement eq
  | directCall callRead => cases callRead; deny_statement eq
  | tupleBind _ patternRead _ _ => cases patternRead; deny_statement eq
  | _ => deny_statement eq

theorem tupleBind (checked : pattern.valid scope annotation (first :: second :: types))
    (patternRead : TuplePatternReads input pattern more)
    (annotationRead : TupleAnnotationReads scope more annotation rhs)
    (valueRead : ExprReads scope 0 rhs (value : Expr scope (tupleType (first :: second :: types))) (semicolon :: rest))
    (other : StmtReads result scope (letKeyword :: input) b suffix) :
    (⟨_, .tupleBind pattern annotation checked value⟩ : Statement result scope) = b ∧ rest = suffix := by
  cases patternRead
  generalize eq : (letKeyword :: openParen :: _) = tokens at other
  cases other with
  | tupleBind _ otherPattern otherAnnotation otherValue =>
    cases (List.cons.inj eq).2
    obtain ⟨rfl, rfl⟩ := TuplePatternReads.deterministic (.tuple (by assumption) (by assumption) (by assumption)) otherPattern
    obtain ⟨rfl, rfl⟩ := annotationRead.deterministic otherAnnotation
    obtain ⟨same, suffix⟩ := valueRead.deterministic otherValue
    have sameType := tupleType_injective (congrArg Sigma.fst same)
    cases sameType
    cases same
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  | directCall callRead =>
    cases callRead
    rename_i call _ _
    exact (callNotReserved call "let" (List.Mem.head _) eq.symm).elim
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

theorem letMutableValue (name : Identifier) (ordinary : ordinaryLocal name)
    (valueRead : ExprReads scope 0 input (value : Expr scope type) (semicolon :: rest))
    (other : StmtReads result scope (letKeyword :: keyword "mut" :: .word name.val :: assignment :: input) b suffix) :
    (⟨_, .letMutableValue name ordinary value⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (letKeyword :: keyword "mut" :: Token.word name.val :: assignment :: input) = tokens at other
  cases other with
  | letMutableValue otherName _ otherValue =>
    obtain ⟨nameEq, rhsEq⟩ := binderHead_eq (List.cons.inj eq).2
    cases nameEq
    cases rhsEq
    obtain ⟨same, suffix⟩ := valueRead.deterministic otherValue
    cases same
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  | directCall callRead => cases callRead; deny_statement eq
  | tupleBind _ patternRead _ _ => cases patternRead; deny_statement eq
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

theorem letOption (mutable : Bool) (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
    (carrier : Identifier) (resolved : scope.carrierCount carrier = some count)
    (typeRead : TypeReads scope input (.indexOption carrier count) (assignment :: rhs))
    (valueRead : OptionInitializerReads scope count rhs value (semicolon :: rest))
    (other : StmtReads result scope (optionLetHead mutable name ++ input) b suffix) :
    (⟨_, .letOption mutable name ordinary carrier resolved value⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (optionLetHead mutable name ++ input) = tokens at other
  cases other with
  | letOption otherMutable otherName otherOrdinary otherCarrier otherResolved otherType otherValue =>
    have sameHead := optionBindingHead_eq ordinary.1 otherOrdinary.1 eq
    obtain ⟨rfl, rfl, rfl⟩ := sameHead
    obtain ⟨sameType, rhsEq⟩ := typeRead.deterministic otherType
    injection sameType with hCarrier hCount
    cases hCarrier
    cases hCount
    cases (List.cons.inj rhsEq).2
    obtain ⟨rfl, suffix⟩ := valueRead.deterministic otherValue
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  | letMutable _ _ _ _ _ otherType otherValue =>
    cases mutable
    · deny_statement eq
    · obtain ⟨_, rfl⟩ := binderHead_eq (List.cons.inj eq).2
      obtain ⟨_, rhsEq⟩ := typeRead.deterministic otherType
      cases (List.cons.inj rhsEq).2
      exact (valueRead.disjointExpr otherValue).elim
  | bindDirect _ _ _ _ otherType otherCall =>
    cases mutable
    · obtain ⟨_, rfl⟩ := binderHead_eq eq
      obtain ⟨_, rhsEq⟩ := typeRead.deterministic otherType
      cases (List.cons.inj rhsEq).2
      exact (valueRead.disjointCall otherCall).elim
    · deny_statement eq
  | directCall callRead => cases callRead; cases mutable <;> deny_statement eq
  | tupleBind _ patternRead _ _ => cases patternRead; cases mutable <;> deny_statement eq
  | _ => cases mutable <;> deny_statement eq

end StatementComparison

end Gabbro.Core.Ast
