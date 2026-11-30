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

theorem retVoid (declared : result = none)
    (other : StmtReads result scope (returnKeyword :: semicolon :: rest) b suffix) :
    (⟨scope, .retVoid declared⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (returnKeyword :: semicolon :: rest) = tokens at other
  cases other with
  | retVoid _ => exact ⟨rfl, (List.cons.inj (List.cons.inj eq).2).2⟩
  | ret otherDeclared _ _ => exact (by cases (declared.symm.trans otherDeclared))
  | retOption otherDeclared _ => exact (by cases (declared.symm.trans otherDeclared))
  | directCall callRead => cases callRead; deny_statement eq
  | tupleBind _ patternRead _ _ => cases patternRead; deny_statement eq
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

theorem retOption (declared : result = some (indexOptionType count))
    (valueRead : OptionInitializerReads scope count input value (semicolon :: rest))
    (other : StmtReads result scope (returnKeyword :: input) b suffix) :
    (⟨scope, .retOption declared value⟩ : Statement result scope) = b ∧ rest = suffix := by
  cases declared
  rcases other.ret_inversion with ⟨_, _, _, exprRead, _⟩ | (⟨_, otherDeclared, _, otherValue, rfl⟩ | assignment)
  · exact (valueRead.disjointExpr exprRead).elim
  · have sameCount := indexOptionType_injective (Option.some.inj otherDeclared)
    cases sameCount
    obtain ⟨rfl, suffix⟩ := valueRead.deterministic otherValue
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  · rcases assignment with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases valueRead

end StatementComparison

end Gabbro.Core.Ast
