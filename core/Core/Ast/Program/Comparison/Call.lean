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

theorem directCall (call : DirectCall scope)
    (argsRead : ArgsRead scope input call.args (semicolon :: rest))
    (other : StmtReads result scope (.word call.name.val :: openParen :: input) b suffix) :
    (⟨scope, .directCall call⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (Token.word call.name.val :: openParen :: input) = tokens at other
  cases other with
  | directCall otherCall =>
    cases eq
    obtain ⟨rfl, suffix⟩ := CallReads.deterministic (.applied call argsRead) otherCall
    exact ⟨rfl, (List.cons.inj suffix).2⟩
  | ret _ _ _ => exact (callNotReserved call "return" (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) eq).elim
  | retVoid _ => exact (callNotReserved call "return" (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) eq).elim
  | retOption _ _ => exact (callNotReserved call "return" (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) eq).elim
  | ite _ _ _ => exact (callNotReserved call "if" (List.Mem.tail _ (List.Mem.head _)) eq).elim
  | whileBounded _ _ _ _ _ _ _ => exact (callNotReserved call "while" (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) eq).elim
  | forever _ _ _ => exact (callNotReserved call "forever" foreverReserved eq).elim
  | access _ => exact (callNotReserved call "mem" memReserved eq).elim
  | variantMatch _ _ => exact (callNotReserved call "match" (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) eq).elim
  | tupleBind _ _ _ _ => exact (callNotReserved call "let" (List.Mem.head _) eq).elim
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

end StatementComparison

end Gabbro.Core.Ast
