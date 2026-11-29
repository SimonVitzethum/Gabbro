module

public import Core.Ast.Program.StatementPrefixes
public import Core.Ast.Program.Access.Comparison
public import Core.Ast.Aggregate.InternalState.NarrowGrammar

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

namespace StatementComparison

private def startsWithNarrow : List Token → Bool
  | .word spelling :: _ => decide (spelling = "narrow".toList)
  | _ => false

private def secondIsWord : List Token → Bool
  | _ :: .word _ :: _ => true
  | _ => false

theorem narrowElse (source : Local scope (.int lo hi)) (visible : source.visible)
    (publicSource : source.binding.secret = false) (ordered : lower ≤ upper)
    {failure : NarrowFailure result scope}
    (lowerRead : SignedReads bounds lower (closedRange :: upperInput))
    (upperRead : SignedReads upperInput upper (elseKeyword :: failureInput))
    (failureRead : NarrowFailureReads result scope failureInput failure rest)
    (other : StmtReads result scope
      (keyword "narrow" :: .word source.binding.name.val :: keyword "to" :: bounds) b suffix) :
    (⟨_, .narrowElse source visible publicSource lower upper ordered failure⟩ :
      Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "narrow" :: Token.word source.binding.name.val :: keyword "to" :: bounds) =
    tokens at other
  cases other with
  | narrowElse otherSource otherVisible _ _ otherLower otherUpper otherFailure =>
    have head := (List.cons.inj eq).2
    have sourceEq := Local.visible_unique source otherSource visible otherVisible
      (Token.word.inj (List.cons.inj head).1)
    have inputs := (List.cons.inj (List.cons.inj head).2).2
    cases sourceEq
    cases inputs
    obtain ⟨rfl, sameUpper⟩ := lowerRead.deterministic otherLower
    cases (List.cons.inj sameUpper).2
    obtain ⟨rfl, sameFailure⟩ := upperRead.deterministic otherUpper
    cases (List.cons.inj sameFailure).2
    obtain ⟨rfl, rfl⟩ := failureRead.deterministic otherFailure
    exact ⟨rfl, rfl⟩
  | assignVar | assignField =>
    exact (Bool.false_ne_true (congrArg secondIsWord eq.symm)).elim
  | directCall callRead =>
    cases callRead
    exact (Bool.false_ne_true (congrArg secondIsWord eq.symm)).elim
  | letOption mutable _ _ _ _ _ _ =>
    cases mutable <;> exact (Bool.false_ne_true (congrArg startsWithNarrow eq.symm)).elim
  | _ => exact (Bool.false_ne_true (congrArg startsWithNarrow eq.symm)).elim

end StatementComparison

end Gabbro.Core.Ast
