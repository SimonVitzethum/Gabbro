module

public import Core.Ast.Program.StatementGrammar
public import Core.Ast.Expression.PrintReads

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

theorem SignedReads.consumes (read : SignedReads input number rest) : rest <:+ input := by
  cases read
  · exact List.suffix_cons _ _
  · exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)

theorem NarrowFailureReads.consumes {failure : NarrowFailure result scope}
    (read : NarrowFailureReads result scope input failure rest) :
    rest <:+ input := by
  cases read with
  | void => exact List.suffix_append [openBrace, returnKeyword, semicolon, closeBrace] _
  | value _ _ valueRead =>
    exact ((List.suffix_append [semicolon, closeBrace] _).trans valueRead.consumes).trans
      (List.suffix_append [openBrace, returnKeyword] _)

theorem NarrowFailureReads.deterministic
    {a b : NarrowFailure result scope}
    (first : NarrowFailureReads result scope input a rest)
    (second : NarrowFailureReads result scope input b suffix) : a = b ∧ rest = suffix := by
  cases first with
  | void declared =>
    cases second with
    | void => exact ⟨rfl, rfl⟩
    | value other _ _ => cases declared.symm.trans other
  | value declared fits read =>
    cases second with
    | void other => cases other.symm.trans declared
    | value other otherFits otherRead =>
      cases declared
      cases Option.some.inj other
      obtain ⟨same, tails⟩ := read.deterministic otherRead
      cases same
      exact ⟨rfl, (List.cons.inj (List.cons.inj tails).2).2⟩

def NarrowFailure.printPieces : NarrowFailure result scope → List PrintedToken
  | .void _ => [printOpenBrace, returnName.print, printSemicolon, printCloseBrace]
  | .value _ payload _ =>
    [printOpenBrace, returnName.print] ++ payload.printPieces ++ [printSemicolon, printCloseBrace]

theorem NarrowFailure.printReads (failure : NarrowFailure result scope) (rest : List Token) :
    NarrowFailureReads result scope (failure.printPieces.map PrintedToken.value ++ rest) failure rest := by
  cases failure with
  | void declared => exact .void declared
  | value declared payload fits =>
    have read := payload.printReads (minimum := 0) (rest := semicolon :: closeBrace :: rest)
      noOperatorAtSemicolon
    have head : printOpenBrace.value = openBrace := rfl
    have exit : returnName.print.value = returnKeyword := rfl
    have semi : printSemicolon.value = semicolon := rfl
    have tail : printCloseBrace.value = closeBrace := rfl
    simpa only [NarrowFailure.printPieces, Expr.printTokens, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc, head, exit, semi, tail] using
      (NarrowFailureReads.value declared fits read)

theorem SignedReads.print (number : Int) (rest : List Token) :
    SignedReads ((signedPieces number).map PrintedToken.value ++ rest) number rest := by
  unfold signedPieces
  by_cases negative : number < 0
  · simp only [if_pos negative, List.map_cons, List.map_nil, Arith.print_value]
    change SignedReads (minus :: .natural number.natAbs :: rest) number rest
    have spelling : number = -(number.natAbs : Int) := by
      have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt negative)
      omega
    exact Eq.mp (congrArg (fun value => SignedReads (minus :: .natural number.natAbs :: rest) value rest)
      spelling.symm) .negative
  · simp only [if_neg negative, List.map_cons, List.map_nil]
    change SignedReads (.natural number.natAbs :: rest) number rest
    have spelling := Int.eq_natAbs_of_nonneg (show 0 ≤ number by omega)
    exact Eq.mp (congrArg (fun value => SignedReads (.natural number.natAbs :: rest) value rest)
      spelling.symm) .positive

end Gabbro.Core.Ast
