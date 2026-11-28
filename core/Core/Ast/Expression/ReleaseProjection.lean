module

public import Core.Ast.Semantik.Runtime.Atom.Pegel
public import Core.Ast.Expression.PrintReads
public import Core.Ast.Variant.Grammar

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text
open Beobachtung

/-- The body is typed in a scope containing only the projection argument. -/
inductive ReleaseProjektionReads (lo hi : Int) :
    List Token → ReleaseProjektion → List Token → Prop where
  | liest (name : Identifier) (ordinary : ordinaryLocal name)
      (body : Expr (releaseProjektionsScope name lo hi) (.int lower upper))
      (read : ExprReads _ 0 input body (closeParen :: rest)) :
      ReleaseProjektionReads lo hi (openParen :: .word name.val :: matchArrow :: input)
        ⟨name, ordinary, (lo, hi), (lower, upper), body⟩ rest

def ReleaseProjektion.printPieces (p : ReleaseProjektion) : List PrintedToken :=
  [printOpen, p.name.print, printMatchArrow] ++ p.rumpf.printPieces ++ [printClose]

theorem ReleaseProjektionReads.consumes
    (read : ReleaseProjektionReads lo hi input p rest) : rest <:+ input := by
  cases read with
  | liest name _ _ body =>
    exact ((List.suffix_cons _ _).trans (ExprReads.consumes body)).trans
      (List.suffix_append [openParen, .word name.val, matchArrow] _)

theorem ReleaseProjektionReads.deterministic (left : ReleaseProjektionReads lo hi input p rest)
    (right : ReleaseProjektionReads lo hi input q other) : p = q ∧ rest = other := by
  cases left with
  | liest name ordinary body read =>
    generalize same : (openParen :: .word name.val :: matchArrow :: _) = tokens at right
    cases right with
    | liest nextName nextOrdinary nextBody nextRead =>
      have tail := (List.cons.inj same).2
      have binder := Subtype.ext (Token.word.inj (List.cons.inj tail).1)
      cases binder
      have sameInput := (List.cons.inj (List.cons.inj tail).2).2
      cases sameInput
      obtain ⟨expression, suffix⟩ := ExprReads.deterministic read nextRead
      have types := congrArg Sigma.fst expression
      injection types with lowEq highEq
      cases lowEq
      cases highEq
      cases expression
      exact ⟨rfl, (List.cons.inj suffix).2⟩

theorem ReleaseProjektion.printReads (p : ReleaseProjektion) :
    ReleaseProjektionReads p.eingang.1 p.eingang.2 (p.printPieces.map PrintedToken.value ++ rest) p rest := by
  rcases p with ⟨name, ordinary, ⟨lo, hi⟩, ⟨lower, upper⟩, body⟩
  have read := body.printReads (minimum := 0) (rest := closeParen :: rest) noOperatorAtClose
  simpa only [ReleaseProjektion.printPieces, Expr.printTokens, List.map_append,
    List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
    (show printOpen.value = openParen from rfl), (show printMatchArrow.value = matchArrow from rfl),
    (show printClose.value = closeParen from rfl), (show name.print.value = .word name.val from rfl)] using
    (ReleaseProjektionReads.liest name ordinary body read)

end Gabbro.Core.Ast
