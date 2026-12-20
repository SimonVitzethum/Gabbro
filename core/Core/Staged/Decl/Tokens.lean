module

public import Core.Staged.Decl.Lexed

/-
  The raw text of a program, read through the lexical layer (PERFECT-MODEL §8, M1): the lexical
  judgment `Lexed` partitions a text into pieces (tokens and trivia, `Core.Staged.Decl.Lexed`), each piece
  carrying the scalar offset it starts at. This file adds the two readings the parse framework builds
  on: the (line, column) a scalar offset sits at, and the canonicalisation relation of the round
  trip — two texts are the same modulo trivia when they lex to the same semantic tokens.
  Staged: this module enters the trusted base with the full text step, when a goal leg reads it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Text

/-- The semantic tokens of a piece list, trivia dropped: what a parse reads. -/
def tokensOf (pieces : List Piece) : List Token :=
  (semanticTokens pieces).map LocatedToken.value

/-- Two raw texts tokenise to the same semantic tokens: they differ only in trivia (and in spellings
    that decode to the same values). The canonicalisation relation of the round trip. -/
def SameTokens (a b : RawText) : Prop :=
  ∃ pa pb, Lexed a pa ∧ Lexed b pb ∧ tokensOf pa = tokensOf pb

end Gabbro.Core.Ref
