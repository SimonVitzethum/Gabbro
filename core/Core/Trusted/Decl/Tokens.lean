module

public import Core.Trusted.Decl.Lexed

/-
  The raw text of a program, read through the lexical layer (PERFECT-MODEL §8, M1): the lexical
  judgment `Lexed` partitions a text into pieces (tokens and trivia, `Core.Trusted.Decl.Lexed`), each piece
  carrying the scalar offset it starts at. This file adds the two readings the parse framework builds
  on: the (line, column) a scalar offset sits at, and the canonicalisation relation of the round
  trip — two texts are the same modulo trivia when they lex to the same semantic tokens.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Text

/-- The line and column of the scalar offset `offset` in `text`: how many newlines precede it, and
    the characters since the last one. -/
def lineColAt (text : RawText) (offset : Nat) : Nat × Nat :=
  (text.take offset).foldl (fun a ch => if ch == '\n' then (a.1 + 1, 0) else (a.1, a.2 + 1)) (0, 0)

/-- The semantic tokens of a piece list, trivia dropped: what a parse reads. -/
def tokensOf (pieces : List Piece) : List Token :=
  (semanticTokens pieces).map LocatedToken.value

/-- Two raw texts tokenise to the same semantic tokens: they differ only in trivia (and in spellings
    that decode to the same values). The canonicalisation relation of the round trip. -/
def SameTokens (a b : RawText) : Prop :=
  ∃ pa pb, Lexed a pa ∧ Lexed b pb ∧ tokensOf pa = tokensOf pb

theorem SameTokens.symm {a b : RawText} (h : SameTokens a b) : SameTokens b a := by
  obtain ⟨pa, pb, ha, hb, htok⟩ := h
  exact ⟨pb, pa, hb, ha, htok.symm⟩

theorem SameTokens.refl_of_lexed {a : RawText} (h : ∃ pieces, Lexed a pieces) : SameTokens a a := by
  obtain ⟨pieces, hp⟩ := h
  exact ⟨pieces, pieces, hp, hp, rfl⟩

end Gabbro.Core.Ref
