module

public import Core.Staged.Decl.Lexeme
public import Init.Data.List.Lemmas
public import Init.Data.List.TakeDrop


/-
  Staged: this module enters the trusted base with the full text step, when a goal leg reads it.
-/
@[expose] public section

namespace Gabbro.Core.Text

/-- Longest match among the lexemes at the current position. -/
def Maximal (spelling rest : List Char) : Prop :=
  ∀ other suffix kind, spelling ++ rest = other ++ suffix → Lexeme other kind →
    other.length ≤ spelling.length

/-- A block opener cannot fall back to punctuation. A number cannot leave an
    attached word fragment. A decimal point must introduce a fraction or a range. -/
def Boundary (spelling rest : List Char) (kind : PieceKind) : Prop :=
  (∀ suffix, spelling ++ rest = '/' :: '*' :: suffix → kind = .trivia .blockComment) ∧
  (∀ n c tail, kind = .semantic (.natural n) → rest = c :: tail →
    (∀ ds, spelling ≠ '\'' :: ds) → ¬ isNamePart c) ∧
  (∀ n tail, kind = .semantic (.natural n) → rest = '.' :: tail →
    (∀ c ∈ spelling, ('0' ≤ c ∧ c ≤ '9') ∨ c = '_') → tail.head? = some '.')

/-- The source is partitioned from left to right, with no elided characters.
    The only empty stream is the one at the end of the source. -/
inductive LexedAt : Nat → RawText → List Piece → Prop where
  | endOfText (start : Nat) : LexedAt start [] []
  | next : spelling ≠ [] → Lexeme spelling kind → Maximal spelling rest →
      Boundary spelling rest kind →
      LexedAt (start + spelling.length) rest pieces →
      LexedAt start (spelling ++ rest) (⟨start, spelling, kind⟩ :: pieces)

def Lexed (text : RawText) (pieces : List Piece) : Prop := LexedAt 0 text pieces

end Gabbro.Core.Text
