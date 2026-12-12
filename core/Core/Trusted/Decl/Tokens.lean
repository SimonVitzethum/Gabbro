module

public import Core.Trusted.Decl.Text

/-
  The raw text of a program, tokenised with source spans and trivia (PERFECT-MODEL §8, M1): every
  character of the text is in exactly one piece — a token or a trivia chunk (whitespace or a comment) —
  with the line and column it starts at. Two texts that differ only in trivia (whitespace and comments)
  have the same canonical form, the tokens joined by single spaces; parsing and printing round-trip
  modulo that relation. Which token sequences are programs is the parse framework's business, built on
  this tokenisation; the words here are read with the same splitting the skeleton reading uses.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A source span: the line and column a piece starts at, and its length in characters. -/
structure Span where
  line : Nat
  col : Nat
  len : Nat
  deriving DecidableEq

/-- What a token is, before any parse framework reads it. -/
inductive TokKind where
  | word | number | string | punct
  deriving DecidableEq

/-- A token with its source span. -/
structure Tok where
  kind : TokKind
  text : List Char
  span : Span
  deriving DecidableEq

/-- A piece of the raw text: a token, or trivia (whitespace or a comment) with its span. -/
inductive Piece where
  | tok (t : Tok)
  | trivia (cs : List Char) (span : Span)
  deriving DecidableEq

/-- The text of a piece. -/
def Piece.text : Piece → List Char
  | .tok t => t.text
  | .trivia cs _ => cs

def isWordChar (ch : Char) : Bool :=
  ch.isAlphanum || ch == '_' || (127 < ch.toNat && ch.toNat ≠ 160)

/-- The body of a string literal after its opening quote: characters up to the closing quote, with
    a backslash escape keeping the next character. -/
def lexStringBody : List Char → List Char
  | [] => []
  | '"' :: _ => []
  | '\n' :: _ => []
  | '\\' :: c :: rest => '\\' :: c :: lexStringBody rest
  | '\\' :: [] => ['\\']
  | c :: rest => c :: lexStringBody rest

/-- The body of a block comment after its opening `/*`: characters up to and including the first
    closing `*/`. -/
def lexBlockBody : List Char → List Char
  | [] => []
  | '*' :: '/' :: _ => ['*', '/']
  | c :: rest => c :: lexBlockBody rest

/-- The line and column after a piece of text: each newline starts a new line at column zero,
    every other character advances the column by one. -/
def advancePos (line col : Nat) (cs : List Char) : Nat × Nat :=
  cs.foldl (fun a ch => if ch == '\n' then (a.1 + 1, 0) else (a.1, a.2 + 1)) (line, col)

def lexPiecesF : Nat → Nat → Nat → List Char → List Piece
  | 0, _, _, _ => []
  | _, _, _, [] => []
  | fuel + 1, line, col, cs@(ch :: rest) =>
    if ch == '\n' then
      .trivia ['\n'] ⟨line, col, 1⟩ :: lexPiecesF fuel (line + 1) 0 rest
    else if ch == '/' && rest.head? == some '/' then
      let run := cs.takeWhile (· != '\n')
      .trivia run ⟨line, col, run.length⟩ ::
        lexPiecesF fuel (advancePos line col run).1 (advancePos line col run).2 (cs.drop run.length)
    else if ch == '/' && rest.head? == some '*' then
      let body := lexBlockBody (cs.drop 2)
      let all := ['/', '*'] ++ body
      .trivia all ⟨line, col, all.length⟩ ::
        lexPiecesF fuel (advancePos line col all).1 (advancePos line col all).2 (cs.drop all.length)
    else if ch.isWhitespace then
      let run := (ch :: rest).takeWhile (fun c => c.isWhitespace && c != '\n')
      .trivia run ⟨line, col, run.length⟩ ::
        lexPiecesF fuel (advancePos line col run).1 (advancePos line col run).2 ((ch :: rest).drop run.length)
    else if ch == '"' then
      let body := lexStringBody rest
      let after := rest.drop body.length
      let quoted := after.head? == some '"'
      let txt := '"' :: body ++ (if quoted then ['"'] else [])
      .tok ⟨.string, txt, ⟨line, col, txt.length⟩⟩ ::
        lexPiecesF fuel (advancePos line col txt).1 (advancePos line col txt).2
          (after.drop (if quoted then 1 else 0))
    else if ch.isDigit then
      let run := (ch :: rest).takeWhile (·.isDigit)
      .tok ⟨.number, run, ⟨line, col, run.length⟩⟩ ::
        lexPiecesF fuel (advancePos line col run).1 (advancePos line col run).2 ((ch :: rest).drop run.length)
    else if isWordChar ch then
      let run := (ch :: rest).takeWhile isWordChar
      .tok ⟨.word, run, ⟨line, col, run.length⟩⟩ ::
        lexPiecesF fuel (advancePos line col run).1 (advancePos line col run).2 ((ch :: rest).drop run.length)
    else
      .tok ⟨.punct, [ch], ⟨line, col, 1⟩⟩ :: lexPiecesF fuel (advancePos line col [ch]).1
        (advancePos line col [ch]).2 rest

/-- The pieces of a raw text, from line and column `0`. The fuel is the text length, ample for one
    piece per character at worst. -/
def lexPieces (line col : Nat) (cs : List Char) : List Piece := lexPiecesF cs.length line col cs

/-- The pieces of a raw text, from line and column `0`. -/
def tokenize (cs : List Char) : List Piece := lexPieces 0 0 cs

/-- The canonical form of a text: its tokens joined by single spaces, trivia dropped. -/
def canonForm (cs : List Char) : List Char :=
  ((tokenize cs).filterMap fun p => match p with
    | .tok t => some t.text
    | .trivia _ _ => none).foldl (fun acc w => match acc with
    | [] => w
    | _ => acc ++ [' '] ++ w) []

end Gabbro.Core.Ref
