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
  | '\\' :: c :: rest => '\\' :: c :: lexStringBody rest
  | c :: rest => c :: lexStringBody rest

/-- The body of a block comment after its opening `/*`: characters up to and including the first
    closing `*/`. -/
def lexBlockBody : List Char → List Char
  | [] => []
  | '*' :: '/' :: _ => ['*', '/']
  | c :: rest => c :: lexBlockBody rest

def lexPieces : Nat → Nat → List Char → List Piece
  | _, _, [] => []
  | line, col, cs@(ch :: rest) =>
    if ch == '\n' then
      .trivia ['\n'] ⟨line, col, 1⟩ :: lexPieces (line + 1) 0 rest
    else if ch == '/' && rest.head? == some '/' then
      let run := cs.takeWhile (· != '\n')
      .trivia run ⟨line, col, run.length⟩ :: lexPieces line (col + run.length) (cs.drop run.length)
    else if ch == '/' && rest.head? == some '*' then
      let body := lexBlockBody (cs.drop 2)
      let all := ['/', '*'] ++ body
      .trivia all ⟨line, col, all.length⟩ :: lexPieces line (col + all.length) (cs.drop all.length)
    else if ch.isWhitespace then
      let run := (ch :: rest).takeWhile (fun c => c.isWhitespace && c != '\n')
      .trivia run ⟨line, col, run.length⟩ :: lexPieces line (col + run.length) ((ch :: rest).drop run.length)
    else if ch == '"' then
      let body := lexStringBody rest
      .tok ⟨.string, '"' :: body ++ ['"'], ⟨line, col, body.length + 2⟩⟩ ::
        lexPieces line (col + body.length + 2) (rest.drop body.length).drop 1
    else if ch.isDigit then
      let run := (ch :: rest).takeWhile (·.isDigit)
      .tok ⟨.number, run, ⟨line, col, run.length⟩⟩ ::
        lexPieces line (col + run.length) ((ch :: rest).drop run.length)
    else if isWordChar ch then
      let run := (ch :: rest).takeWhile isWordChar
      .tok ⟨.word, run, ⟨line, col, run.length⟩⟩ ::
        lexPieces line (col + run.length) ((ch :: rest).drop run.length)
    else
      .tok ⟨.punct, [ch], ⟨line, col, 1⟩⟩ :: lexPieces line (col + 1) rest
termination_by _ _ cs => cs.length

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
