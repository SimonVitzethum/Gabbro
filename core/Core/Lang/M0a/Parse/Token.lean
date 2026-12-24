module

public import Mathlib.Data.List.Basic

/-
  The tokens of the minimal language (stage M0.0a) and the names of its refusals. The text is ASCII; a token is the
  longest one at its place; the characters 9, 10, 13 and 32 and comments separate tokens.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The name of a variable or a declaration. -/
abbrev Name := List Char

/-- The bound of a machine word. -/
abbrev wordBound : Nat := 2 ^ 64

/-- Why a text is refused. `textTooLong` is a limit of the checker of core texts, no fault of a source text. The four
    before `memoryNeeded` are limits of the stage: a form it does not have yet, a start of a context outside the first
    one, a function of a worker with more code than the room every one of them gets, and a start whose number the code
    does not fix. -/
inductive Refusal where
  | syntaxError | notInModel | overflowPossible | declarationUnused | nameTwice | nameUnknown | nameShadowed
  | typeMismatch | typeNeeded | divisionByZero | statementUnreached | invariantBroken | noMeasure | usedAfterMove
  | assignImmutable | indexUnproven | budgetExceeded | requiresUnproven | valueLeaked | assertUnproven
  | handlerFallsThrough | failureUnhandled | textTooLong | formNotBuilt | startInWorker | workerTooLong | startNotFixed
  /-- The `memory` of the domain has to be this many words; the message says it in bytes, as the text does. -/
  | memoryNeeded (words : Nat)
  /-- A lock is taken while one of no lower place in the order of locks is held. -/
  | lockOrder
  /-- A context is started or waited for while a lock is held. -/
  | waitWithLock
  deriving DecidableEq, Repr

/-- The name of a refusal as the language writes it. -/
def Refusal.name : Refusal → String
  | .syntaxError => "syntax-error"
  | .notInModel => "not-in-model"
  | .overflowPossible => "overflow-possible"
  | .declarationUnused => "declaration-unused"
  | .nameTwice => "name-twice"
  | .nameUnknown => "name-unknown"
  | .nameShadowed => "name-shadowed"
  | .typeMismatch => "type-mismatch"
  | .typeNeeded => "type-needed"
  | .divisionByZero => "division-by-zero"
  | .statementUnreached => "statement-unreached"
  | .invariantBroken => "invariant-broken"
  | .noMeasure => "no-measure"
  | .usedAfterMove => "used-after-move"
  | .assignImmutable => "assign-immutable"
  | .indexUnproven => "index-unproven"
  | .budgetExceeded => "budget-exceeded"
  | .requiresUnproven => "requires-unproven"
  | .valueLeaked => "value-leaked"
  | .assertUnproven => "assert-unproven"
  | .handlerFallsThrough => "handler-falls-through"
  | .failureUnhandled => "failure-unhandled"
  | .textTooLong => "text-too-long"
  | .formNotBuilt => "form-not-built"
  | .startInWorker => "start-in-worker"
  | .workerTooLong => "worker-too-long"
  | .startNotFixed => "start-not-fixed"
  | .memoryNeeded words => "memory-needed " ++ toString (8 * words)
  | .lockOrder => "lock-order"
  | .waitWithLock => "wait-with-lock"

/-- The result of a pass of the checker. -/
abbrev Res := Except Refusal

/-- Refuse with `r` unless `b`. -/
def need (b : Bool) (r : Refusal) : Res Unit := if b then .ok () else .error r

/-- A token: a name, a reserved word, a number, or a mark of the grammar. -/
inductive Tok where
  | ident (x : Name)
  | key (w : String)
  | int (n : Nat)
  | mark (m : String)
  deriving DecidableEq, Repr

/-- The reserved words. -/
def reserved : List String :=
  ["after", "as", "assert", "at", "backwards", "bounded", "break", "check", "const", "continue", "costs", "declare", "decreases",
   "defer", "dyn", "else", "ensures", "exists", "fail", "false", "fn", "for", "forall", "from", "if", "implement", "in",
   "interface", "invariant", "layout", "lend", "let", "loop", "match", "mut", "needs", "on", "out", "protocol", "pub",
   "record", "requires", "return", "static", "sum_of", "to", "true", "type", "uninit", "union", "use", "uses", "when",
   "while", "with"]

/-- The marks of two characters, tried before those of one. -/
def marks2 : List (Char × Char) :=
  [('=', '='), ('!', '='), ('<', '='), ('>', '='), ('&', '&'), ('+', '%'), ('-', '%'), ('*', '%'), (':', ':')]

/-- The marks of one character. -/
def marks1 : List Char :=
  [';', ':', ',', '.', '(', ')', '[', ']', '{', '}', '=', '<', '>', '*', '/', '%', '+', '-']

/-- A letter of a name. -/
def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
/-- A decimal digit. -/
def isNum (c : Char) : Bool := '0' ≤ c && c ≤ '9'
/-- A character of a name after its first. -/
def isNamePart (c : Char) : Bool := isLetter c || isNum c || c == '_'

/-- The digits of a number with single `_` between them, from the value read so far, and what follows it. -/
def readInt : Nat → List Char → Nat × List Char
  | n, [] => (n, [])
  | n, [c] => if isNum c then (10 * n + (c.toNat - 48), []) else (n, [c])
  | n, c :: d :: r =>
    if isNum c then readInt (10 * n + (c.toNat - 48)) (d :: r)
    else if c == '_' && isNum d then readInt (10 * n + (d.toNat - 48)) r
    else (n, c :: d :: r)

/-- The token of a word: a reserved word or a name. -/
def wordTok (w : List Char) : Tok :=
  if reserved.contains (String.ofList w) then .key (String.ofList w) else .ident w

/-- The tokens of a text; every step takes a character, so `fuel` characters suffice for a text of that length. -/
def lexFrom : Nat → List Char → Res (List Tok)
  | _, [] => .ok []
  | 0, _ :: _ => .error .syntaxError
  | fuel + 1, c :: r =>
    if c == ' ' || c == '\n' || c == '\t' || c == '\r' then lexFrom fuel r
    else if c == '/' && r.head? == some '/' then lexFrom fuel (r.dropWhile (· != '\n'))
    else if isLetter c then do
      let ts ← lexFrom fuel (r.dropWhile isNamePart)
      return wordTok (c :: r.takeWhile isNamePart) :: ts
    else if isNum c then do
      let v := readInt (c.toNat - 48) r
      need (v.1 < wordBound) .overflowPossible
      let ts ← lexFrom fuel v.2
      return .int v.1 :: ts
    else match r with
      | d :: r' =>
        if marks2.contains (c, d) then do
          let ts ← lexFrom fuel r'
          return .mark (String.ofList [c, d]) :: ts
        else if marks1.contains c then do
          let ts ← lexFrom fuel r
          return .mark (String.ofList [c]) :: ts
        else .error .syntaxError
      | [] => if marks1.contains c then .ok [.mark (String.ofList [c])] else .error .syntaxError

/-- The tokens of a source text. -/
def lex (text : List Char) : Res (List Tok) := do
  need (text.all fun c => c.toNat < 128) .syntaxError
  lexFrom text.length text

end Gabbro.Core.Lang.M0a
