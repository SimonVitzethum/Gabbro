import Grammar
import Prog.lex
/-!
# What the tokens of a text are

The letters of a text are a function from places to numbers; behind its end `e` there is 0. A token is the longest name,
number or sign that starts at its place; blanks and comments stand between tokens.
-/
namespace Lexer
open Spec

/-- What a token is, where its letters stand and on which line. -/
structure Tok where
  kind : Int
  start : Int
  stop : Int
  line : Int

def Letter (c : Int) : Prop := (97 ≤ c ∧ c ≤ 122) ∨ (65 ≤ c ∧ c ≤ 90) ∨ c = 95
def Digit (c : Int) : Prop := 48 ≤ c ∧ c ≤ 57
def Blank (c : Int) : Prop := c = 32 ∨ c = 10 ∨ c = 9 ∨ c = 13

/-- The words with a meaning of their own. -/
def words : List (List Char × Int) := [
  (['f', 'n'], Prog.desk.FN), (['l', 'e', 't'], Prog.desk.LET), (['m', 'u', 't'], Prog.desk.MUT), (['i', 'f'], Prog.desk.IF),
  (['e', 'l', 's', 'e'], Prog.desk.ELSE), (['w', 'h', 'i', 'l', 'e'], Prog.desk.WHILE), (['f', 'o', 'r'], Prog.desk.FOR),
  (['i', 'n'], Prog.desk.IN), (['r', 'e', 't', 'u', 'r', 'n'], Prog.desk.RETURN), (['f', 'a', 'i', 'l'], Prog.desk.FAIL),
  (['b', 'r', 'e', 'a', 'k'], Prog.desk.BREAK), (['c', 'o', 'n', 't', 'i', 'n', 'u', 'e'], Prog.desk.CONTINUE),
  (['c', 'o', 'n', 's', 't'], Prog.desk.CONST), (['r', 'e', 'c', 'o', 'r', 'd'], Prog.desk.RECORD),
  (['u', 'n', 'i', 'o', 'n'], Prog.desk.UNION), (['u', 's', 'e'], Prog.desk.USE), (['p', 'u', 'b'], Prog.desk.PUB),
  (['r', 'e', 'q', 'u', 'i', 'r', 'e', 's'], Prog.desk.REQUIRES), (['e', 'n', 's', 'u', 'r', 'e', 's'], Prog.desk.ENSURES),
  (['i', 'n', 'v', 'a', 'r', 'i', 'a', 'n', 't'], Prog.desk.INVARIANT),
  (['d', 'e', 'c', 'r', 'e', 'a', 's', 'e', 's'], Prog.desk.DECREASES), (['_'], Prog.desk.UNUSED), (['a', 's'], Prog.desk.AS),
  (['m', 'a', 't', 'c', 'h'], Prog.desk.OTHER), (['d', 'e', 'f', 'e', 'r'], Prog.desk.OTHER),
  (['d', 'e', 'c', 'l', 'a', 'r', 'e'], Prog.desk.OTHER), (['c', 'o', 's', 't', 's'], Prog.desk.OTHER),
  (['u', 's', 'e', 's'], Prog.desk.OTHER), (['f', 'o', 'r', 'a', 'l', 'l'], Prog.desk.OTHER),
  (['e', 'x', 'i', 's', 't', 's'], Prog.desk.OTHER), (['o', 'l', 'd'], Prog.desk.OTHER),
  (['s', 't', 'a', 't', 'i', 'c'], Prog.desk.OTHER)]

/-- The signs. -/
def signs : List (List Char) := [
  ['.', '.', '<'], ['.', '.', '='], ['.', '.'],
  ['=', '='], ['!', '='], ['<', '='], ['>', '='], ['+', '='], ['-', '='], ['*', '='], ['/', '='],
  ['&', '&'], ['|', '|'], ['<', '<'], ['>', '>'], ['-', '>'], ['=', '>'],
  ['+', '%'], ['-', '%'], ['*', '%'], ['+', '|'], ['-', '|'], ['*', '|'],
  ['('], [')'], ['['], [']'], ['{'], ['}'], [','], [';'], [':'], ['.'], ['='], ['!'], ['<'], ['>'], ['+'], ['-'], ['*'], ['/'],
  ['%'], ['&'], ['|'], ['^'], ['~'], ['?'], ['@']]

/-- The first of these words that is there has the say. -/
def pick (p : List Char → Prop) [DecidablePred p] : List (List Char × Int) → Int
  | [] => Prog.desk.NAME
  | w :: ws => if p w.1 then w.2 else pick p ws

section
variable (b : Int → Int) (e : Int)

/-- The letters from `i` on are `s`. -/
def Spells : Int → List Char → Prop
  | _, [] => True
  | i, c :: cs => b i = c.toNat ∧ Spells (i + 1) cs

instance decSpells : (i : Int) → (s : List Char) → Decidable (Spells b i s)
  | _, [] => isTrue trivial
  | i, c :: cs => have := decSpells (i + 1) cs; inferInstanceAs (Decidable (b i = c.toNat ∧ Spells b (i + 1) cs))

/-- What the word `i ..< j` is: one with a meaning of its own, or a name. -/
def wordKind (i j : Int) : Int := pick (fun s => j - i = s.length ∧ Spells b i s) words

/-- `j` is the first place from `i` on where `P` does not hold, or the end. -/
def Run (P : Int → Prop) (i j : Int) : Prop := i ≤ j ∧ j ≤ e ∧ (∀ k, i ≤ k → k < j → P (b k)) ∧ (j < e → ¬ P (b j))

/-- From `i` on stands the rest of a quoted text up to `j`, its last quotation mark. -/
inductive Quoted (q : Int) : Int → Int → Prop
  | stop {i} : i < e → b i = q → Quoted q i (i + 1)
  | plain {i j} : i < e → b i ≠ q → b i ≠ 10 → b i ≠ 92 → Quoted q (i + 1) j → Quoted q i j
  | escaped {i j} : i + 1 < e → b i ≠ q → b i = 92 → b (i + 1) ≠ 10 → Quoted q (i + 2) j → Quoted q i j

/-- What stands between tokens. -/
inductive Between : Int → Int → Prop
  | blank {i} : i < e → Blank (b i) → Between i (i + 1)
  | comment {i j} : i < e → b i = 47 → b (i + 1) = 47 → Run b e (· ≠ 10) i j → Between i j

/-- From `i` up to `j` stands a token of this kind. -/
inductive TokAt : Int → Int → Int → Prop
  | word {i j} : i < e → Letter (b i) → Run b e (fun c => Letter c ∨ Digit c) i j → TokAt i (wordKind b i j) j
  | number {i j} : i < e → Digit (b i) → Run b e (fun c => Letter c ∨ Digit c) i j → TokAt i Prog.desk.NUMBER j
  | string {i j} : i < e → b i = 34 → Quoted b e 34 (i + 1) j → TokAt i Prog.desk.STRING j
  | letter {i j} : i < e → b i = 39 → Quoted b e 39 (i + 1) j → TokAt i Prog.desk.LETTER j
  | sign {i s} : i < e → s ∈ signs → Spells b i s → (∀ t ∈ signs, Spells b i t → t.length ≤ s.length) →
      ¬ (b i = 47 ∧ b (i + 1) = 47) → TokAt i (Grammar.code s) (i + s.length)

/-- How many lines end in `i ..< j`. -/
def ends (i j : Int) : Int := ((List.range (j - i).toNat).filter fun n : Nat => decide (b (i + n) = 10)).length

/-- The tokens from `i` on; the text starts at `a`. -/
inductive LexAt (a : Int) : Int → List Tok → Prop
  | stop {i} : e ≤ i → LexAt a i []
  | skip {i j ts} : Between b e i j → LexAt a j ts → LexAt a i ts
  | tok {i k j ts} : TokAt b e i k j → LexAt a j ts → LexAt a i (⟨k, i, j, 1 + ends b a i⟩ :: ts)
end
end Lexer
