module

public import Core.Trusted.Decl.Ast
public import Core.Trusted.Decl.TextWords

/-
  The trusted elaboration of a program text: the skeleton reading the goal states. This is a definition
  of the language model, not a compiler: nothing here executes, it fixes what the words of a text mean
  as instructions, in the model's own general terms (the machines A, B and S are free of any particular
  language). Each program line after the header parses to the form its head word names (`parseLine`)
  and elaborates under that form's rule (`elaborateStmt`), at the address of its raw line
  (`EntryBound` already reads entry addresses as line numbers). What a word means in the full surface
  syntax — named registers bound and scoped, expressions, the forms of `SYNTAX.md` — elaborates to
  this skeleton by the text step that comes with the language (M1 in `PERFECT-MODEL` §8: tokens, the
  parse framework and the inventory); the trusted base states here only that the model's elaboration
  is this decoding of the whole text, so no model decodes witnesses apart from it. A line whose head
  word names no form, or whose operands do not parse, decodes to no instruction at its address; a
  text carrying an effect line or an entry line that does not decode is refused by the checker, since
  `SiteReached` and `EntryBound` could not be met for it. An allocation's size operand elaborates to a
  register index and also gives the layout extent (`rawLayout` of that index; a decimal word is the
  index itself); a skeleton program loads that extent into the register first, and the checker refuses
  those that do not, as with the rowsHold combinations.
  Declared entries count lines of the whole text from `0` (`entriesOfText`), and `elaborateText`
  addresses instructions by that same raw line, header lines included (they decode to no instruction).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Decode one program line: parse it to its form, then elaborate the form under the register-name
    allocation of the text. -/
def decodeLine (names : List (List Char)) (line : List Char) : Option Instr :=
  (parseLine line).map (elaborateStmt names)

/-- The trusted elaboration of a program text: each program line after the header decodes at the
    address of its raw line, and a context starts at its declared entry line, or at `0` where none is
    declared. -/
def elaborateText (text : String) : Code where
  instr := fun pc =>
    (splitCharsAll (· == '\n') (stripText 0 text.toList))[pc]?.bind (decodeLine (regNames text))
  entry := fun c => ((entriesOfText text).find? (fun e => e.1 == c)).map Prod.snd |>.getD 0

end Gabbro.Core.Ref
