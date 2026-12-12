module

public import Core.Trusted.Decl.Form

/-
  The trusted elaboration of a program text, the reading the goal states (PERFECT-MODEL §8.7): the text is
  read into the forms of its lines (`lineForms`), each line elaborates to its fragment, and the fragments
  are placed one after another (`placed`): instruction forms, assignments of expressions, and the lines
  of blocks (`if`, `else`, `while`, `end`). A context starts at the address of its declared entry line.
  This is a definition of the language model, not a compiler: nothing here executes, it fixes what a text
  means as code, and the goal states that the model's elaboration is this one, so no model decodes
  witnesses apart from it. A line that does not read as a form takes one address with no instruction; a
  text with such a line, an unclosed block or an entry that does not reach an instruction is refused by
  the checker (`WellFormedText`, `EntryBound`). An allocation's size operand elaborates to a register index
  and also gives the layout extent (`rawLayout` of that index).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Decode one program line as an instruction form: parse it to its form, then elaborate the form under
    the register-name allocation of the text. -/
def decodeLine (names : List (List Char)) (line : List Char) : Option Instr :=
  (parseLine line).map (elaborateStmt names)

/-- The trusted elaboration of a program text: the placed fragments of its lines, and every context starting
    at the address of its declared entry line, or of the first program line where none is declared. -/
def elaborateText (text : String) : Code where
  instr := fun pc => ((placed text)[pc]?).bind Prod.fst
  entry := fun c => addrOfText text (((entriesOfText text).find? (fun e => e.1 == c)).map Prod.snd |>.getD (headerLen text))

end Gabbro.Core.Ref
