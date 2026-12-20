module

public import Core.Staged.Decl.Print

@[expose] public section

namespace Gabbro.Core.Ref

/-
  Printing at text depth: a form's printed words joined by single spaces form its printed line,
  and the line split of `parseLine` reads the words back. A word fits a printed line when it is
  nonempty and free of separator characters (`WordOk`); the separator predicate is the one
  `parseLine` splits on. Printed texts are the lines joined by newlines (`printText`), and
  `elaborateText` reads a printed text back to its forms: `stripText` fixes printed texts
  (`stripText_zero_id`, by the generic arm of its matcher; the generated equation lemmas it
  references are exempted from the decision audit as definitional unfolding machinery in
  `Waechter/Dependencies`), the newline split gives the printed lines, and each printed line
  parses back to its form (`elaborateText_printText_instr`).
  Staged: this module enters the trusted base with the round trip leg, when a goal leg reads it.
-/

/-- The separator predicate of the word split in `parseLine`. -/
def wordSep (c : Char) : Bool :=
  !(c.isAlphanum || c == '_' || (127 < c.toNat && c.toNat ≠ 160))

/-- A word fit for a printed line: nonempty, and no character of it is a separator. -/
def WordOk (w : List Char) : Prop :=
  w ≠ [] ∧ ∀ c ∈ w, ¬ wordSep c

/-- The printed line of a word list: the words joined by single spaces. -/
def joinWords : List (List Char) → List Char
  | [] => []
  | w :: ws => w ++ (if ws.isEmpty then [] else ' ' :: joinWords ws)

/-- A form fit for a printed line: printable, and every word of its printed form is a word. -/
def StmtTextOk (s : Stmt) : Prop :=
  StmtPrintable s ∧ ∀ w ∈ printStmt s, WordOk w

/-- One step of the fold behind `splitChars`, named so the lemmas in `Proofs/Decl/PrintTextTheorems` rewrite at one
shape. -/
def splitStep (sep : Char → Bool) (ch : Char) (acc : List (List Char)) : List (List Char) :=
  if sep ch then [] :: acc else
    match acc with
    | [] => [[ch]]
    | w :: ws => (ch :: w) :: ws

/-- The lines of a printed text joined by single newlines. -/
def joinLines : List (List Char) → List Char
  | [] => []
  | l :: ls => l ++ (if ls.isEmpty then [] else '\n' :: joinLines ls)

/-- The printed text of a list of forms: their printed lines joined by newlines. -/
def printText (ss : List Stmt) : String :=
  String.ofList (joinLines (ss.map fun s => joinWords (printStmt s)))

end Gabbro.Core.Ref
