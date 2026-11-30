module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CoreId

open Gabbro.Core.Text

/-- Inventory L5.6: reading the identity of the acting core. The compiler keeps
    the per-core base in the target's own register; this form reads the stable
    core number, never a raw register or address. -/
inductive CoreIdForm where
  | read
  deriving DecidableEq

/-- The destination and the refusal handler are resolved by the arrival scope.
    A read outside the context's core range takes the else channel. -/
inductive CoreIdTree : CoreIdForm → Type where
  | read (destination : Identifier) (elseHandler : Identifier) : CoreIdTree .read

def CoreIdTree.printPieces : CoreIdTree form → List PrintedToken
  | .read destination elseHandler =>
      [letName.print, destination.print, printAssignment, lowWord 'c' "ore", printDot,
        lowWord 'i' "d", printOpen, printClose, lowWord 'e' "lse", elseHandler.print,
        printSemicolon]

def CoreIdTree.production : CoreIdTree form → List Token → Prop
  | .read destination elseHandler => fun tokens =>
      tokens = [letKeyword, .word destination.val, assignment, keyword "core", dot,
        keyword "id", openParen, closeParen, keyword "else", .word elseHandler.val, semicolon]

def CoreIdParse (text : RawText) (tree : CoreIdTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : CoreIdTree form) => tree.production tokens))
    text tree

def CoreIdTree.print (tree : CoreIdTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem coreId_production_print (tree : CoreIdTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel.CoreId
