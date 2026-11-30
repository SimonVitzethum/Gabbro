module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerCore

open Gabbro.Core.Text

/-- Inventory L5.5: a per-core storage declaration. The compiler keeps the
    per-core base in the target's own register; the declaration names storage
    that has one instance per core, never a raw address. -/
inductive PerCoreForm where
  | declare
  deriving DecidableEq

/-- The name and byte count are resolved by the arrival scope; the refusal
    handler is mandatory, so a repeated declaration takes an explicit channel. -/
inductive PerCoreTree : PerCoreForm → Type where
  | declare (name : Identifier) (bytes : Nat) (elseHandler : Identifier) :
      PerCoreTree .declare

def PerCoreTree.printPieces : PerCoreTree form → List PrintedToken
  | .declare name bytes elseHandler =>
      [lowWord 'p' "er", lowWord 'c' "ore", name.print, lowWord 'b' "ytes",
        printInteger bytes, lowWord 'e' "lse", elseHandler.print, printSemicolon]

def PerCoreTree.production : PerCoreTree form → List Token → Prop
  | .declare name bytes elseHandler => fun tokens =>
      tokens = [keyword "per", keyword "core", .word name.val, keyword "bytes",
        .natural bytes, keyword "else", .word elseHandler.val, semicolon]

def PerCoreParse (text : RawText) (tree : PerCoreTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : PerCoreTree form) => tree.production tokens))
    text tree

def PerCoreTree.print (tree : PerCoreTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem perCore_production_print (tree : PerCoreTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel.PerCore
