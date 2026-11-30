module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ThreadSwitch

open Gabbro.Core.Text

/-- Inventory L5.7 (LOW-LEVEL-SYNTAX-PLAN §4.5): a context switch to another
    thread of the core. The saved and restored extended state is the generated
    thread-switch frame; the source names the target and its else handler. -/
inductive ThreadSwitchForm where
  | switchToThread
  deriving DecidableEq

inductive ThreadTree : ThreadSwitchForm → Type where
  | switchToThread (target elseHandler : Identifier) : ThreadTree .switchToThread

def ThreadTree.printPieces : ThreadTree form → List PrintedToken
  | .switchToThread target elseHandler =>
      [lowWord 's' "witch", lowWord 't' "o", target.print, lowWord 'e' "lse",
        elseHandler.print, printSemicolon]

def ThreadTree.production : ThreadTree form → List Token → Prop
  | .switchToThread target elseHandler => fun tokens =>
      tokens = [keyword "switch", keyword "to", .word target.val,
        keyword "else", .word elseHandler.val, semicolon]

def ThreadParse (text : RawText) (tree : ThreadTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : ThreadTree form) => tree.production tokens))
    text tree

def ThreadTree.print (tree : ThreadTree form) : RawText := PrintedToken.render tree.printPieces

theorem threadTree_production_print (tree : ThreadTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel.ThreadSwitch
