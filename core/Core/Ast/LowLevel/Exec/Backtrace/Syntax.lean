module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Backtrace

open Gabbro.Core.Text

/-- Inventory L5.8 (LOW-LEVEL-SYNTAX-PLAN §4.15): read the current stack through
    the compiler-generated frame maps. The source names the destination buffer,
    a written depth and an else handler; it never names a code address. -/
inductive BacktraceForm where
  | backtrace
  deriving DecidableEq

inductive BacktraceTree : BacktraceForm → Type where
  | backtrace (into elseHandler : Identifier) (depth : Nat) : BacktraceTree .backtrace

def BacktraceTree.printPieces : BacktraceTree form → List PrintedToken
  | .backtrace into elseHandler depth =>
      [lowWord 'b' "acktrace", lowWord 'i' "nto", into.print,
        lowWord 'd' "epth", printInteger depth, lowWord 'e' "lse",
        elseHandler.print, printSemicolon]

def BacktraceTree.production : BacktraceTree form → List Token → Prop
  | .backtrace into elseHandler depth => fun tokens =>
      tokens = [keyword "backtrace", keyword "into", .word into.val,
        keyword "depth", .natural depth, keyword "else", .word elseHandler.val, semicolon]

def BacktraceParse (text : RawText) (tree : BacktraceTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : BacktraceTree form) => tree.production tokens))
    text tree

def BacktraceTree.print (tree : BacktraceTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem backtraceTree_production_print (tree : BacktraceTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel.Backtrace
