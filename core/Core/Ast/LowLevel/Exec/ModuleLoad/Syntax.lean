module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text

/-- Run-time module forms (§4.9): loading, unloading, live update and re-randomisation of code.
    Each form has an explicit failure name; none of them can halt the program. -/
inductive ModuleForm where
  | loadModule
  | unloadModule
  | updateModule
  | rerandomizeCode
  deriving DecidableEq

/-- Leaves of the run-time module sub-tree. Handles are ordinary identifiers; the data they hold
    is a linear resource of the module state, never an address. -/
inductive ModuleTree : ModuleForm → Type where
  /-- `let h = load module bytes as I on cores K else malformed;` -/
  | loadModule (destination bytes «interface» cores malformed : Identifier) : ModuleTree .loadModule
  /-- `unload h else busy;` -/
  | unloadModule (handle busy : Identifier) : ModuleTree .unloadModule
  /-- `update module h to bytes with migrate else kept;` -/
  | updateModule (handle bytes migrate kept : Identifier) : ModuleTree .updateModule
  /-- `rerandomize code with seed from s else busy;` -/
  | rerandomizeCode (seed busy : Identifier) : ModuleTree .rerandomizeCode

def ModuleTree.printPieces : ModuleTree form → List PrintedToken
  | .loadModule destination bytes «interface» cores malformed =>
      [letName.print, destination.print, printAssignment, lowWord 'l' "oad", lowWord 'm' "odule",
        bytes.print, lowWord 'a' "s", «interface».print, lowWord 'o' "n", lowWord 'c' "ores",
        cores.print, lowWord 'e' "lse", malformed.print, printSemicolon]
  | .unloadModule handle busy =>
      [lowWord 'u' "nload", handle.print, lowWord 'e' "lse", busy.print, printSemicolon]
  | .updateModule handle bytes migrate kept =>
      [lowWord 'u' "pdate", lowWord 'm' "odule", handle.print, lowWord 't' "o", bytes.print,
        lowWord 'w' "ith", migrate.print, lowWord 'e' "lse", kept.print, printSemicolon]
  | .rerandomizeCode seed busy =>
      [lowWord 'r' "erandomize", lowWord 'c' "ode", lowWord 'w' "ith", lowWord 's' "eed",
        lowWord 'f' "rom", seed.print, lowWord 'e' "lse", busy.print, printSemicolon]

/-- Exact productions over canonical tokens; every operand is a named source identifier. -/
def ModuleTree.production : ModuleTree form → List Token → Prop
  | .loadModule destination bytes «interface» cores malformed => fun tokens =>
      tokens = [keyword "let", .word destination.val, assignment, keyword "load", keyword "module",
        .word bytes.val, keyword "as", .word «interface».val, keyword "on", keyword "cores",
        .word cores.val, keyword "else", .word malformed.val, semicolon]
  | .unloadModule handle busy => fun tokens =>
      tokens = [keyword "unload", .word handle.val, keyword "else", .word busy.val, semicolon]
  | .updateModule handle bytes migrate kept => fun tokens =>
      tokens = [keyword "update", keyword "module", .word handle.val, keyword "to",
        .word bytes.val, keyword "with", .word migrate.val, keyword "else", .word kept.val, semicolon]
  | .rerandomizeCode seed busy => fun tokens =>
      tokens = [keyword "rerandomize", keyword "code", keyword "with", keyword "seed",
        keyword "from", .word seed.val, keyword "else", .word busy.val, semicolon]

def ModuleParse (text : RawText) (tree : ModuleTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : ModuleTree form) => tree.production tokens)) text tree

def ModuleTree.print (tree : ModuleTree form) : RawText := PrintedToken.render tree.printPieces

theorem moduleTree_production_print (tree : ModuleTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel
