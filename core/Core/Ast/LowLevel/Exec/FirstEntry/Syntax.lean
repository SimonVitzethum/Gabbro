module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

open Gabbro.Core.Text

/-- Inventory L5.4: the generated first entry of a thread (LOW-LEVEL-SYNTAX-PLAN
    §4.4 and §4.5). The frame is generated from the entry declaration; no source
    name an instruction, a cell or a target row. -/
inductive FirstEntryForm where
  | firstEntry
  deriving DecidableEq

/-- The entry declaration, the target code item and the refusal handler are
    named by the arrival scope. -/
inductive FirstEntryTree : FirstEntryForm → Type where
  | firstEntry (entry : Identifier) (target : Identifier) (elseHandler : Identifier) :
      FirstEntryTree .firstEntry

def FirstEntryTree.printPieces : FirstEntryTree form → List PrintedToken
  | .firstEntry entry target elseHandler =>
      [lowWord 'f' "irst", lowWord 'e' "ntry", entry.print, lowWord 'a' "t",
        target.print, lowWord 'e' "lse", elseHandler.print, printSemicolon]

def FirstEntryTree.production : FirstEntryTree form → List Token → Prop
  | .firstEntry entry target elseHandler => fun tokens =>
      tokens = [keyword "first", keyword "entry", .word entry.val, keyword "at",
        .word target.val, keyword "else", .word elseHandler.val, semicolon]

def FirstEntryParse (text : RawText) (tree : FirstEntryTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : FirstEntryTree form) => tree.production tokens))
    text tree

def FirstEntryTree.print (tree : FirstEntryTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem firstEntryLowWord_value {head : Char} {tail : String}
    (first : isNameStart head) (others : ∀ c ∈ tail.toList, isNamePart c) :
    (lowWord head tail first others).value = .word (head :: tail.toList) := rfl

theorem firstEntryIdentifier_print_value (name : Identifier) : name.print.value = .word name.val := rfl

theorem firstEntrySemicolon_value : printSemicolon.value = semicolon := by rfl

theorem firstEntry_production_print (tree : FirstEntryTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | firstEntry entry target elseHandler =>
      simp only [FirstEntryTree.production, FirstEntryTree.printPieces, firstEntryLowWord_value,
        firstEntryIdentifier_print_value, firstEntrySemicolon_value, keyword, String.reduceToList,
        List.map_cons, List.map_nil]

end Gabbro.Core.Ast.LowLevel.FirstEntry
