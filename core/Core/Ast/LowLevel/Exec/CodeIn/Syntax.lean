module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

open Gabbro.Core.Text

/-- Inventory L4.2: a code item placed in a declared execution state
    (LOW-LEVEL-SYNTAX-PLAN §4.1). The placement is a declaration, not a transfer:
    no instruction, cell or target row is named by the source. -/
inductive CodeInForm where
  | codeIn
  deriving DecidableEq

/-- The code item, the target state and the refusal handler are named by the
    arrival scope. -/
inductive CodeInTree : CodeInForm → Type where
  | codeIn (code : Identifier) (state : Identifier) (elseHandler : Identifier) :
      CodeInTree .codeIn

def CodeInTree.printPieces : CodeInTree form → List PrintedToken
  | .codeIn code state elseHandler =>
      [lowWord 'c' "ode", code.print, lowWord 'i' "n", state.print,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]

def CodeInTree.production : CodeInTree form → List Token → Prop
  | .codeIn code state elseHandler => fun tokens =>
      tokens = [keyword "code", .word code.val, keyword "in", .word state.val,
        keyword "else", .word elseHandler.val, semicolon]

def CodeInParse (text : RawText) (tree : CodeInTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : CodeInTree form) => tree.production tokens))
    text tree

def CodeInTree.print (tree : CodeInTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem codeInLowWord_value {head : Char} {tail : String}
    (first : isNameStart head) (others : ∀ c ∈ tail.toList, isNamePart c) :
    (lowWord head tail first others).value = .word (head :: tail.toList) := rfl

theorem codeInIdentifier_print_value (name : Identifier) : name.print.value = .word name.val := rfl

theorem codeInSemicolon_value : printSemicolon.value = semicolon := by rfl

theorem codeIn_production_print (tree : CodeInTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | codeIn code state elseHandler =>
      simp only [CodeInTree.production, CodeInTree.printPieces, codeInLowWord_value,
        codeInIdentifier_print_value, codeInSemicolon_value, keyword, String.reduceToList,
        List.map_cons, List.map_nil]

end Gabbro.Core.Ast.LowLevel.CodeIn
