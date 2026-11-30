module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SharedSlot

open Gabbro.Core.Text

/-- Inventory L2.6 (LOW-LEVEL-SYNTAX-PLAN §4.6): an affine copy between a device
    shared slot and a private program region. Both directions are named forms; a
    slot is selected by a checked number, never by a raw device address. -/
inductive SharedSlotForm where
  | copyFromShared
  | copyToShared
  deriving DecidableEq

/-- Source leaves. The ring, slot, byte count and private buffer are named by the
    arrival scope; every copy carries an explicit else handler and never halts. -/
inductive SharedSlotTree : SharedSlotForm → Type where
  | copyFromShared (ring : Identifier) (slot count : Nat) (into elseHandler : Identifier) :
      SharedSlotTree .copyFromShared
  | copyToShared (source ring : Identifier) (slot count : Nat) (elseHandler : Identifier) :
      SharedSlotTree .copyToShared

def SharedSlotTree.printPieces : SharedSlotTree form → List PrintedToken
  | .copyFromShared ring slot count into elseHandler =>
      [lowWord 'c' "opy", lowWord 'f' "rom", lowWord 's' "hared", printOpen,
        ring.print, printComma, printInteger slot, printComma, printInteger count,
        printClose, lowWord 'i' "nto", into.print, lowWord 'e' "lse", elseHandler.print,
        printSemicolon]
  | .copyToShared source ring slot count elseHandler =>
      [lowWord 'c' "opy", lowWord 't' "o", lowWord 's' "hared", printOpen, source.print,
        printComma, ring.print, printComma, printInteger slot, printComma,
        printInteger count, printClose, lowWord 'e' "lse", elseHandler.print, printSemicolon]

def SharedSlotTree.production : SharedSlotTree form → List Token → Prop
  | .copyFromShared ring slot count into elseHandler => fun tokens =>
      tokens = [keyword "copy", keyword "from", keyword "shared", openParen,
        .word ring.val, comma, .natural slot, comma, .natural count, closeParen,
        keyword "into", .word into.val, keyword "else", .word elseHandler.val, semicolon]
  | .copyToShared source ring slot count elseHandler => fun tokens =>
      tokens = [keyword "copy", keyword "to", keyword "shared", openParen, .word source.val,
        comma, .word ring.val, comma, .natural slot, comma, .natural count, closeParen,
        keyword "else", .word elseHandler.val, semicolon]

def SharedParse (text : RawText) (tree : SharedSlotTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : SharedSlotTree form) => tree.production tokens))
    text tree

def SharedSlotTree.print (tree : SharedSlotTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem sharedSlot_production_print (tree : SharedSlotTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel.SharedSlot
