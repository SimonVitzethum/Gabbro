module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelSpace

open Gabbro.Core.Text Katalog

/-- Inventory L19.10: the accelerator's own address space with `map`, `unmap`
    and `flush`. The space is created from the selected catalogue row; a mapped
    region becomes an `accel<r>` address that only the accelerator sees. -/
inductive AccelSpaceForm where
  | newSpace
  | map
  | unmap
  | flush
  deriving DecidableEq

/-- Every form names its space, region or token through the arrival scope and
    carries a mandatory refusal handler. -/
inductive AccelSpaceTree : AccelSpaceForm → Type where
  | newSpace (device tables : Identifier) (elseHandler : Identifier) :
      AccelSpaceTree .newSpace
  | map (space region : Identifier) (right : AccelMapRight) (elseHandler : Identifier) :
      AccelSpaceTree .map
  | unmap (space address : Identifier) (elseHandler : Identifier) :
      AccelSpaceTree .unmap
  | flush (space token : Identifier) (elseHandler : Identifier) :
      AccelSpaceTree .flush

def spaceRightKeyword : AccelMapRight → Token
  | .read => keyword "read"
  | .readWrite => keyword "read_write"

def spaceRightPrint : AccelMapRight → PrintedToken
  | .read => lowWord 'r' "ead"
  | .readWrite => lowWord 'r' "ead_write"

def AccelSpaceTree.printPieces : AccelSpaceTree form → List PrintedToken
  | .newSpace device tables elseHandler =>
      [device.print, printDot, lowWord 's' "pace", lowWord 'n' "ew", tables.print,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .map space region right elseHandler =>
      [space.print, printDot, lowWord 'm' "ap", printOpen, region.print, printComma,
        spaceRightPrint right, printClose, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .unmap space address elseHandler =>
      [space.print, printDot, lowWord 'u' "nmap", printOpen, address.print, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .flush space token elseHandler =>
      [space.print, printDot, lowWord 'f' "lush", printOpen, token.print, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]

def AccelSpaceTree.production : AccelSpaceTree form → List Token → Prop
  | .newSpace device tables elseHandler => fun tokens =>
      tokens = [.word device.val, dot, keyword "space", keyword "new", .word tables.val,
        keyword "else", .word elseHandler.val, semicolon]
  | .map space region right elseHandler => fun tokens =>
      tokens = [.word space.val, dot, keyword "map", openParen, .word region.val, comma,
        spaceRightKeyword right, closeParen, keyword "else", .word elseHandler.val, semicolon]
  | .unmap space address elseHandler => fun tokens =>
      tokens = [.word space.val, dot, keyword "unmap", openParen, .word address.val,
        closeParen, keyword "else", .word elseHandler.val, semicolon]
  | .flush space token elseHandler => fun tokens =>
      tokens = [.word space.val, dot, keyword "flush", openParen, .word token.val,
        closeParen, keyword "else", .word elseHandler.val, semicolon]

def AccelSpaceParse (text : RawText) (tree : AccelSpaceTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : AccelSpaceTree form) => tree.production tokens))
    text tree

def AccelSpaceTree.print (tree : AccelSpaceTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem accelSpace_production_print (tree : AccelSpaceTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | newSpace device tables elseHandler => rfl
  | map space region right elseHandler =>
      cases right <;> rfl
  | unmap space address elseHandler => rfl
  | flush space token elseHandler => rfl

end Gabbro.Core.Ast.LowLevel.AccelSpace
