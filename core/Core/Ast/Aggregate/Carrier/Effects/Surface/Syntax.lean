module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.SurfaceEffect

open Gabbro.Core.Text Katalog Gabbro.Core.Ast.LowLevel

/-- The carrier-effect forms of the source inventory, in inventory order. Every
    form is a checker duty contributed by a written effect term; none of them is
    a premise of acceptance. -/
inductive SEffektForm where
  | reads
  | writes
  | locks
  | masks
  | allocs
  | takes
  | posts
  | loops
  | pure
  | param
  | instanceEffects
  | borrows
  | moves
  | mints
  deriving DecidableEq

/-- One written occurrence of a carrier-effect form. Place-bearing forms name
    a place, `locks` also records whether the lock is shared, the group forms
    name a declared effect group and the owner forms name a declared mark. The
    plain forms carry no name. -/
inductive SEffektTree : SEffektForm → Type where
  | reads (place : Identifier) : SEffektTree .reads
  | writes (place : Identifier) : SEffektTree .writes
  | locks (place : Identifier) (shared : Bool) : SEffektTree .locks
  | masks (name : Identifier) : SEffektTree .masks
  | allocs (region : Identifier) : SEffektTree .allocs
  | takes (place : Identifier) : SEffektTree .takes
  | posts (place : Identifier) : SEffektTree .posts
  | loops : SEffektTree .loops
  | pure : SEffektTree .pure
  | param (name : Identifier) : SEffektTree .param
  | instanceEffects (name : Identifier) : SEffektTree .instanceEffects
  | borrows (mark : Identifier) : SEffektTree .borrows
  | moves (mark : Identifier) : SEffektTree .moves
  | mints (mark : Identifier) : SEffektTree .mints

/-- The closed vocabulary of effect words. The spelling is checked against the
    same character grammar as a user-written identifier. -/
def seffektWord : SEffektForm → PrintedToken
  | .reads => lowWord 'r' "eads"
  | .writes => lowWord 'w' "rites"
  | .locks => lowWord 'l' "ocks"
  | .masks => lowWord 'm' "asks"
  | .allocs => lowWord 'a' "llocs"
  | .takes => lowWord 't' "akes"
  | .posts => lowWord 'p' "osts"
  | .loops => lowWord 'l' "oops"
  | .pure => lowWord 'p' "ure"
  | .param => lowWord 'p' "aram"
  | .instanceEffects => lowWord 'i' "nstance_effects"
  | .borrows => lowWord 'b' "orrows"
  | .moves => lowWord 'm' "oves"
  | .mints => lowWord 'm' "ints"

def sharedWord : PrintedToken := lowWord 's' "hared"

def SEffektTree.printPieces : SEffektTree form → List PrintedToken
  | .reads place => [seffektWord .reads, place.print]
  | .writes place => [seffektWord .writes, place.print]
  | .locks place shared =>
      [seffektWord .locks, place.print] ++ if shared then [sharedWord] else []
  | .masks name => [seffektWord .masks, name.print]
  | .allocs region => [seffektWord .allocs, region.print]
  | .takes place => [seffektWord .takes, place.print]
  | .posts place => [seffektWord .posts, place.print]
  | .loops => [seffektWord .loops]
  | .pure => [seffektWord .pure]
  | .param name => [seffektWord .param, name.print]
  | .instanceEffects name => [seffektWord .instanceEffects, name.print]
  | .borrows mark => [seffektWord .borrows, mark.print]
  | .moves mark => [seffektWord .moves, mark.print]
  | .mints mark => [seffektWord .mints, mark.print]

/-- The production of a written occurrence. The token sequence equals the
    printed token sequence, so printing and parsing are inverse on the family. -/
def SEffektTree.production : SEffektTree form → List Token → Prop
  | .reads place => fun tokens => tokens = [(seffektWord .reads).value, .word place.val]
  | .writes place => fun tokens => tokens = [(seffektWord .writes).value, .word place.val]
  | .locks place shared => fun tokens =>
      if shared then
        tokens = [(seffektWord .locks).value, .word place.val, sharedWord.value]
      else
        tokens = [(seffektWord .locks).value, .word place.val]
  | .masks name => fun tokens => tokens = [(seffektWord .masks).value, .word name.val]
  | .allocs region => fun tokens => tokens = [(seffektWord .allocs).value, .word region.val]
  | .takes place => fun tokens => tokens = [(seffektWord .takes).value, .word place.val]
  | .posts place => fun tokens => tokens = [(seffektWord .posts).value, .word place.val]
  | .loops => fun tokens => tokens = [(seffektWord .loops).value]
  | .pure => fun tokens => tokens = [(seffektWord .pure).value]
  | .param name => fun tokens => tokens = [(seffektWord .param).value, .word name.val]
  | .instanceEffects name =>
      fun tokens => tokens = [(seffektWord .instanceEffects).value, .word name.val]
  | .borrows mark => fun tokens => tokens = [(seffektWord .borrows).value, .word mark.val]
  | .moves mark => fun tokens => tokens = [(seffektWord .moves).value, .word mark.val]
  | .mints mark => fun tokens => tokens = [(seffektWord .mints).value, .word mark.val]

def SEffektParse (text : RawText) (form : SEffektForm) (tree : SEffektTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : SEffektTree form) => tree.production tokens))
    text tree

def SEffektTree.print (tree : SEffektTree form) : RawText :=
  PrintedToken.render tree.printPieces

/-- Printing a form yields exactly its production. -/
theorem seffekt_production_print (tree : SEffektTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | reads place => rfl
  | writes place => rfl
  | locks place shared => cases shared <;> rfl
  | masks name => rfl
  | allocs region => rfl
  | takes place => rfl
  | posts place => rfl
  | loops => rfl
  | pure => rfl
  | param name => rfl
  | instanceEffects name => rfl
  | borrows mark => rfl
  | moves mark => rfl
  | mints mark => rfl

end Gabbro.Core.Ast.SurfaceEffect
