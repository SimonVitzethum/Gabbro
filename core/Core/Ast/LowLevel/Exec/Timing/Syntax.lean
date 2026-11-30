module

public import Core.Ast.LowLevel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

open Gabbro.Core.Text

/-- The three hard-timing forms of §4.18 (L18): a relative lower bound, an absolute
    lower bound, and a bounded block with an explicit late channel. No form can halt. -/
inductive TimingForm where
  | waitAtLeast
  | waitUntil
  | timedCore
  deriving DecidableEq

/-- Leaves of the timing sub-tree. Duration and deadline are written numbers; the
    absolute point, the bounded body and the else handler are named by the arrival
    scope, never by a numeric address. -/
inductive TimingTree : TimingForm → Type where
  /-- `wait at least 1200 else late;`. -/
  | waitAtLeast (duration : Nat) (late : Identifier) : TimingTree .waitAtLeast
  /-- `wait until point else late;`. -/
  | waitUntil (point : Identifier) (late : Identifier) : TimingTree .waitUntil
  /-- `timed core within 5 body b else late;`. -/
  | timedCore (deadline : Nat) (body : Identifier) (late : Identifier) : TimingTree .timedCore

def TimingTree.printPieces : TimingTree form → List PrintedToken
  | .waitAtLeast duration late =>
      [lowWord 'w' "ait", lowWord 'a' "t", lowWord 'l' "east", printInteger duration,
        lowWord 'e' "lse", late.print, printSemicolon]
  | .waitUntil point late =>
      [lowWord 'w' "ait", lowWord 'u' "ntil", point.print,
        lowWord 'e' "lse", late.print, printSemicolon]
  | .timedCore deadline body late =>
      [lowWord 't' "imed", lowWord 'c' "ore", lowWord 'w' "ithin", printInteger deadline,
        lowWord 'b' "ody", body.print, lowWord 'e' "lse", late.print, printSemicolon]

/-- Exact productions over canonical tokens. Every operand is either a written
    number or a named source identifier; the body is selected by name. -/
def TimingTree.production : TimingTree form → List Token → Prop
  | .waitAtLeast duration late => fun tokens =>
      tokens = [keyword "wait", keyword "at", keyword "least", .natural duration,
        keyword "else", .word late.val, semicolon]
  | .waitUntil point late => fun tokens =>
      tokens = [keyword "wait", keyword "until", .word point.val,
        keyword "else", .word late.val, semicolon]
  | .timedCore deadline body late => fun tokens =>
      tokens = [keyword "timed", keyword "core", keyword "within", .natural deadline,
        keyword "body", .word body.val, keyword "else", .word late.val, semicolon]

def TimingParse (text : RawText) (tree : TimingTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : TimingTree form) => tree.production tokens)) text tree

def TimingTree.print (tree : TimingTree form) : RawText := PrintedToken.render tree.printPieces

theorem timingTree_production_print (tree : TimingTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree <;> rfl

end Gabbro.Core.Ast.LowLevel.Timing
