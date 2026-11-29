module

public import Core.Ast.LowLevel.Syntax
public import Core.Speicher.Relationen
public import Core.Speicher.Einbettung

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Accel

open Gabbro.Core.Text Katalog
open Gabbro.Core.Speicher

/-- L19.7: the synchronisation scopes of the accelerator's scoped memory model.
    The order `subgroup < group < device < system` is the lattice of context sets
    that can observe one another. -/
inductive SyncScope where
  | subgroup
  | group
  | device
  | system
  deriving DecidableEq, Repr

/-- The rank of a scope in the lattice. -/
def scopeRank : SyncScope → Nat
  | .subgroup => 0
  | .group => 1
  | .device => 2
  | .system => 3

/-- `a ≤ b`: every context set of `a` is contained in one of `b`. -/
def scopeLe (a b : SyncScope) : Prop := scopeRank a ≤ scopeRank b

/-- The greatest scope contained in both arguments (the meet of the lattice). -/
def commonScope (a b : SyncScope) : SyncScope :=
  if scopeRank a ≤ scopeRank b then a else b

/-- L19.7: the ordering word of a scoped atomic. The model maps it to the RC11
    mode; the scope is a separate row extension. -/
inductive AtomicOrder where
  | relaxed
  | acquire
  | release
  | acqRel
  | seqCst
  deriving DecidableEq, Repr

def atomicOrderMode : AtomicOrder → Modus
  | .relaxed => .rlx
  | .acquire => .ra
  | .release => .ra
  | .acqRel => .ra
  | .seqCst => .sc

/-- L19.5: a condition on the control path to a synchronising operation. A
    condition that reads the lane index is decided NOT uniform: the checker
    refuses the operation rather than risking a hanging barrier. -/
inductive BranchCondition where
  | constant (value : Bool)
  | laneLess (bound : Nat)
  | laneEqual (lane bound : Nat)
  deriving DecidableEq, Repr

def BranchCondition.uniform : BranchCondition → Bool
  | .constant _ => true
  | .laneLess _ => false
  | .laneEqual _ _ => false

/-- L19.5–L19.7: the accelerator forms. They are appended at the end of their
    own tree so the lead can merge them into the shared machine without
    renumbering the existing low-level constructors. -/
inductive AccelForm where
  | barrier
  | shuffle
  | reduceAdd
  | ballot
  | atomicOp
  deriving DecidableEq

inductive AccelTree : AccelForm → Type where
  | barrier : AccelTree .barrier
  | shuffle (source : Identifier) : AccelTree .shuffle
  | reduceAdd : AccelTree .reduceAdd
  | ballot : AccelTree .ballot
  | atomicOp (scope : SyncScope) (order : AtomicOrder) (location : Identifier) :
      AccelTree .atomicOp

def scopePrint : SyncScope → PrintedToken
  | .subgroup => lowWord 's' "ubgroup"
  | .group => lowWord 'g' "roup"
  | .device => lowWord 'd' "evice"
  | .system => lowWord 's' "ystem"

def orderPrint : AtomicOrder → PrintedToken
  | .relaxed => lowWord 'r' "elaxed"
  | .acquire => lowWord 'a' "cquire"
  | .release => lowWord 'r' "elease"
  | .acqRel => lowWord 'a' "cq_rel"
  | .seqCst => lowWord 's' "eq_cst"

def scopeKeyword : SyncScope → Token
  | .subgroup => keyword "subgroup"
  | .group => keyword "group"
  | .device => keyword "device"
  | .system => keyword "system"

def orderKeyword : AtomicOrder → Token
  | .relaxed => keyword "relaxed"
  | .acquire => keyword "acquire"
  | .release => keyword "release"
  | .acqRel => keyword "acq_rel"
  | .seqCst => keyword "seq_cst"

def AccelTree.printPieces : AccelTree form → List PrintedToken
  | .barrier => [lowWord 'g' "roup", printDot, lowWord 'b' "arrier", printOpen, printClose]
  | .shuffle source =>
      [lowWord 's' "ubgroup", printDot, lowWord 's' "huffle", printOpen, source.print, printClose]
  | .reduceAdd =>
      [lowWord 's' "ubgroup", printDot, lowWord 'r' "educe_add", printOpen, printClose]
  | .ballot =>
      [lowWord 's' "ubgroup", printDot, lowWord 'b' "allot", printOpen, printClose]
  | .atomicOp scope order location =>
      [lowWord 'a' "tomic_op", printOpen, scopePrint scope, printComma, orderPrint order,
        printComma, location.print, printClose]

/-- Exact productions over canonical tokens. -/
def AccelTree.production : AccelTree form → List Token → Prop
  | .barrier => fun tokens =>
      tokens = [keyword "group", dot, keyword "barrier", openParen, closeParen]
  | .shuffle source => fun tokens =>
      tokens = [keyword "subgroup", dot, keyword "shuffle", openParen, .word source.val, closeParen]
  | .reduceAdd => fun tokens =>
      tokens = [keyword "subgroup", dot, keyword "reduce_add", openParen, closeParen]
  | .ballot => fun tokens =>
      tokens = [keyword "subgroup", dot, keyword "ballot", openParen, closeParen]
  | .atomicOp scope order location => fun tokens =>
      tokens = [keyword "atomic_op", openParen, scopeKeyword scope, comma, orderKeyword order,
        comma, .word location.val, closeParen]

def AccelParse (text : RawText) (tree : AccelTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : AccelTree form) => tree.production tokens)) text tree

def AccelTree.print (tree : AccelTree form) : RawText := PrintedToken.render tree.printPieces

end Gabbro.Core.Ast.LowLevel.Accel
