module

public import Core.Ast.LowLevel.Syntax
public import Core.Ast.LowLevel.Cell.Syntax
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Text Gabbro.Core.Ast.LowLevel Katalog

/-- The deterministic reduction operators of the extended subgroup forms. Every
    operator is exact over the lane values and folds in lane order, so the
    result is fixed by the lane list. There is no fast-math variant. -/
inductive PerfReduceOp where
  | add
  | mul
  | min
  | max
  | and
  | or
  | xor
  deriving DecidableEq, Repr

/-- The extended subgroup operations: reductions and scans over an explicit
    operator, the ballot and vote operations over a predicate, the match of
    equal lanes, and the lane-indexed broadcast and shuffle. -/
inductive PerfSubgroupOp where
  | reduce (op : PerfReduceOp)
  | scan (op : PerfReduceOp)
  | ballot
  | all
  | any
  | matchValues
  | broadcast
  | shuffle
  deriving DecidableEq, Repr

/-- The two asynchronous copies: a group copy (cp.async) and a tensor load
    (TMA). Both deliver a linear token; the destination is unreadable and
    unwritable until the token waits. -/
inductive PerfCopyKind where
  | groupCopy
  | tensorLoad
  deriving DecidableEq, Repr

/-- The cluster operations: the barrier over the whole cluster, the rank query
    and the shared buffer selected by rank. -/
inductive PerfClusterOp where
  | barrier
  | rank
  | shared
  deriving DecidableEq, Repr

/-- The performance-cell forms. Each is one catalogue row per family; without
    the unit the same source has the same meaning over vector cells. -/
inductive PerfCellForm where
  | subgroup
  | fma
  | asyncCopy
  | asyncWait
  | cluster
  | gridBarrier
  | wgmma
  | warpSplit
  deriving DecidableEq

/-- Leaves of the reference AST for the performance cells. Every operand names
    a checked slot; `elseHandler` names the handler of the refusal channel. No
    cell halts on a refused check. The `fma` form is the only fused
    multiply-add: the checker never introduces one. -/
inductive PerfCellTree : PerfCellForm → Type where
  | subgroup (op : PerfSubgroupOp) (x pred lane out elseHandler : Identifier) :
      PerfCellTree .subgroup
  | fma (a b c out elseHandler : Identifier) : PerfCellTree .fma
  | asyncCopy (kind : PerfCopyKind) (src dst token elseHandler : Identifier) :
      PerfCellTree .asyncCopy
  | asyncWait (token elseHandler : Identifier) : PerfCellTree .asyncWait
  | cluster (op : PerfClusterOp) (buf out elseHandler : Identifier) :
      PerfCellTree .cluster
  | gridBarrier (elseHandler : Identifier) : PerfCellTree .gridBarrier
  | wgmma (format : MmaFormat) (aTile bDesc acc token out elseHandler : Identifier) :
      PerfCellTree .wgmma
  | warpSplit (producers consumers stages : Nat) (elseHandler : Identifier) :
      PerfCellTree .warpSplit

def perfReducePrint : PerfReduceOp → PrintedToken
  | .add => lowWord 'a' "dd"
  | .mul => lowWord 'm' "ul"
  | .min => lowWord 'm' "in"
  | .max => lowWord 'm' "ax"
  | .and => lowWord 'a' "nd"
  | .or => lowWord 'o' "r"
  | .xor => lowWord 'x' "or"

def perfReduceKeyword : PerfReduceOp → Token
  | .add => keyword "add"
  | .mul => keyword "mul"
  | .min => keyword "min"
  | .max => keyword "max"
  | .and => keyword "and"
  | .or => keyword "or"
  | .xor => keyword "xor"

def perfSubgroupPrint : PerfSubgroupOp → PrintedToken
  | .reduce .add => lowWord 'r' "educe_add"
  | .reduce .mul => lowWord 'r' "educe_mul"
  | .reduce .min => lowWord 'r' "educe_min"
  | .reduce .max => lowWord 'r' "educe_max"
  | .reduce .and => lowWord 'r' "educe_and"
  | .reduce .or => lowWord 'r' "educe_or"
  | .reduce .xor => lowWord 'r' "educe_xor"
  | .scan .add => lowWord 's' "can_add"
  | .scan .mul => lowWord 's' "can_mul"
  | .scan .min => lowWord 's' "can_min"
  | .scan .max => lowWord 's' "can_max"
  | .scan .and => lowWord 's' "can_and"
  | .scan .or => lowWord 's' "can_or"
  | .scan .xor => lowWord 's' "can_xor"
  | .ballot => lowWord 'b' "allot"
  | .all => lowWord 'a' "ll"
  | .any => lowWord 'a' "ny"
  | .matchValues => lowWord 'm' "atch"
  | .broadcast => lowWord 'b' "roadcast"
  | .shuffle => lowWord 's' "huffle"

def perfSubgroupKeyword : PerfSubgroupOp → Token
  | .reduce .add => keyword "reduce_add"
  | .reduce .mul => keyword "reduce_mul"
  | .reduce .min => keyword "reduce_min"
  | .reduce .max => keyword "reduce_max"
  | .reduce .and => keyword "reduce_and"
  | .reduce .or => keyword "reduce_or"
  | .reduce .xor => keyword "reduce_xor"
  | .scan .add => keyword "scan_add"
  | .scan .mul => keyword "scan_mul"
  | .scan .min => keyword "scan_min"
  | .scan .max => keyword "scan_max"
  | .scan .and => keyword "scan_and"
  | .scan .or => keyword "scan_or"
  | .scan .xor => keyword "scan_xor"
  | .ballot => keyword "ballot"
  | .all => keyword "all"
  | .any => keyword "any"
  | .matchValues => keyword "match"
  | .broadcast => keyword "broadcast"
  | .shuffle => keyword "shuffle"

def perfCopyPrint : PerfCopyKind → PrintedToken
  | .groupCopy => lowWord 'c' "opy_async"
  | .tensorLoad => lowWord 'l' "oad_async"

def perfCopyKeyword : PerfCopyKind → Token
  | .groupCopy => keyword "copy_async"
  | .tensorLoad => keyword "load_async"

def perfClusterPrint : PerfClusterOp → PrintedToken
  | .barrier => lowWord 'b' "arrier"
  | .rank => lowWord 'r' "ank"
  | .shared => lowWord 's' "hared"

def perfClusterKeyword : PerfClusterOp → Token
  | .barrier => keyword "barrier"
  | .rank => keyword "rank"
  | .shared => keyword "shared"

def PerfCellTree.printPieces : PerfCellTree form → List PrintedToken
  | .subgroup op x pred lane out elseHandler =>
      [lowWord 's' "ubgroup", printDot, perfSubgroupPrint op, printOpen, x.print,
        printComma, pred.print, printComma, lane.print, printComma, out.print,
        printClose, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .fma a b c out elseHandler =>
      [lowWord 'f' "ma", printOpen, a.print, printComma, b.print, printComma, c.print,
        printComma, out.print, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .asyncCopy kind src dst token elseHandler =>
      [lowWord 'g' "roup", printDot, perfCopyPrint kind, printOpen, src.print,
        printComma, dst.print, printComma, token.print, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .asyncWait token elseHandler =>
      [lowWord 't' "oken", printDot, lowWord 'w' "ait", printOpen, token.print,
        printClose, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .cluster op buf out elseHandler =>
      [lowWord 'c' "luster", printDot, perfClusterPrint op, printOpen, buf.print,
        printComma, out.print, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .gridBarrier elseHandler =>
      [lowWord 'g' "rid", printDot, lowWord 'b' "arrier", printOpen, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .wgmma format aTile bDesc acc token out elseHandler =>
      [lowWord 'w' "arpgroup", printDot, lowWord 'm' "ma", printOpen,
        mmaFormatPrint format, printComma, aTile.print, printComma, bDesc.print,
        printComma, acc.print, printComma, token.print, printComma, out.print,
        printClose, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .warpSplit producers consumers stages elseHandler =>
      [lowWord 'g' "roup", printDot, lowWord 's' "plit", printOpen,
        printInteger producers, printComma, printInteger consumers, printComma,
        printInteger stages, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]

/-- Exact productions over canonical tokens. -/
def PerfCellTree.production : PerfCellTree form → List Token → Prop
  | .subgroup op x pred lane out elseHandler => fun tokens =>
      tokens = [keyword "subgroup", dot, perfSubgroupKeyword op, openParen,
        .word x.val, comma, .word pred.val, comma, .word lane.val, comma,
        .word out.val, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .fma a b c out elseHandler => fun tokens =>
      tokens = [keyword "fma", openParen, .word a.val, comma, .word b.val, comma,
        .word c.val, comma, .word out.val, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .asyncCopy kind src dst token elseHandler => fun tokens =>
      tokens = [keyword "group", dot, perfCopyKeyword kind, openParen,
        .word src.val, comma, .word dst.val, comma, .word token.val, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .asyncWait token elseHandler => fun tokens =>
      tokens = [keyword "token", dot, keyword "wait", openParen, .word token.val,
        closeParen, keyword "else", .word elseHandler.val, semicolon]
  | .cluster op buf out elseHandler => fun tokens =>
      tokens = [keyword "cluster", dot, perfClusterKeyword op, openParen,
        .word buf.val, comma, .word out.val, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .gridBarrier elseHandler => fun tokens =>
      tokens = [keyword "grid", dot, keyword "barrier", openParen, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .wgmma format aTile bDesc acc token out elseHandler => fun tokens =>
      tokens = [keyword "warpgroup", dot, keyword "mma", openParen,
        mmaFormatToken format, comma, .word aTile.val, comma, .word bDesc.val,
        comma, .word acc.val, comma, .word token.val, comma, .word out.val,
        closeParen, keyword "else", .word elseHandler.val, semicolon]
  | .warpSplit producers consumers stages elseHandler => fun tokens =>
      tokens = [keyword "group", dot, keyword "split", openParen,
        .natural producers, comma, .natural consumers, comma, .natural stages,
        closeParen, keyword "else", .word elseHandler.val, semicolon]

def PerfCellParse (text : RawText) (tree : PerfCellTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : PerfCellTree form) => tree.production tokens)) text tree

def PerfCellTree.print (tree : PerfCellTree form) : RawText := PrintedToken.render tree.printPieces

theorem perfReducePrint_value (op : PerfReduceOp) :
    (perfReducePrint op).value = perfReduceKeyword op := by
  cases op <;> rfl

theorem perfSubgroupPrint_value (op : PerfSubgroupOp) :
    (perfSubgroupPrint op).value = perfSubgroupKeyword op := by
  cases op with
  | reduce r => cases r <;> rfl
  | scan s => cases s <;> rfl
  | ballot => rfl
  | all => rfl
  | any => rfl
  | matchValues => rfl
  | broadcast => rfl
  | shuffle => rfl

theorem perfCopyPrint_value (kind : PerfCopyKind) :
    (perfCopyPrint kind).value = perfCopyKeyword kind := by
  cases kind <;> rfl

theorem perfClusterPrint_value (op : PerfClusterOp) :
    (perfClusterPrint op).value = perfClusterKeyword op := by
  cases op <;> rfl

theorem perfCell_production_print (tree : PerfCellTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | subgroup op x pred lane out elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printDot, printOpen, printClose,
        printComma, printSemicolon, perfSubgroupPrint_value, keyword, word, dot,
        openParen, closeParen, comma, semicolon, String.reduceToList]
  | fma a b c out elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printOpen, printClose,
        printComma, printSemicolon, keyword, word, openParen, closeParen, comma,
        semicolon, String.reduceToList]
  | asyncCopy kind src dst token elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printDot, printOpen, printClose,
        printComma, printSemicolon, perfCopyPrint_value, keyword, word, dot,
        openParen, closeParen, comma, semicolon, String.reduceToList]
  | asyncWait token elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printDot, printOpen, printClose,
        printSemicolon, keyword, word, dot, openParen, closeParen, semicolon,
        String.reduceToList]
  | cluster op buf out elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printDot, printOpen, printClose,
        printComma, printSemicolon, perfClusterPrint_value, keyword, word, dot,
        openParen, closeParen, comma, semicolon, String.reduceToList]
  | gridBarrier elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printDot, printOpen, printClose,
        printSemicolon, keyword, word, dot, openParen, closeParen, semicolon,
        String.reduceToList]
  | wgmma format aTile bDesc acc token out elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printDot, printOpen, printClose,
        printComma, printSemicolon, mmaFormatPrint_value, keyword, word, dot,
        openParen, closeParen, comma, semicolon, String.reduceToList]
  | warpSplit producers consumers stages elseHandler =>
      simp only [PerfCellTree.printPieces, PerfCellTree.production, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printDot, printOpen, printClose,
        printComma, printSemicolon, printInteger, keyword, word, dot, openParen,
        closeParen, comma, semicolon, String.reduceToList]

end Gabbro.Core.Ast.LowLevel.PerfCells
