module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- Special computation units made reachable from a Gabbro program as cells (§4.20). A target
    without the unit lowers the same cell to ordinary computation, so the unit changes speed only.
    Structured-sparse matrix multiplication is a separate family from dense `mma`. -/
inductive CellForm where
  | mma
  | mmaSparse
  | intersectBox
  | intersectTriangle
  | traverse
  | reorder
  | sample
  | gather
  deriving DecidableEq

/-- Leaves of the reference AST for the special-unit cells. Every operand names a checked value
    slot; `otherwise` names the handler reached when a slot or layout byte is missing or its handle
    is invalid. No cell ever halts on such an answer. -/
inductive CellTree : CellForm → Type where
  | mma (m n k : Nat) (format : MmaFormat) (a b c out otherwise : Identifier) : CellTree .mma
  | mmaSparse (m n k : Nat) (format : MmaFormat) (a b c out otherwise : Identifier) : CellTree .mmaSparse
  | intersectBox (node ray out otherwise : Identifier) : CellTree .intersectBox
  | intersectTriangle (tri ray out otherwise : Identifier) : CellTree .intersectTriangle
  | traverse (bvh ray query out otherwise : Identifier) : CellTree .traverse
  | reorder (keys hits out otherwise : Identifier) : CellTree .reorder
  | sample (tex coords sampler out otherwise : Identifier) : CellTree .sample
  | gather (tex coords out otherwise : Identifier) : CellTree .gather

def mmaFormatPrint : MmaFormat → PrintedToken
  | .f16 => lowWord 'f' "16"
  | .bf16 => lowWord 'b' "f16"
  | .f8 => lowWord 'f' "8"
  | .i8 => lowWord 'i' "8"
  | .tf32 => lowWord 't' "f32"
  | .f8e5m2 => lowWord 'f' "8e5m2"
  | .f4 => lowWord 'f' "4"
  | .i4 => lowWord 'i' "4"

def mmaFormatToken : MmaFormat → Token
  | .f16 => keyword "f16"
  | .bf16 => keyword "bf16"
  | .f8 => keyword "f8"
  | .i8 => keyword "i8"
  | .tf32 => keyword "tf32"
  | .f8e5m2 => keyword "f8e5m2"
  | .f4 => keyword "f4"
  | .i4 => keyword "i4"

theorem mmaFormatPrint_value (f : MmaFormat) : (mmaFormatPrint f).value = mmaFormatToken f := by
  cases f <;> rfl

def CellTree.printPieces : CellTree form → List PrintedToken
  | .mma m n k format a b c out otherwise =>
      [lowWord 'm' "ma", printOpen, printInteger m, printComma, printInteger n, printComma,
        printInteger k, printComma, mmaFormatPrint format, printClose, lowWord 'e' "lse",
        otherwise.print]
  | .mmaSparse m n k format a b c out otherwise =>
      [lowWord 'm' "ma_sparse", printOpen, printInteger m, printComma, printInteger n,
        printComma, printInteger k, printComma, mmaFormatPrint format, printClose,
        lowWord 'e' "lse", otherwise.print]
  | .intersectBox node ray out otherwise =>
      [lowWord 'r' "ay", printDot, lowWord 'i' "ntersect_box", printOpen, node.print,
        printComma, ray.print, printClose, lowWord 'e' "lse", otherwise.print]
  | .intersectTriangle tri ray out otherwise =>
      [lowWord 'r' "ay", printDot, lowWord 'i' "ntersect_triangle", printOpen, tri.print,
        printComma, ray.print, printClose, lowWord 'e' "lse", otherwise.print]
  | .traverse bvh ray query out otherwise =>
      [lowWord 'r' "ay", printDot, lowWord 't' "raverse", printOpen, bvh.print, printComma,
        ray.print, printComma, query.print, printClose, lowWord 'e' "lse", otherwise.print]
  | .reorder keys hits out otherwise =>
      [lowWord 'h' "its", printDot, lowWord 'r' "eorder", printOpen, keys.print, printClose,
        lowWord 'e' "lse", otherwise.print]
  | .sample tex coords sampler out otherwise =>
      [lowWord 't' "exture", printDot, lowWord 's' "ample", printOpen, tex.print, printComma,
        coords.print, printComma, sampler.print, printClose, lowWord 'e' "lse", otherwise.print]
  | .gather tex coords out otherwise =>
      [lowWord 't' "exture", printDot, lowWord 'g' "ather", printOpen, tex.print, printComma,
        coords.print, printClose, lowWord 'e' "lse", otherwise.print]

def CellTree.tokens : CellTree form → List Token
  | .mma m n k format _ _ _ _ otherwise =>
      [keyword "mma", openParen, .natural m, comma, .natural n, comma, .natural k, comma,
        mmaFormatToken format, closeParen, keyword "else", .word otherwise.val]
  | .mmaSparse m n k format _ _ _ _ otherwise =>
      [keyword "mma_sparse", openParen, .natural m, comma, .natural n, comma, .natural k,
        comma, mmaFormatToken format, closeParen, keyword "else", .word otherwise.val]
  | .intersectBox node ray _ otherwise =>
      [keyword "ray", dot, keyword "intersect_box", openParen, .word node.val, comma,
        .word ray.val, closeParen, keyword "else", .word otherwise.val]
  | .intersectTriangle tri ray _ otherwise =>
      [keyword "ray", dot, keyword "intersect_triangle", openParen, .word tri.val, comma,
        .word ray.val, closeParen, keyword "else", .word otherwise.val]
  | .traverse bvh ray query _ otherwise =>
      [keyword "ray", dot, keyword "traverse", openParen, .word bvh.val, comma,
        .word ray.val, comma, .word query.val, closeParen, keyword "else", .word otherwise.val]
  | .reorder keys _ _ otherwise =>
      [keyword "hits", dot, keyword "reorder", openParen, .word keys.val, closeParen,
        keyword "else", .word otherwise.val]
  | .sample tex coords sampler _ otherwise =>
      [keyword "texture", dot, keyword "sample", openParen, .word tex.val, comma,
        .word coords.val, comma, .word sampler.val, closeParen, keyword "else", .word otherwise.val]
  | .gather tex coords _ otherwise =>
      [keyword "texture", dot, keyword "gather", openParen, .word tex.val, comma,
        .word coords.val, closeParen, keyword "else", .word otherwise.val]

theorem CellTree.printTokens (tree : CellTree form) :
    (tree.printPieces.map PrintedToken.value) = tree.tokens := by
  cases tree <;> simp only [CellTree.printPieces, CellTree.tokens, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, Identifier.print, PrintedToken.unquoted,
    printPunctuation, printDot, printOpen, printClose, printComma, printInteger,
    mmaFormatPrint_value, keyword, word, dot, openParen, closeParen, comma,
    String.reduceToList]

def CellTree.production : CellTree form → List Token → Prop
  | tree => fun tokens => tokens = tree.tokens

def CellParse (text : RawText) (tree : CellTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : CellTree form) => tree.production tokens)) text tree

def CellTree.print (tree : CellTree form) : RawText := PrintedToken.render tree.printPieces

end Gabbro.Core.Ast.LowLevel
