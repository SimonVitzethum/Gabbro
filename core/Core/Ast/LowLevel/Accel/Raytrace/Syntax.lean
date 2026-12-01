module

public import Core.Ast.LowLevel.Syntax
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Text Katalog

/-- L19.11: the geometry kinds of a raytracing pipeline. Triangles are hit by
    the closed triangle test; spheres, curves and custom primitives need an
    intersection program the pipeline declares. -/
inductive RtGeomKind where
  | triangle
  | sphere
  | curve
  | custom
  deriving DecidableEq, Repr

def rtGeomKeyword : RtGeomKind → Token
  | .triangle => keyword "triangles"
  | .sphere => keyword "spheres"
  | .curve => keyword "curves"
  | .custom => keyword "custom"

def rtGeomPrint : RtGeomKind → PrintedToken
  | .triangle => lowWord 't' "riangles"
  | .sphere => lowWord 's' "pheres"
  | .curve => lowWord 'c' "urves"
  | .custom => lowWord 'c' "ustom"

theorem rtGeomPrint_value (kind : RtGeomKind) :
    (rtGeomPrint kind).value = rtGeomKeyword kind := by
  cases kind <;> rfl

/-- Boolean flags print as English words. -/
def rtBoolKeyword : Bool → Token
  | true => keyword "true"
  | false => keyword "false"

def rtBoolPrint : Bool → PrintedToken
  | true => lowWord 't' "rue"
  | false => lowWord 'f' "alse"

theorem rtBoolPrint_value (flag : Bool) :
    (rtBoolPrint flag).value = rtBoolKeyword flag := by
  cases flag <;> rfl

/-- One geometry row of the declaration: its kind and the hit programs it
    binds. `closest` may write the payload, `anyHit` only reads it, and
    `intersect` produces the hit with its attributes. -/
structure RtGeomEntry where
  kind : RtGeomKind
  closest : Option Identifier
  anyHit : Option Identifier
  intersect : Option Identifier

def rtProgPrint (role : PrintedToken) : Option Identifier → List PrintedToken
  | some prog => [role, prog.print]
  | none => []

def rtProgTokens (role : Token) : Option Identifier → List Token
  | some prog => [role, .word prog.val]
  | none => []

def rtGeomEntryPrint (entry : RtGeomEntry) : List PrintedToken :=
  [lowWord 'g' "eometry", rtGeomPrint entry.kind] ++
  rtProgPrint (lowWord 'c' "losest") entry.closest ++
  rtProgPrint (lowWord 'a' "ny") entry.anyHit ++
  rtProgPrint (lowWord 'i' "ntersect") entry.intersect ++
  [printSemicolon]

def rtGeomEntryTokens (entry : RtGeomEntry) : List Token :=
  [keyword "geometry", rtGeomKeyword entry.kind] ++
  rtProgTokens (keyword "closest") entry.closest ++
  rtProgTokens (keyword "any") entry.anyHit ++
  rtProgTokens (keyword "intersect") entry.intersect ++
  [semicolon]

theorem rtGeomEntryPrint_value (entry : RtGeomEntry) :
    (rtGeomEntryPrint entry).map PrintedToken.value = rtGeomEntryTokens entry := by
  rcases entry with ⟨kind, closest, anyHit, intersect⟩
  cases kind <;> cases closest <;> cases anyHit <;> cases intersect <;> rfl

theorem rtGeomListPrint_value (entries : List RtGeomEntry) :
    (entries.flatMap rtGeomEntryPrint).map PrintedToken.value =
      entries.flatMap rtGeomEntryTokens := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.flatMap_cons, List.map_append, rtGeomEntryPrint_value entry, ih]

/-- The raytracing declaration:
    `raytrace NAME for FAMILY { geometry …; miss M; payload P, attributes A; max depth n; }`. -/
inductive RtDeclForm where
  | decl
  deriving DecidableEq

inductive RtDeclTree : RtDeclForm → Type where
  | decl (name family : Identifier) (geoms : List RtGeomEntry)
      (miss payload attrs : Identifier) (maxDepth : Nat) : RtDeclTree .decl

def RtDeclTree.printPieces : RtDeclTree form → List PrintedToken
  | .decl name family geoms miss payload attrs maxDepth =>
      [lowWord 'r' "aytrace", name.print, lowWord 'f' "or", family.print,
        printOpenBrace] ++
      geoms.flatMap rtGeomEntryPrint ++
      [lowWord 'm' "iss", miss.print, printSemicolon,
        lowWord 'p' "ayload", payload.print, printComma,
        lowWord 'a' "ttributes", attrs.print, printSemicolon,
        lowWord 'm' "ax", lowWord 'd' "epth", printInteger maxDepth,
        printSemicolon, printCloseBrace]

def RtDeclTree.tokens : RtDeclTree form → List Token
  | .decl name family geoms miss payload attrs maxDepth =>
      [keyword "raytrace", .word name.val, keyword "for", .word family.val,
        openBrace] ++
      geoms.flatMap rtGeomEntryTokens ++
      [keyword "miss", .word miss.val, semicolon,
        keyword "payload", .word payload.val, comma,
        keyword "attributes", .word attrs.val, semicolon,
        keyword "max", keyword "depth", .natural maxDepth,
        semicolon, closeBrace]

def RtDeclTree.production : RtDeclTree form → List Token → Prop
  | tree => fun tokens => tokens = tree.tokens

def RtDeclParse (text : RawText) (tree : RtDeclTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : RtDeclTree form) => tree.production tokens)) text tree

def RtDeclTree.print (tree : RtDeclTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem rtDecl_production_print (tree : RtDeclTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | decl name family geoms miss payload attrs maxDepth =>
      simp only [RtDeclTree.production, RtDeclTree.printPieces, RtDeclTree.tokens,
        List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        rtGeomListPrint_value, Identifier.print, PrintedToken.unquoted, printPunctuation,
        printDot, printComma, printSemicolon, printOpenBrace, printCloseBrace, printInteger,
        lowWord, word, keyword, dot, comma, semicolon, openBrace, closeBrace,
        String.reduceToList]

/-- One TLAS instance: the built BLAS, motion blur over its interval, and its
    visibility mask. `accel.build(instances([instance(blas, transform,
    mask k), instance(b, motion(t0, t1), mask k)]))`. -/
structure RtInstance where
  blas : Identifier
  motion : Bool
  mask : Nat

def rtInstancePrint (inst : RtInstance) : List PrintedToken :=
  [inst.blas.print, lowWord 'm' "otion", rtBoolPrint inst.motion,
    lowWord 'm' "ask", printInteger inst.mask, printSemicolon]

def rtInstanceTokens (inst : RtInstance) : List Token :=
  [.word inst.blas.val, keyword "motion", rtBoolKeyword inst.motion,
    keyword "mask", .natural inst.mask, semicolon]

theorem rtInstancePrint_value (inst : RtInstance) :
    (rtInstancePrint inst).map PrintedToken.value = rtInstanceTokens inst := by
  rcases inst with ⟨blas, motion, mask⟩
  cases motion <;> rfl

theorem rtInstanceListPrint_value (insts : List RtInstance) :
    (insts.flatMap rtInstancePrint).map PrintedToken.value =
      insts.flatMap rtInstanceTokens := by
  induction insts with
  | nil => rfl
  | cons inst rest ih =>
      simp only [List.flatMap_cons, List.map_append, rtInstancePrint_value inst, ih]

/-- Build, refit, trace and reorder operations. `build` covers triangles,
    spheres, curves and custom primitives with their micro-map flags;
    `buildTlas` covers instances with motion and masks; `trace` is
    `NAME.trace(tlas, ray, payload, mask m)`; `reorder` is `hits.reorder(key)`.
    Every operation carries its refusal handler: a missing slot, handle or
    layout byte never halts. -/
inductive RtOpForm where
  | buildBlas
  | buildTlas
  | refit
  | trace
  | reorder
  deriving DecidableEq

inductive RtOpTree : RtOpForm → Type where
  | buildBlas (target source : Identifier) (kind : RtGeomKind)
      (compact allowRefit hasOpacity hasDisplacement : Bool)
      (elseHandler : Identifier) : RtOpTree .buildBlas
  | buildTlas (target : Identifier) (insts : List RtInstance)
      (elseHandler : Identifier) : RtOpTree .buildTlas
  | refit (target source : Identifier) (elseHandler : Identifier) :
      RtOpTree .refit
  | trace (pipeline tlas ray payload : Identifier) (mask : Nat)
      (elseHandler : Identifier) : RtOpTree .trace
  | reorder (keys hits : Identifier) (elseHandler : Identifier) :
      RtOpTree .reorder

def RtOpTree.printPieces : RtOpTree form → List PrintedToken
  | .buildBlas target source kind compact allowRefit hasOpacity hasDisplacement elseHandler =>
      [lowWord 'a' "ccel", printDot, lowWord 'b' "uild_blas", printOpen,
        target.print, printComma, source.print, printComma, rtGeomPrint kind,
        printComma, lowWord 'c' "ompact", rtBoolPrint compact, printComma,
        lowWord 'r' "efit", rtBoolPrint allowRefit, printComma,
        lowWord 'o' "pacity", rtBoolPrint hasOpacity, printComma,
        lowWord 'd' "isplacement", rtBoolPrint hasDisplacement, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .buildTlas target insts elseHandler =>
      [lowWord 'a' "ccel", printDot, lowWord 'b' "uild_tlas", printOpen,
        target.print, printClose, lowWord 'i' "nstances", printOpenBrace] ++
      insts.flatMap rtInstancePrint ++
      [printCloseBrace, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .refit target source elseHandler =>
      [lowWord 'a' "ccel", printDot, lowWord 'r' "efit", printOpen,
        target.print, printComma, source.print, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .trace pipeline tlas ray payload mask elseHandler =>
      [pipeline.print, printDot, lowWord 't' "race", printOpen,
        tlas.print, printComma, ray.print, printComma, payload.print,
        printComma, lowWord 'm' "ask", printInteger mask, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .reorder keys hits elseHandler =>
      [lowWord 'h' "its", printDot, lowWord 'r' "eorder", printOpen,
        keys.print, printComma, hits.print, printClose,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]

def RtOpTree.tokens : RtOpTree form → List Token
  | .buildBlas target source kind compact allowRefit hasOpacity hasDisplacement elseHandler =>
      [keyword "accel", dot, keyword "build_blas", openParen,
        .word target.val, comma, .word source.val, comma, rtGeomKeyword kind,
        comma, keyword "compact", rtBoolKeyword compact, comma,
        keyword "refit", rtBoolKeyword allowRefit, comma,
        keyword "opacity", rtBoolKeyword hasOpacity, comma,
        keyword "displacement", rtBoolKeyword hasDisplacement, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .buildTlas target insts elseHandler =>
      [keyword "accel", dot, keyword "build_tlas", openParen,
        .word target.val, closeParen, keyword "instances", openBrace] ++
      insts.flatMap rtInstanceTokens ++
      [closeBrace, keyword "else", .word elseHandler.val, semicolon]
  | .refit target source elseHandler =>
      [keyword "accel", dot, keyword "refit", openParen,
        .word target.val, comma, .word source.val, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .trace pipeline tlas ray payload mask elseHandler =>
      [.word pipeline.val, dot, keyword "trace", openParen,
        .word tlas.val, comma, .word ray.val, comma, .word payload.val,
        comma, keyword "mask", .natural mask, closeParen,
        keyword "else", .word elseHandler.val, semicolon]
  | .reorder keys hits elseHandler =>
      [keyword "hits", dot, keyword "reorder", openParen,
        .word keys.val, comma, .word hits.val, closeParen,
        keyword "else", .word elseHandler.val, semicolon]

def RtOpTree.production : RtOpTree form → List Token → Prop
  | tree => fun tokens => tokens = tree.tokens

def RtOpParse (text : RawText) (tree : RtOpTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : RtOpTree form) => tree.production tokens))
    text tree

def RtOpTree.print (tree : RtOpTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem rtOp_production_print (tree : RtOpTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | buildBlas target source kind compact allowRefit hasOpacity hasDisplacement elseHandler =>
      simp only [RtOpTree.production, RtOpTree.printPieces, RtOpTree.tokens,
        List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        rtGeomPrint_value, rtBoolPrint_value, Identifier.print, PrintedToken.unquoted,
        printPunctuation, printDot, printOpen, printClose, printComma, printSemicolon,
        lowWord, word, keyword, dot, openParen, closeParen, comma, semicolon,
        String.reduceToList]
  | buildTlas target insts elseHandler =>
      simp only [RtOpTree.production, RtOpTree.printPieces, RtOpTree.tokens,
        List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        rtInstanceListPrint_value, Identifier.print, PrintedToken.unquoted, printPunctuation,
        printDot, printOpen, printClose, printOpenBrace, printCloseBrace, printSemicolon,
        lowWord, word, keyword, dot, openParen, closeParen, openBrace, closeBrace, semicolon,
        String.reduceToList]
  | refit target source elseHandler =>
      simp only [RtOpTree.production, RtOpTree.printPieces, RtOpTree.tokens,
        List.map_cons, List.map_nil, Identifier.print, PrintedToken.unquoted, printPunctuation,
        printDot, printOpen, printClose, printComma, printSemicolon,
        lowWord, word, keyword, dot, openParen, closeParen, comma, semicolon,
        String.reduceToList]
  | trace pipeline tlas ray payload mask elseHandler =>
      simp only [RtOpTree.production, RtOpTree.printPieces, RtOpTree.tokens,
        List.map_cons, List.map_nil, Identifier.print, PrintedToken.unquoted, printPunctuation,
        printDot, printOpen, printClose, printComma, printSemicolon, printInteger,
        lowWord, word, keyword, dot, openParen, closeParen, comma, semicolon,
        String.reduceToList]
  | reorder keys hits elseHandler =>
      simp only [RtOpTree.production, RtOpTree.printPieces, RtOpTree.tokens,
        List.map_cons, List.map_nil, Identifier.print, PrintedToken.unquoted, printPunctuation,
        printDot, printOpen, printClose, printComma, printSemicolon,
        lowWord, word, keyword, dot, openParen, closeParen, comma, semicolon,
        String.reduceToList]

end Gabbro.Core.Ast.LowLevel.Raytracing
