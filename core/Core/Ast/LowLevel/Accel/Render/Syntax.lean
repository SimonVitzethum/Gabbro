module

public import Core.Ast.LowLevel.Syntax
public import Core.Ast.LowLevel.Accel.Render.Family

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Text

/-- The rendering forms. One geometry form covers mesh and amplification
    outputs over grid and indexed sources; fragment, pipeline and draw are
    one form each. No tessellation or geometry shaders exist. -/
inductive RenderForm where
  | geometry
  | fragment
  | pipeline
  | draw
  deriving DecidableEq

def cullKeyword : CullMode → Token
  | .none => keyword "none"
  | .front => keyword "front"
  | .back => keyword "back"

def cullPrint : CullMode → PrintedToken
  | .none => lowWord 'n' "one"
  | .front => lowWord 'f' "ront"
  | .back => lowWord 'b' "ack"

def frontKeyword : FrontFace → Token
  | .ccw => keyword "ccw"
  | .cw => keyword "cw"

def frontPrint : FrontFace → PrintedToken
  | .ccw => lowWord 'c' "cw"
  | .cw => lowWord 'c' "w"

def depthTestKeyword : DepthTest → Token
  | .never => keyword "never"
  | .less => keyword "less"
  | .equal => keyword "equal"
  | .lessEqual => keyword "less_equal"
  | .greater => keyword "greater"
  | .notEqual => keyword "not_equal"
  | .greaterEqual => keyword "greater_equal"
  | .always => keyword "always"

def depthTestPrint : DepthTest → PrintedToken
  | .never => lowWord 'n' "ever"
  | .less => lowWord 'l' "ess"
  | .equal => lowWord 'e' "qual"
  | .lessEqual => lowWord 'l' "ess_equal"
  | .greater => lowWord 'g' "reater"
  | .notEqual => lowWord 'n' "ot_equal"
  | .greaterEqual => lowWord 'g' "reater_equal"
  | .always => lowWord 'a' "lways"

def blendKeyword : BlendMode → Token
  | .opaque => keyword "opaque"
  | .alpha => keyword "alpha"
  | .additive => keyword "additive"

def blendPrint : BlendMode → PrintedToken
  | .opaque => lowWord 'o' "paque"
  | .alpha => lowWord 'a' "lpha"
  | .additive => lowWord 'a' "dditive"

def familyKeyword : RenderFamily → Token
  | .rdna => keyword "rdna"
  | .cdna => keyword "cdna"
  | .xe => keyword "xe"
  | .vendor => keyword "vendor"

def familyPrint : RenderFamily → PrintedToken
  | .rdna => lowWord 'r' "dna"
  | .cdna => lowWord 'c' "dna"
  | .xe => lowWord 'x' "e"
  | .vendor => lowWord 'v' "endor"

/-- Leaves of the rendering reference AST. Every form carries its mandatory
    else handler: a missing row, a mismatched pair, an over-limit count or an
    unreached completion never halts. Body constructs (`mesh.vertex`,
    `mesh.primitive`, `mesh.counts`, `lane.vertex`, `group.lane`,
    `grid.group`, `discard`, derivatives) elaborate to the body facts of
    `State.lean`; the declaration trees below carry only the declared names,
    limits and pipeline parameters. -/
inductive RenderTree : RenderForm → Type where
  | geometryMeshGrid (name : Identifier) (gridN groupG : Nat) (vert prim : Identifier)
      (maxV maxP cost : Nat) (elseHandler : Identifier) : RenderTree .geometry
  | geometryMeshIndexed (name idx topo : Identifier) (groupG maxV maxP cost : Nat)
      (vert prim elseHandler : Identifier) : RenderTree .geometry
  | geometryLaunchGrid (name : Identifier) (gridN groupG : Nat) (kernel payload : Identifier)
      (maxG cost : Nat) (elseHandler : Identifier) : RenderTree .geometry
  | geometryLaunchIndexed (name idx topo : Identifier) (groupG maxG cost : Nat)
      (kernel payload elseHandler : Identifier) : RenderTree .geometry
  | fragment (name vert : Identifier) (colorFormat : Nat) (test : DepthTest)
      (cost : Nat) (elseHandler : Identifier) : RenderTree .fragment
  | pipeline (name : Identifier) (family : RenderFamily) (geom frag : Identifier)
      (cull : CullMode) (front : FrontFace) (samples : Nat) (test : DepthTest)
      (depthWrite : Nat) (depthFormat colorFormat : Nat) (blend : BlendMode)
      (elseHandler : Identifier) : RenderTree .pipeline
  | draw (pipeline : Identifier) (groups : Nat) (args targets elseHandler : Identifier) :
      RenderTree .draw

def RenderTree.printPieces : RenderTree form → List PrintedToken
  | .geometryMeshGrid name gridN groupG vert prim maxV maxP cost elseHandler =>
      [lowWord 'k' "ernel", lowWord 'f' "n", name.print, lowWord 'o' "ver",
        lowWord 'g' "rid", printOpen, printInteger gridN, printClose,
        lowWord 'g' "roup", printOpen, printInteger groupG, printClose,
        printArrow, lowWord 'm' "esh", printOpen, vert.print, printComma,
        prim.print, printComma, lowWord 'm' "ax", printInteger maxV,
        lowWord 'v' "ertices", printComma, lowWord 'm' "ax", printInteger maxP,
        lowWord 'p' "rimitives", printClose, lowWord 'c' "ost",
        printInteger cost, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .geometryMeshIndexed name idx topo groupG maxV maxP cost vert prim elseHandler =>
      [lowWord 'k' "ernel", lowWord 'f' "n", name.print, lowWord 'o' "ver",
        lowWord 'i' "ndexed", printOpen, idx.print, printComma, topo.print,
        printClose, lowWord 'g' "roup", printOpen, printInteger groupG,
        printClose, printArrow, lowWord 'm' "esh", printOpen, vert.print,
        printComma, prim.print, printComma, lowWord 'm' "ax", printInteger maxV,
        lowWord 'v' "ertices", printComma, lowWord 'm' "ax", printInteger maxP,
        lowWord 'p' "rimitives", printClose, lowWord 'c' "ost",
        printInteger cost, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .geometryLaunchGrid name gridN groupG kernel payload maxG cost elseHandler =>
      [lowWord 'k' "ernel", lowWord 'f' "n", name.print, lowWord 'o' "ver",
        lowWord 'g' "rid", printOpen, printInteger gridN, printClose,
        lowWord 'g' "roup", printOpen, printInteger groupG, printClose,
        printArrow, lowWord 'l' "aunch", printOpen, kernel.print, printComma,
        payload.print, printComma, lowWord 'm' "ax", printInteger maxG,
        lowWord 'g' "roups", printClose, lowWord 'c' "ost",
        printInteger cost, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .geometryLaunchIndexed name idx topo groupG maxG cost kernel payload elseHandler =>
      [lowWord 'k' "ernel", lowWord 'f' "n", name.print, lowWord 'o' "ver",
        lowWord 'i' "ndexed", printOpen, idx.print, printComma, topo.print,
        printClose, lowWord 'g' "roup", printOpen, printInteger groupG,
        printClose, printArrow, lowWord 'l' "aunch", printOpen, kernel.print,
        printComma, payload.print, printComma, lowWord 'm' "ax",
        printInteger maxG, lowWord 'g' "roups", printClose, lowWord 'c' "ost",
        printInteger cost, lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .fragment name vert colorFormat test cost elseHandler =>
      [lowWord 'k' "ernel", lowWord 'f' "n", name.print, printOpen, vert.print,
        printClose, lowWord 'o' "ver", lowWord 'f' "ragments", printArrow,
        lowWord 'c' "olor", printInteger colorFormat, lowWord 'd' "epth",
        depthTestPrint test, lowWord 'c' "ost", printInteger cost,
        lowWord 'e' "lse", elseHandler.print, printSemicolon]
  | .pipeline name family geom frag cull front samples test depthWrite depthFormat
      colorFormat blend elseHandler =>
      [lowWord 'p' "ipeline", name.print, lowWord 'f' "or", familyPrint family,
        printOpenBrace, lowWord 'g' "eometry", geom.print, printSemicolon,
        lowWord 'r' "aster", printOpenBrace, lowWord 'c' "ull", cullPrint cull,
        printSemicolon, lowWord 'f' "ront", frontPrint front, printSemicolon,
        lowWord 's' "amples", printInteger samples, printSemicolon,
        printCloseBrace, lowWord 'd' "epth", printOpenBrace, lowWord 't' "est",
        depthTestPrint test, printSemicolon, lowWord 'w' "rite",
        printInteger depthWrite, printSemicolon, lowWord 'f' "ormat",
        printInteger depthFormat, printSemicolon, printCloseBrace,
        lowWord 'f' "ragment", frag.print, printSemicolon, lowWord 't' "argets",
        printOpenBrace, lowWord 'c' "olor", printInteger colorFormat,
        lowWord 'b' "lend", blendPrint blend, printSemicolon, printCloseBrace,
        lowWord 'e' "lse", elseHandler.print, printSemicolon, printCloseBrace]
  | .draw pipeline groups args targets elseHandler =>
      [lowWord 'd' "raw", printOpenBrace, lowWord 'p' "ipeline", pipeline.print,
        printSemicolon, lowWord 'g' "roups", printInteger groups, printSemicolon,
        lowWord 'a' "rgs", args.print, printSemicolon, lowWord 't' "argets",
        targets.print, printSemicolon, lowWord 'e' "lse", elseHandler.print,
        printSemicolon, printCloseBrace]

/-- Exact productions are the value of the printed pieces. Parsing, printing
    and inversion therefore share one definition; the English spelling lives
    in `printPieces` (one `lowWord` per keyword, `printInteger` per number,
    braces for pipeline and draw blocks). -/
def RenderTree.production : RenderTree form → List Token → Prop
  | tree => fun tokens => tokens = (tree.printPieces.map PrintedToken.value)

def RenderParse (text : RawText) (tree : RenderTree form) : Prop :=
  Text.Parse (tokenGrammar (fun tokens (tree : RenderTree form) => tree.production tokens)) text tree

def RenderTree.print (tree : RenderTree form) : RawText :=
  PrintedToken.render tree.printPieces

theorem render_production_print (tree : RenderTree form) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  rfl

end Gabbro.Core.Ast.LowLevel.AccelRender
