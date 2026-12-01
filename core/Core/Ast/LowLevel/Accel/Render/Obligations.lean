module

public import Core.Ast.LowLevel.Accel.Render.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Text

/-- Every rendering form prints to exactly its canonical token production. -/
def RenderPrintAussage : Prop :=
  ∀ (form : RenderForm) (tree : RenderTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a geometry, fragment, pipeline or handler. -/
def RenderElaborateAussage : Prop :=
  ∀ (form : RenderForm) (tree : RenderTree form) (scope : RenderScope)
    (op : RenderInstruction),
    elaborateRender scope tree = some op →
      RenderElaborationResult tree scope op

/-- A refused declaration takes the else channel with an unchanged frame. -/
def RenderElseAussage : Prop :=
  (∀ s geom handler, geometryAdmissible s geom = false →
    evaluateGeometry s geom handler = some (s, .elseRender handler)) ∧
  (∀ s frag handler, fragmentAdmissible s frag = false →
    evaluateFragment s frag handler = some (s, .elseRender handler)) ∧
  (∀ s family geom frag cull front samples test dw df cf blend handler,
    pipelineAdmissible s family geom frag samples df cf = false →
    evaluatePipeline s family geom frag cull front samples test dw df cf blend handler =
      some (s, .elseRender handler)) ∧
  (∀ s pipe groups handler, drawAdmissible s pipe groups = false →
    evaluateDraw s pipe groups handler = some (s, .elseRender handler))

/-- No rendering interaction halts. -/
def RenderNoHaltAussage : Prop :=
  ∀ (op : RenderInstruction) (s : RenderState)
    (next : RenderState) (r : RenderResult),
    op.evaluate s = some (next, r) → r.halts = false

/-- In every run of an accepted draw, the draw writes only into the held
    target regions: every written slot lies below the held region count. -/
def RenderTargetsWrittenOnlyAussage : Prop :=
  ∀ (s : RenderState) pipe groups handler (next : RenderState) (r : RenderResult),
    evaluateDraw s pipe groups handler = some (next, r) →
    r = .drawSubmitted pipe groups →
    targetsHeld s pipe = true ∧
      ∀ region ∈ drawWrittenRegions s pipe, region < s.targetRegions.length

/-- In every run of an accepted geometry kernel, each index the rasterizer
    reads lies below the emitted vertex count derived from the same body. -/
def RenderIndexInBoundsAussage : Prop :=
  ∀ (s : RenderState) geom,
    geometryAdmissible s geom = true →
    ∀ i ∈ rasterReads s geom, i < rasterEmitted s geom

/-- In every run of an accepted geometry kernel, each group executes
    `mesh.counts` exactly once in group-uniform control flow. -/
def RenderCountsOnceAussage : Prop :=
  ∀ (s : RenderState) geom decl,
    s.geometries[geom]? = some decl →
    geometryAdmissible s geom = true →
    bodyCountsCalls decl.body = 1 ∧ bodyCountsUniform decl.body = true

/-- A completed draw is one that was submitted on its pipeline and whose
    fence the device has reached on the shared dispatch queue; it moves into
    the completed ledger of the dispatch machine. -/
def RenderCompletionAussage : Prop :=
  ∀ (s : RenderState) pipe handler
    (next : RenderState) (p g : Nat),
    evaluateDrawCompletion s pipe handler = some (next, .drawCompleted p g) →
      ∃ entry ∈ s.dispatch.submitted, entry.device = p ∧ p = pipe ∧
        entry.fence = g ∧ s.dispatch.fenceValue ≥ g ∧
        entry ∈ next.dispatch.completed

/-- Exhausting the declared budget takes the else channel and records no
    completion on the shared queue. -/
def RenderBudgetAussage : Prop :=
  ∀ (s : RenderState) pipe handler (next : RenderState),
    s.dispatch.budget = 0 →
    s.dispatch.submitted.find? (fun e => e.device == pipe) ≠ none →
    s.dispatch.completionAnswer = false →
    evaluateDrawCompletion s pipe handler = some (next, .elseRender handler) →
      next.dispatch.completed = s.dispatch.completed

/-- Joint satisfiability over a real program: a mesh-grid kernel body, an
    indexed kernel body, a fragment kernel body, a pipeline and a driver draw
    submit with its device completion, all admitted together. -/
def RenderSatisfiableAussage : Prop :=
  ∃ (s : RenderState) (mid next done : RenderState),
    s.geometries.length = 2 ∧ s.fragments.length = 1 ∧
    geometryAdmissible s 0 = true ∧ geometryAdmissible s 1 = true ∧
    fragmentAdmissible s 0 = true ∧
    pipelineAdmissible s .rdna 0 0 4 1 1 = true ∧
    targetsHeld mid 0 = true ∧
    evaluatePipeline s .rdna 0 0 .back .ccw 4 .less 1 1 1 .alpha 7 =
      some (mid, .pipelineOk 0) ∧
    drawAdmissible mid 0 3 = true ∧
    evaluateDraw mid 0 3 7 = some (next, .drawSubmitted 0 3) ∧
    evaluateDrawCompletion
      { next with dispatch :=
        { next.dispatch with fenceValue := 3, completionAnswer := true, budget := 1 } } 0 7 =
      some (done, .drawCompleted 0 3)

/-- Refused: geometry output and fragment input disagree in type or
    interpolation on some field. -/
def RenderMismatchRefusedAussage : Prop :=
  ∃ (g f : List VertexField),
    g ≠ f ∧ fieldsMatch g f = false

/-- Refused: the body-derived emitted counts exceed the declared maxima. -/
def RenderCountsRefusedAussage : Prop :=
  ∃ decl : GeometryDecl,
    (bodyEmitV decl.body > decl.maxV ∨ bodyEmitP decl.body > decl.maxP) ∧
    countsUnderMax decl = false

/-- Refused: some body-derived primitive index names no emitted vertex of the
    same body. -/
def RenderIndexRefusedAussage : Prop :=
  ∃ decl : GeometryDecl,
    (∃ i ∈ bodyIndices decl.body, bodyEmitV decl.body ≤ i) ∧
    indicesInRange decl = false

/-- Refused: the body runs `mesh.counts` not exactly once, or not uniformly. -/
def RenderCountsOnceRefusedAussage : Prop :=
  ∃ decl : GeometryDecl,
    (bodyCountsCalls decl.body ≠ 1 ∨ bodyCountsUniform decl.body = false) ∧
    countsOnceUniform decl = false

/-- Refused: the body runs derivatives outside quad-uniform control flow. -/
def RenderDerivRefusedAussage : Prop :=
  ∃ frag : FragmentDecl,
    bodyDerivUniform frag.body = false ∧ quadUniform frag = false

/-- Refused: a fragment writes a target it was not bound with. -/
def RenderTargetsRefusedAussage : Prop :=
  ∃ (frag : FragmentDecl) (targets : List TargetParam),
    (∃ f ∈ frag.colorFormats, f ∉ (targets.map TargetParam.format)) ∧
    targetsBoundFormat frag targets = false

/-- Refused: the body-derived cost exceeds some stage bound. -/
def RenderCostRefusedAussage : Prop :=
  ∃ (geomBody fragBody : List RenderGuardedOp) (geom frag : Option Nat),
    (bodyCostCovered geomBody geom = false ∨
      bodyCostCovered fragBody frag = false) ∧
    costsBounded geomBody fragBody geom frag = false

/-- Refused: the vendor path selects no catalogue row. -/
def RenderVendorRefusedAussage : Prop :=
  ¬ (rowOfFamily .vendor).gut

/-- The complete proved statement of the rendering family. -/
def RenderFormAussage : Prop :=
  RenderPrintAussage ∧ RenderElaborateAussage ∧ RenderSatisfiableAussage

def RenderAussage : Prop :=
  RenderFormAussage ∧ RenderElseAussage ∧ RenderNoHaltAussage ∧
    RenderTargetsWrittenOnlyAussage ∧ RenderIndexInBoundsAussage ∧
    RenderCountsOnceAussage ∧ RenderCompletionAussage ∧ RenderBudgetAussage ∧
    RenderMismatchRefusedAussage ∧ RenderCountsRefusedAussage ∧
    RenderIndexRefusedAussage ∧ RenderCountsOnceRefusedAussage ∧
    RenderDerivRefusedAussage ∧ RenderTargetsRefusedAussage ∧
    RenderCostRefusedAussage ∧ RenderVendorRefusedAussage

end Gabbro.Core.Ast.LowLevel.AccelRender
