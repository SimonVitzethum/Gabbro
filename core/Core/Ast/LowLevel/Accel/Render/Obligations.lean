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
  ∀ (op : RenderInstruction) (s : RenderMachineState)
    (next : RenderMachineState) (r : RenderResult),
    op.evaluate s = some (next, r) → r.halts = false

/-- A completed draw is one that was submitted on its pipeline and whose
    fence the device has reached; it moves into the completed ledger. -/
def RenderCompletionAussage : Prop :=
  ∀ (s : RenderMachineState) pipe handler
    (next : RenderMachineState) (p g : Nat),
    evaluateDrawCompletion s pipe handler = some (next, .drawCompleted p g) →
      (p, g) ∈ s.submitted ∧ p = pipe ∧ s.fenceValue ≥ g ∧
      (p, g) ∈ next.completed

/-- Exhausting the declared budget takes the else channel and records no
    completion. -/
def RenderBudgetAussage : Prop :=
  ∀ (s : RenderMachineState) pipe handler (next : RenderMachineState),
    s.budget = 0 →
    s.submitted.find? (fun e => e.1 == pipe) ≠ none →
    s.completionAnswer = false →
    evaluateDrawCompletion s pipe handler = some (next, .elseRender handler) →
      next.completed = s.completed

/-- Joint satisfiability over a real program: a mesh-grid kernel, an
    indexed vertex-style kernel, a fragment kernel, a pipeline and a driver
    draw submit with its device completion, all admitted together. -/
def RenderSatisfiableAussage : Prop :=
  ∃ (s : RenderMachineState) (next mid done : RenderMachineState),
    s.geometries.length = 2 ∧ s.fragments.length = 1 ∧
    geometryAdmissible s 0 = true ∧ geometryAdmissible s 1 = true ∧
    fragmentAdmissible s 0 = true ∧
    pipelineAdmissible s .rdna 0 0 4 1 1 = true ∧
    evaluatePipeline s .rdna 0 0 .back .ccw 4 .less 1 1 1 .alpha 7 =
      some (mid, .pipelineOk 0) ∧
    drawAdmissible mid 0 3 = true ∧
    evaluateDraw mid 0 3 7 = some (next, .drawSubmitted 0 3) ∧
    evaluateDrawCompletion
      { next with fenceValue := 3, completionAnswer := true, budget := 1 } 0 7 =
      some (done, .drawCompleted 0 3)

/-- Refused: geometry output and fragment input disagree in type or
    interpolation on some field. -/
def RenderMismatchRefusedAussage : Prop :=
  ∃ (g f : List VertexField),
    g ≠ f ∧ fieldsMatch g f = false

/-- Refused: emitted counts exceed the declared maxima. -/
def RenderCountsRefusedAussage : Prop :=
  ∃ decl : GeometryDecl,
    (decl.maxV < decl.emitV ∨ decl.maxP < decl.emitP) ∧
    countsUnderMax decl = false

/-- Refused: some primitive index names no emitted vertex. -/
def RenderIndexRefusedAussage : Prop :=
  ∃ decl : GeometryDecl,
    (∃ i ∈ decl.indices, decl.emitV ≤ i) ∧ indicesInRange decl = false

/-- Refused: `mesh.counts` did not run exactly once, or not uniformly. -/
def RenderCountsOnceRefusedAussage : Prop :=
  ∃ decl : GeometryDecl,
    (decl.countsCalls ≠ 1 ∨ decl.countsUniform = false) ∧
    countsOnceUniform decl = false

/-- Refused: derivatives ran outside quad-uniform control flow. -/
def RenderDerivRefusedAussage : Prop :=
  ∃ frag : FragmentDecl,
    frag.derivUniform = false ∧ quadUniform frag = false

/-- Refused: a fragment writes a target it was not bound with. -/
def RenderTargetsRefusedAussage : Prop :=
  ∃ (frag : FragmentDecl) (targets : List TargetParam),
    (∃ f ∈ frag.colorFormats, f ∉ (targets.map TargetParam.format)) ∧
    targetsBoundFormat frag targets = false

/-- Refused: some stage carries no cost bound. -/
def RenderCostRefusedAussage : Prop :=
  ∃ (geom frag : Option Nat),
    (geom.isSome = false ∨ frag.isSome = false) ∧
    costsBounded geom frag = false

/-- Refused: the vendor path selects no catalogue row. -/
def RenderVendorRefusedAussage : Prop :=
  ¬ (rowOfFamily .vendor).gut

/-- The complete proved statement of the rendering family. -/
def RenderFormAussage : Prop :=
  RenderPrintAussage ∧ RenderElaborateAussage ∧ RenderSatisfiableAussage

def RenderAussage : Prop :=
  RenderFormAussage ∧ RenderElseAussage ∧ RenderNoHaltAussage ∧
    RenderCompletionAussage ∧ RenderBudgetAussage ∧
    RenderMismatchRefusedAussage ∧ RenderCountsRefusedAussage ∧
    RenderIndexRefusedAussage ∧ RenderCountsOnceRefusedAussage ∧
    RenderDerivRefusedAussage ∧ RenderTargetsRefusedAussage ∧
    RenderCostRefusedAussage ∧ RenderVendorRefusedAussage

end Gabbro.Core.Ast.LowLevel.AccelRender
