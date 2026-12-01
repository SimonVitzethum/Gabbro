module

public import Core.Ast.LowLevel.Accel.Render.State
public import Core.Ast.LowLevel.Accel.Render.Syntax
public import Core.Ast.LowLevel.Accel.Dispatch.State
public import Core.Ast.LowLevel.Accel.Memory

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- Observable outcome of one rendering interaction. Every refusal takes an
    explicit else channel; no interaction halts. -/
inductive RenderResult where
  | geometryOk (geom : Nat)
  | fragmentOk (frag : Nat)
  | pipelineOk (pipe : Nat)
  | drawSubmitted (pipe groups : Nat)
  | drawCompleted (pipe groups : Nat)
  | pending
  | elseRender (handler : Nat)
  deriving DecidableEq

def RenderResult.channel : RenderResult → Option Nat
  | .elseRender handler => some handler
  | _ => none

def RenderResult.halts : RenderResult → Bool
  | _ => false

/-- The machine instructions of the four rendering forms. Indices name slots
    of the render frame; raster, depth and target parameters are the typed
    pipeline state of the selected row. -/
inductive RenderInstruction where
  | declareGeometry (geom handler : Nat)
  | declareFragment (frag handler : Nat)
  | installPipeline (family : RenderFamily) (geom frag : Nat) (cull : CullMode)
      (front : FrontFace) (samples : Nat) (test : DepthTest)
      (depthWrite depthFormat colorFormat : Nat) (blend : BlendMode)
      (handler : Nat)
  | submitDraw (pipe groups handler : Nat)
  | completeDraw (pipe handler : Nat)
  deriving DecidableEq

/-- The concrete row selected by a pipeline family literal. The vendor path
    selects the vendor row, which is never well formed. -/
def rowOfFamily : RenderFamily → RenderRow
  | .rdna => RenderRow.rdna
  | .cdna => RenderRow.cdna
  | .xe => RenderRow.xe
  | .vendor => RenderRow.vendor

/-- The rendering frame over the existing accelerator dispatch machine. There
    is no second program point, queue, fence, completion answer or budget:
    `dispatch` is the `AccelDispatchState` of the accelerator, and draws move
    from submitted to completed by the same fence rule as `Accel/Dispatch`.
    Geometries, fragments and pipelines are the resolved render tables; the
    target regions are the held authority for the bound color targets. -/
structure RenderState where
  dispatch : AccelDispatchState := {}
  geometries : List GeometryDecl := []
  fragments : List FragmentDecl := []
  pipelines : List PipelineDecl := []
  targetRegions : List AccelRegion := []

/-- Admitting one geometry declaration checks the body-derived counts under
    the declared maxima, the body-derived primitive indices under the
    body-derived vertex count, the single uniform `mesh.counts` derived from
    the body, and the body-derived cost covered by the bound. -/
def geometryAdmissible (s : RenderState) (geom : Nat) : Bool :=
  match s.geometries[geom]? with
  | none => false
  | some decl =>
      countsUnderMax decl && indicesInRange decl &&
        countsOnceUniform decl && bodyCostCovered decl.body decl.cost

/-- Admitting one fragment declaration checks quad-uniform derivatives derived
    from the body and the body-derived cost covered by the bound; target
    binding is decided at the pipeline. -/
def fragmentAdmissible (s : RenderState) (frag : Nat) : Bool :=
  match s.fragments[frag]? with
  | none => false
  | some decl => quadUniform decl && bodyCostCovered decl.body decl.cost

/-- Admitting one pipeline checks the row, the geometry/fragment match, the
    declared limits against the row, the raster/depth/target support, the
    fragment writes bound to the targets, and both body-derived costs.
    Early-Z changes speed only: it is not a meaning. -/
def pipelineAdmissible (s : RenderState) (family : RenderFamily)
    (geom frag : Nat) (samples depthFormat colorFormat : Nat) : Bool :=
  match s.geometries[geom]?, s.fragments[frag]? with
  | some g, some f =>
      let r := rowOfFamily family
      r.wellFormed && fieldsMatch g.fields f.fields &&
        decide (g.maxV ≤ r.maxVertices ∧ g.maxP ≤ r.maxPrimitives) &&
        decide (samples ∈ r.samples) &&
        decide (depthFormat ∈ r.depthFormats) &&
        decide (colorFormat ∈ r.colorFormats) &&
        targetsBoundFormat f [⟨colorFormat, .opaque⟩, ⟨colorFormat, .alpha⟩,
          ⟨colorFormat, .additive⟩] &&
        costsBounded g.body f.body g.cost f.cost
  | _, _ => false

/-- The held target authority covers the pipeline: the bound targets fit into
    the held regions. -/
def targetsHeld (s : RenderState) (pipe : Nat) : Bool :=
  match s.pipelines[pipe]? with
  | none => false
  | some p => decide (p.targets.length ≤ s.targetRegions.length)

/-- A draw is admitted when its pipeline exists, its targets are held, and
    its group count is positive. Argument and target layouts are typed by
    construction. -/
def drawAdmissible (s : RenderState) (pipe groups : Nat) : Bool :=
  match s.pipelines[pipe]? with
  | none => false
  | some _ => targetsHeld s pipe && decide (0 < groups)

/-- The regions one draw writes: the bound target slots of its pipeline. The
    rasterizer reads the body-derived indices and writes only these slots. -/
def drawWrittenRegions (s : RenderState) (pipe : Nat) : List Nat :=
  match s.pipelines[pipe]? with
  | none => []
  | some p => List.range p.targets.length

/-- The indices the rasterizer reads for one geometry: derived from its body. -/
def rasterReads (s : RenderState) (geom : Nat) : List Nat :=
  match s.geometries[geom]? with
  | none => []
  | some decl => bodyIndices decl.body

/-- The emitted vertex count the rasterizer reads against: derived from the
    same body. -/
def rasterEmitted (s : RenderState) (geom : Nat) : Nat :=
  match s.geometries[geom]? with
  | none => 0
  | some decl => bodyEmitV decl.body

/-- Advance the shared program point of the dispatch machine. -/
def advanceDispatch (s : RenderState) : RenderState :=
  { s with dispatch := { s.dispatch with pc := s.dispatch.pc + 1 } }

/-- Declaring a geometry either admits it or takes the else channel. -/
def evaluateGeometry (s : RenderState) (geom handler : Nat) :
    Option (RenderState × RenderResult) :=
  if geometryAdmissible s geom = false then
    some (s, .elseRender handler)
  else
    some (advanceDispatch s, .geometryOk geom)

/-- Declaring a fragment either admits it or takes the else channel. -/
def evaluateFragment (s : RenderState) (frag handler : Nat) :
    Option (RenderState × RenderResult) :=
  if fragmentAdmissible s frag = false then
    some (s, .elseRender handler)
  else
    some (advanceDispatch s, .fragmentOk frag)

/-- Installing a pipeline records the typed pipeline value. The fragment
    formats bound at install time are the writes the draw performs. -/
def evaluatePipeline (s : RenderState) (family : RenderFamily)
    (geom frag : Nat) (cull : CullMode) (front : FrontFace) (samples : Nat)
    (test : DepthTest) (depthWrite depthFormat colorFormat : Nat)
    (blend : BlendMode) (handler : Nat) :
    Option (RenderState × RenderResult) :=
  if pipelineAdmissible s family geom frag samples depthFormat colorFormat = false then
    some (s, .elseRender handler)
  else
    match s.geometries[geom]?, s.fragments[frag]? with
    | some g, some f =>
        let r := rowOfFamily family
        let pipe : PipelineDecl :=
          ⟨r, g.fields, f.fields, f.colorFormats, ⟨cull, front, samples⟩,
            ⟨test, depthWrite == 1, depthFormat⟩,
            [⟨colorFormat, blend⟩], g.cost, f.cost⟩
        let next : RenderState :=
          { advanceDispatch s with pipelines := s.pipelines ++ [pipe] }
        some (next, .pipelineOk s.pipelines.length)
    | _, _ => some (s, .elseRender handler)

/-- Submitting a draw records one dispatch packet on the shared queue. The
    fence target is the group count; completion follows the dispatch fence
    rule. -/
def evaluateDraw (s : RenderState) (pipe groups handler : Nat) :
    Option (RenderState × RenderResult) :=
  if drawAdmissible s pipe groups = false then
    some (s, .elseRender handler)
  else
    let disp := { (advanceDispatch s).dispatch with submitted :=
      ⟨pipe, ⟨pipe, s.dispatch.layout⟩, ⟨pipe, s.dispatch.layout⟩, groups⟩ ::
        s.dispatch.submitted }
    let next : RenderState := { advanceDispatch s with dispatch := disp }
    some (next, .drawSubmitted pipe groups)

/-- Completing a draw is the device answer of the dispatch machine: the fence
    must have reached the packet. A reached fence moves it to completed; an
    exhausted budget takes the else channel; otherwise the queue stays
    pending. This is the same fence rule as `AccelDispatch.evaluateCompletion`. -/
def evaluateDrawCompletion (s : RenderState) (pipe handler : Nat) :
    Option (RenderState × RenderResult) :=
  match s.dispatch.submitted.find? (fun e => e.device == pipe) with
  | none => some (s, .elseRender handler)
  | some entry =>
      if s.dispatch.completionAnswer = true ∧ s.dispatch.fenceValue ≥ entry.fence then
        let disp := { (advanceDispatch s).dispatch with
          submitted := s.dispatch.submitted.filter (fun e => e.device != pipe)
          completed := entry :: s.dispatch.completed }
        let next : RenderState := { advanceDispatch s with dispatch := disp }
        some (next, .drawCompleted entry.device entry.fence)
      else if s.dispatch.budget = 0 then
        some (advanceDispatch s, .elseRender handler)
      else
        some (s, .pending)

def RenderInstruction.evaluate (op : RenderInstruction)
    (s : RenderState) : Option (RenderState × RenderResult) :=
  match op with
  | .declareGeometry geom handler => evaluateGeometry s geom handler
  | .declareFragment frag handler => evaluateFragment s frag handler
  | .installPipeline family geom frag cull front samples test dw df cf blend handler =>
      evaluatePipeline s family geom frag cull front samples test dw df cf blend handler
  | .submitDraw pipe groups handler => evaluateDraw s pipe groups handler
  | .completeDraw pipe handler => evaluateDrawCompletion s pipe handler

/-- The arrival scope binds every declared name. Family literals need no
    scope: they select the catalogue row directly. -/
structure RenderScope where
  geometries : List Identifier := []
  fragments : List Identifier := []
  pipelines : List Identifier := []
  handlers : List Identifier := []

def RenderScope.geometry (scope : RenderScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.geometries.map Subtype.val)

def RenderScope.fragment (scope : RenderScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.fragments.map Subtype.val)

def RenderScope.pipeline (scope : RenderScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.pipelines.map Subtype.val)

def RenderScope.handler (scope : RenderScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateRender (scope : RenderScope) :
    RenderTree form → Option RenderInstruction
  | .geometryMeshGrid name _ _ _ _ _ _ _ elseHandler => do
      let g ← scope.geometry name
      let h ← scope.handler elseHandler
      some (.declareGeometry g h)
  | .geometryMeshIndexed name _ _ _ _ _ _ _ _ elseHandler => do
      let g ← scope.geometry name
      let h ← scope.handler elseHandler
      some (.declareGeometry g h)
  | .geometryLaunchGrid name _ _ _ _ _ _ elseHandler => do
      let g ← scope.geometry name
      let h ← scope.handler elseHandler
      some (.declareGeometry g h)
  | .geometryLaunchIndexed name _ _ _ _ _ _ _ elseHandler => do
      let g ← scope.geometry name
      let h ← scope.handler elseHandler
      some (.declareGeometry g h)
  | .fragment name _ _ _ _ elseHandler => do
      let f ← scope.fragment name
      let h ← scope.handler elseHandler
      some (.declareFragment f h)
  | .pipeline name family geom frag cull front samples test dw df cf blend elseHandler => do
      let g ← scope.geometry geom
      let f ← scope.fragment frag
      let h ← scope.handler elseHandler
      let _ ← scope.pipeline name
      some (.installPipeline family g f cull front samples test dw df cf blend h)
  | .draw pipe groups _ _ elseHandler => do
      let p ← scope.pipeline pipe
      let h ← scope.handler elseHandler
      some (.submitDraw p groups h)

def RenderElaborationResult (tree : RenderTree form) (scope : RenderScope)
    (op : RenderInstruction) : Prop :=
  match tree with
  | .geometryMeshGrid name _ _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .geometryMeshIndexed name _ _ _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .geometryLaunchGrid name _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .geometryLaunchIndexed name _ _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .fragment name _ _ _ _ elseHandler =>
      ∃ f h, scope.fragment name = some f ∧ scope.handler elseHandler = some h ∧
        op = .declareFragment f h
  | .pipeline name family geom frag cull front samples test dw df cf blend elseHandler =>
      ∃ g f h, scope.geometry geom = some g ∧
        scope.fragment frag = some f ∧ scope.handler elseHandler = some h ∧
        op = .installPipeline family g f cull front samples test dw df cf blend h
  | .draw pipe groups _ _ elseHandler =>
      ∃ p h, scope.pipeline pipe = some p ∧
        scope.handler elseHandler = some h ∧
        op = .submitDraw p groups h

end Gabbro.Core.Ast.LowLevel.AccelRender
