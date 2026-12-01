module

public import Core.Ast.LowLevel.Accel.Render.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Text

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
    of the machine frame; raster, depth and target parameters are the typed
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

/-- The neutral rendering part of the machine frame. Geometries, fragments
    and pipelines are resolved declarations; draws move from submitted to
    completed on the device answer within the declared budget. The pipeline
    is a typed value of the image (`accel_pipeline<NAME>`); the draw packet
    is its typed layout. The compiler generates no launch path. -/
structure RenderMachineState where
  pc : Nat := 0
  geometries : List GeometryDecl := []
  fragments : List FragmentDecl := []
  pipelines : List PipelineDecl := []
  submitted : List (Nat × Nat) := []
  completed : List (Nat × Nat) := []
  fenceValue : Nat := 0
  completionAnswer : Bool := false
  budget : Nat := 0

/-- Admitting one geometry declaration checks its counts under its maxima,
    its primitive indices under its vertex count, the single uniform
    `mesh.counts`, and its own cost bound. -/
def geometryAdmissible (s : RenderMachineState) (geom : Nat) : Bool :=
  match s.geometries[geom]? with
  | none => false
  | some decl =>
      countsUnderMax decl && indicesInRange decl &&
        countsOnceUniform decl && decide (decl.cost.isSome = true)

/-- Admitting one fragment declaration checks quad-uniform derivatives and
    its own cost bound; target binding is decided at the pipeline. -/
def fragmentAdmissible (s : RenderMachineState) (frag : Nat) : Bool :=
  match s.fragments[frag]? with
  | none => false
  | some decl => quadUniform decl && decide (decl.cost.isSome = true)

/-- Admitting one pipeline checks the row, the geometry/fragment match, the
    declared limits against the row, the raster/depth/target support, and
    both cost bounds. Early-Z changes only speed: it is not a meaning. -/
def pipelineAdmissible (s : RenderMachineState) (family : RenderFamily)
    (geom frag : Nat) (samples depthFormat colorFormat : Nat) : Bool :=
  match s.geometries[geom]?, s.fragments[frag]? with
  | some g, some f =>
      let r := rowOfFamily family
      decide (r.gut) && fieldsMatch g.fields f.fields &&
        decide (g.maxV ≤ r.maxVertices ∧ g.maxP ≤ r.maxPrimitives) &&
        decide (samples ∈ r.samples) &&
        decide (depthFormat ∈ r.depthFormats) &&
        decide (colorFormat ∈ r.colorFormats) &&
        targetsBoundFormat f [⟨colorFormat, .opaque⟩, ⟨colorFormat, .alpha⟩,
          ⟨colorFormat, .additive⟩] &&
        costsBounded g.cost f.cost
  | _, _ => false

/-- A draw is admitted when its pipeline exists and its group count is
    positive. Argument and target layouts are typed by construction. -/
def drawAdmissible (s : RenderMachineState) (pipe groups : Nat) : Bool :=
  match s.pipelines[pipe]? with
  | none => false
  | some _ => decide (0 < groups)

/-- Declaring a geometry either admits it or takes the else channel. -/
def evaluateGeometry (s : RenderMachineState) (geom handler : Nat) :
    Option (RenderMachineState × RenderResult) :=
  if geometryAdmissible s geom = false then
    some (s, .elseRender handler)
  else
    some ({ s with pc := s.pc + 1 }, .geometryOk geom)

/-- Declaring a fragment either admits it or takes the else channel. -/
def evaluateFragment (s : RenderMachineState) (frag handler : Nat) :
    Option (RenderMachineState × RenderResult) :=
  if fragmentAdmissible s frag = false then
    some (s, .elseRender handler)
  else
    some ({ s with pc := s.pc + 1 }, .fragmentOk frag)

/-- Installing a pipeline records the typed pipeline value in the image. -/
def evaluatePipeline (s : RenderMachineState) (family : RenderFamily)
    (geom frag : Nat) (cull : CullMode) (front : FrontFace) (samples : Nat)
    (test : DepthTest) (depthWrite depthFormat colorFormat : Nat)
    (blend : BlendMode) (handler : Nat) :
    Option (RenderMachineState × RenderResult) :=
  if pipelineAdmissible s family geom frag samples depthFormat colorFormat = false then
    some (s, .elseRender handler)
  else
    match s.geometries[geom]?, s.fragments[frag]? with
    | some g, some f =>
        let r := rowOfFamily family
        let pipe : PipelineDecl :=
          ⟨r, g.fields, f.fields, ⟨cull, front, samples⟩,
            ⟨test, depthWrite == 1, depthFormat⟩,
            [⟨colorFormat, blend⟩], g.cost, f.cost⟩
        some ({ s with pc := s.pc + 1, pipelines := s.pipelines ++ [pipe] },
          .pipelineOk s.pipelines.length)
    | _, _ => some (s, .elseRender handler)

/-- Submitting a draw records the typed draw packet. -/
def evaluateDraw (s : RenderMachineState) (pipe groups handler : Nat) :
    Option (RenderMachineState × RenderResult) :=
  if drawAdmissible s pipe groups = false then
    some (s, .elseRender handler)
  else
    some ({ s with pc := s.pc + 1,
      submitted := (pipe, groups) :: s.submitted }, .drawSubmitted pipe groups)

/-- Completing a draw is a device answer: the fence must have reached the
    packet. A reached fence moves it to completed; an exhausted budget takes
    the else channel; otherwise the queue stays pending. -/
def evaluateDrawCompletion (s : RenderMachineState) (pipe handler : Nat) :
    Option (RenderMachineState × RenderResult) :=
  match s.submitted.find? (fun e => e.1 == pipe) with
  | none => some (s, .elseRender handler)
  | some entry =>
      if s.completionAnswer = true ∧ s.fenceValue ≥ entry.2 then
        some ({ s with pc := s.pc + 1,
          submitted := s.submitted.filter (fun e => e.1 != pipe),
          completed := entry :: s.completed }, .drawCompleted entry.1 entry.2)
      else if s.budget = 0 then
        some ({ s with pc := s.pc + 1 }, .elseRender handler)
      else
        some (s, .pending)

def RenderInstruction.evaluate (op : RenderInstruction)
    (s : RenderMachineState) : Option (RenderMachineState × RenderResult) :=
  match op with
  | .declareGeometry geom handler => evaluateGeometry s geom handler
  | .declareFragment frag handler => evaluateFragment frag handler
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
  | .geometryMeshGrid name _ _ _ _ _ _ elseHandler => do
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
  | .geometryLaunchIndexed name _ _ _ _ _ _ _ _ elseHandler => do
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
  | .draw pipeline groups _ _ elseHandler => do
      let p ← scope.pipeline pipeline
      let h ← scope.handler elseHandler
      some (.submitDraw p groups h)

def RenderElaborationResult (tree : RenderTree form) (scope : RenderScope)
    (op : RenderInstruction) : Prop :=
  match tree with
  | .geometryMeshGrid name _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .geometryMeshIndexed name _ _ _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .geometryLaunchGrid name _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .geometryLaunchIndexed name _ _ _ _ _ _ _ _ elseHandler =>
      ∃ g h, scope.geometry name = some g ∧ scope.handler elseHandler = some h ∧
        op = .declareGeometry g h
  | .fragment name _ _ _ _ elseHandler =>
      ∃ f h, scope.fragment name = some f ∧ scope.handler elseHandler = some h ∧
        op = .declareFragment f h
  | .pipeline name family geom frag cull front samples test dw df cf blend elseHandler =>
      ∃ g f h, scope.geometry geom = some g ∧
        scope.fragment frag = some f ∧ scope.handler elseHandler = some h ∧
        op = .installPipeline family g f cull front samples test dw df cf blend h
  | .draw pipeline groups _ _ elseHandler =>
      ∃ p h, scope.pipeline pipeline = some p ∧
        scope.handler elseHandler = some h ∧
        op = .submitDraw p groups h

end Gabbro.Core.Ast.LowLevel.AccelRender
