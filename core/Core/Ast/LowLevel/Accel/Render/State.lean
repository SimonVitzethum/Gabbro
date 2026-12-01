module

public import Core.Ast.LowLevel.Accel.Render.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Text

/-- Interpolation of one vertex field. `clip` marks the mandatory position
    field; `smooth` and `flat` are the two remaining modes. -/
inductive Interp where
  | smooth
  | flat
  | clip
  deriving DecidableEq, Repr

/-- One vertex field: its type identity and its interpolation. -/
structure VertexField where
  typeId : Nat
  interp : Interp
  deriving DecidableEq, Repr

/-- The source of one geometry group: a grid count or an indexed list with a
    topology, each with its workgroup size. Lane identity follows the compute
    kernel rule: one lane per referenced vertex. -/
inductive GeometrySource where
  | grid (gridN groupG : Nat)
  | indexed (idx topo groupG : Nat)
  deriving DecidableEq, Repr

/-- The output of one geometry kernel: a mesh with vertex and primitive
    limits, or an amplification launch with a group limit and a payload. -/
inductive GeometryOutput where
  | mesh (vert prim maxV maxP : Nat)
  | launch (kernel payload maxG : Nat)
  deriving DecidableEq, Repr

/-- One geometry declaration as the checker sees it: its source, its vertex
    fields, its emitted counts and indices, how often `mesh.counts` ran and
    whether that call was group-uniform, and its cost bound. -/
structure GeometryDecl where
  source : GeometrySource
  fields : List VertexField
  maxV : Nat
  maxP : Nat
  emitV : Nat
  emitP : Nat
  indices : List Nat
  countsCalls : Nat
  countsUniform : Bool
  cost : Option Nat
  deriving DecidableEq, Repr

/-- One fragment declaration: its input fields, the formats it writes, whether
    its derivatives ran in quad-uniform control flow, and its cost bound. -/
structure FragmentDecl where
  fields : List VertexField
  colorFormats : List Nat
  derivUniform : Bool
  cost : Option Nat
  deriving DecidableEq, Repr

/-- One pipeline declaration: the selected row, the linked geometry and
    fragment fields, the rasterizer, depth and target parameters, and the
    per-stage cost bounds. -/
structure PipelineDecl where
  row : RenderRow
  geomFields : List VertexField
  fragFields : List VertexField
  raster : RasterParams
  depth : DepthParams
  targets : List TargetParam
  geomCost : Option Nat
  fragCost : Option Nat
  deriving DecidableEq, Repr

/-- Geometry output matches fragment input: same types and same interpolation
    on every field. -/
def fieldsMatch (geom frag : List VertexField) : Bool :=
  decide (geom = frag)

theorem fieldsMatch_iff (geom frag : List VertexField) :
    fieldsMatch geom frag = true ↔ geom = frag := by
  simp only [fieldsMatch, decide_eq_true_eq]

/-- Emitted counts stay under the declared maxima. -/
def countsUnderMax (decl : GeometryDecl) : Bool :=
  decide (decl.emitV ≤ decl.maxV ∧ decl.emitP ≤ decl.maxP)

theorem countsUnderMax_iff (decl : GeometryDecl) :
    countsUnderMax decl = true ↔
      decl.emitV ≤ decl.maxV ∧ decl.emitP ≤ decl.maxP := by
  simp only [countsUnderMax, decide_eq_true_eq]

/-- Every primitive index names an emitted vertex. -/
def indicesInRange (decl : GeometryDecl) : Bool :=
  decl.indices.all (fun i => decide (i < decl.emitV))

theorem indicesInRange_iff (decl : GeometryDecl) :
    indicesInRange decl = true ↔ ∀ i ∈ decl.indices, i < decl.emitV := by
  simp only [indicesInRange, List.all_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]

/-- `mesh.counts` ran exactly once in group-uniform control flow. -/
def countsOnceUniform (decl : GeometryDecl) : Bool :=
  decide (decl.countsCalls = 1 ∧ decl.countsUniform = true)

theorem countsOnceUniform_iff (decl : GeometryDecl) :
    countsOnceUniform decl = true ↔
      decl.countsCalls = 1 ∧ decl.countsUniform = true := by
  simp only [countsOnceUniform, decide_eq_true_eq]

/-- Derivatives and implicit mip levels ran in quad-uniform control flow. -/
def quadUniform (frag : FragmentDecl) : Bool := frag.derivUniform

theorem quadUniform_iff (frag : FragmentDecl) :
    quadUniform frag = true ↔ frag.derivUniform = true := by
  simp only [quadUniform]

/-- Every fragment write names a bound target in its declared format. -/
def targetsBoundFormat (frag : FragmentDecl) (targets : List TargetParam) : Bool :=
  frag.colorFormats.all (fun f => (targets.map TargetParam.format).contains f)

theorem targetsBoundFormat_iff (frag : FragmentDecl) (targets : List TargetParam) :
    targetsBoundFormat frag targets = true ↔
      ∀ f ∈ frag.colorFormats, f ∈ (targets.map TargetParam.format) := by
  simp only [targetsBoundFormat, List.all_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, List.mem_map]

/-- Every stage carries a cost bound. -/
def costsBounded (geom frag : Option Nat) : Bool :=
  decide (geom.isSome = true ∧ frag.isSome = true)

theorem costsBounded_iff (geom frag : Option Nat) :
    costsBounded geom frag = true ↔
      geom.isSome = true ∧ frag.isSome = true := by
  simp only [costsBounded, decide_eq_true_eq]

/-- The joint checker decision for one geometry/fragment pair under one row:
    every rule of the brief holds. -/
def renderAdmissible (row : RenderRow) (geom : GeometryDecl) (frag : FragmentDecl)
    (targets : List TargetParam) : Bool :=
  fieldsMatch geom.fields frag.fields &&
    countsUnderMax geom && indicesInRange geom &&
    countsOnceUniform geom && quadUniform frag &&
    targetsBoundFormat frag targets && costsBounded geom.cost frag.cost

end Gabbro.Core.Ast.LowLevel.AccelRender
