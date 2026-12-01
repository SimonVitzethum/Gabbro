module

public import Core.Ast.LowLevel.Accel.Render.Body
public import Core.Ast.LowLevel.Accel.Render.Family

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
    fields, its declared maxima, the kernel body the facts are derived from,
    and its cost bound. Emitted counts, primitive indices, the `mesh.counts`
    frequency and its uniformity are never stored: they are computed from
    `body` by `bodyEmitV`, `bodyEmitP`, `bodyIndices`, `bodyCountsCalls` and
    `bodyCountsUniform`. -/
structure GeometryDecl where
  source : GeometrySource
  fields : List VertexField
  maxV : Nat
  maxP : Nat
  body : List RenderGuardedOp
  cost : Option Nat
  deriving DecidableEq, Repr

/-- One fragment declaration: its input fields, the formats it writes, the
    kernel body its quad-uniformity is derived from, and its cost bound.
    Quad-uniformity is never stored: it is `bodyDerivUniform body`. -/
structure FragmentDecl where
  fields : List VertexField
  colorFormats : List Nat
  body : List RenderGuardedOp
  cost : Option Nat
  deriving DecidableEq, Repr

/-- One pipeline declaration: the selected row, the linked geometry and
    fragment fields, the fragment formats bound at install time, the
    rasterizer, depth and target parameters, and the per-stage cost bounds.
    `fragFormats` records the fragment writes the draw performs, so the
    targets-only run statement links the fragment to the bound targets. -/
structure PipelineDecl where
  row : RenderRow
  geomFields : List VertexField
  fragFields : List VertexField
  fragFormats : List Nat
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

/-- Emitted counts derived from the body stay under the declared maxima. -/
def countsUnderMax (decl : GeometryDecl) : Bool :=
  decide (bodyEmitV decl.body ≤ decl.maxV ∧ bodyEmitP decl.body ≤ decl.maxP)

theorem countsUnderMax_iff (decl : GeometryDecl) :
    countsUnderMax decl = true ↔
      bodyEmitV decl.body ≤ decl.maxV ∧ bodyEmitP decl.body ≤ decl.maxP := by
  simp only [countsUnderMax, decide_eq_true_eq]

/-- Every primitive index derived from the body names an emitted vertex
    derived from the same body. -/
def indicesInRange (decl : GeometryDecl) : Bool :=
  (bodyIndices decl.body).all (fun i => decide (i < bodyEmitV decl.body))

theorem indicesInRange_iff (decl : GeometryDecl) :
    indicesInRange decl = true ↔
      ∀ i ∈ bodyIndices decl.body, i < bodyEmitV decl.body := by
  simp only [indicesInRange, List.all_eq_true, decide_eq_true_eq]

/-- `mesh.counts` derived from the body ran exactly once in group-uniform
    control flow. -/
def countsOnceUniform (decl : GeometryDecl) : Bool :=
  decide (bodyCountsCalls decl.body = 1 ∧ bodyCountsUniform decl.body = true)

theorem countsOnceUniform_iff (decl : GeometryDecl) :
    countsOnceUniform decl = true ↔
      bodyCountsCalls decl.body = 1 ∧ bodyCountsUniform decl.body = true := by
  simp only [countsOnceUniform, decide_eq_true_eq]

/-- Derivatives and implicit mip levels derived from the body ran in
    quad-uniform control flow. -/
def quadUniform (frag : FragmentDecl) : Bool := bodyDerivUniform frag.body

theorem quadUniform_iff (frag : FragmentDecl) :
    quadUniform frag = true ↔ bodyDerivUniform frag.body = true := by
  simp only [quadUniform]

/-- Every fragment write names a bound target in its declared format. -/
def targetsBoundFormat (frag : FragmentDecl) (targets : List TargetParam) : Bool :=
  frag.colorFormats.all (fun f => (targets.map TargetParam.format).contains f)

theorem targetsBoundFormat_iff (frag : FragmentDecl) (targets : List TargetParam) :
    targetsBoundFormat frag targets = true ↔
      ∀ f ∈ frag.colorFormats, f ∈ (targets.map TargetParam.format) := by
  simp only [targetsBoundFormat, List.all_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, List.mem_map]

/-- Every stage carries a bound covering its derived body cost. -/
def costsBounded (geomBody fragBody : List RenderGuardedOp)
    (geom frag : Option Nat) : Bool :=
  bodyCostCovered geomBody geom && bodyCostCovered fragBody frag

theorem costsBounded_iff (geomBody fragBody : List RenderGuardedOp)
    (geom frag : Option Nat) :
    costsBounded geomBody fragBody geom frag = true ↔
      bodyCostCovered geomBody geom = true ∧
        bodyCostCovered fragBody frag = true := by
  simp only [costsBounded, Bool.and_eq_true]

/-- The joint checker decision for one geometry/fragment pair under one row:
    every rule holds over the bodies. -/
def renderAdmissible (row : RenderRow) (geom : GeometryDecl) (frag : FragmentDecl)
    (targets : List TargetParam) : Bool :=
  fieldsMatch geom.fields frag.fields &&
    countsUnderMax geom && indicesInRange geom &&
    countsOnceUniform geom && quadUniform frag &&
    targetsBoundFormat frag targets &&
    costsBounded geom.body frag.body geom.cost frag.cost

end Gabbro.Core.Ast.LowLevel.AccelRender
