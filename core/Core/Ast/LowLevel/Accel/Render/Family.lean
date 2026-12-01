module

public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Katalog

/-- Rendering families with a documented fixed function. AMD RDNA/CDNA and
    Intel Xe are catalogue rows; NVIDIA is reachable only through a vendor
    component as an environment row, never as a catalogue row. -/
inductive RenderFamily where
  | rdna
  | cdna
  | xe
  | vendor
  deriving DecidableEq, Repr

def RenderFamily.documented : RenderFamily → Bool
  | .rdna => true
  | .cdna => true
  | .xe => true
  | .vendor => false

/-- Cull mode of the rasterizer. -/
inductive CullMode where
  | none
  | front
  | back
  deriving DecidableEq, Repr

/-- Front-face orientation of the rasterizer. -/
inductive FrontFace where
  | ccw
  | cw
  deriving DecidableEq, Repr

/-- Depth comparison of the depth/stencil unit. -/
inductive DepthTest where
  | never
  | less
  | equal
  | lessEqual
  | greater
  | notEqual
  | greaterEqual
  | always
  deriving DecidableEq, Repr

/-- Blending mode of one color target. -/
inductive BlendMode where
  | opaque
  | alpha
  | additive
  deriving DecidableEq, Repr

/-- Rasterizer state: typed parameters of the family's raster row. -/
structure RasterParams where
  cull : CullMode
  front : FrontFace
  samples : Nat
  deriving DecidableEq, Repr

/-- Depth/stencil state: typed parameters of the family's depth row. -/
structure DepthParams where
  test : DepthTest
  write : Bool
  format : Nat
  deriving DecidableEq, Repr

/-- One color target: its declared format and blend mode. -/
structure TargetParam where
  format : Nat
  blend : BlendMode
  deriving DecidableEq, Repr

/-- One fixed-function catalogue row for rendering. Only what the row names is
    guaranteed: the sample counts, depth formats, color formats, vertex and
    primitive limits, and the amplification group limit. -/
structure RenderRow where
  family : RenderFamily
  samples : List Nat
  depthFormats : List Nat
  colorFormats : List Nat
  maxVertices : Nat
  maxPrimitives : Nat
  maxGroups : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a rendering row: documented family, positive limits,
    and non-empty capability lists with positive entries. -/
def RenderRow.gut (row : RenderRow) : Prop :=
  row.family.documented = true ∧
  0 < row.maxVertices ∧ 0 < row.maxPrimitives ∧ 0 < row.maxGroups ∧
  row.samples ≠ [] ∧ (∀ s ∈ row.samples, 0 < s) ∧
  row.depthFormats ≠ [] ∧ row.colorFormats ≠ []

/-- What a row grants: sample counts, depth and color formats, and limits. -/
def RenderRow.supportsSamples (row : RenderRow) (samples : Nat) : Prop :=
  samples ∈ row.samples

def RenderRow.supportsDepth (row : RenderRow) (format : Nat) : Prop :=
  format ∈ row.depthFormats

def RenderRow.supportsColor (row : RenderRow) (format : Nat) : Prop :=
  format ∈ row.colorFormats

def RenderRow.supportsLimits (row : RenderRow) (maxV maxP : Nat) : Prop :=
  maxV ≤ row.maxVertices ∧ maxP ≤ row.maxPrimitives

/-- The AMD RDNA catalogue row: documented rasterizer, MSAA, Hi-Z, depth and
    blending behaviour behind typed parameters. -/
def RenderRow.rdna : RenderRow :=
  { family := .rdna, samples := [1, 2, 4, 8], depthFormats := [1, 2],
    colorFormats := [1, 2, 3], maxVertices := 256, maxPrimitives := 256,
    maxGroups := 64 }

/-- The AMD CDNA catalogue row. -/
def RenderRow.cdna : RenderRow :=
  { family := .cdna, samples := [1, 2, 4], depthFormats := [1, 2],
    colorFormats := [1, 2], maxVertices := 256, maxPrimitives := 128,
    maxGroups := 32 }

/-- The Intel Xe catalogue row. -/
def RenderRow.xe : RenderRow :=
  { family := .xe, samples := [1, 2, 4, 8, 16], depthFormats := [1],
    colorFormats := [1, 2, 3, 4], maxVertices := 512, maxPrimitives := 256,
    maxGroups := 64 }

/-- The NVIDIA path is a vendor component as an environment row: it is never
    a well-formed catalogue row. -/
def RenderRow.vendor : RenderRow :=
  { family := .vendor, samples := [1], depthFormats := [1],
    colorFormats := [1], maxVertices := 256, maxPrimitives := 256,
    maxGroups := 64 }

/-- Decidable well-formedness check used by the pipeline checker. -/
def RenderRow.wellFormed (row : RenderRow) : Bool :=
  row.family.documented && decide (0 < row.maxVertices) &&
    decide (0 < row.maxPrimitives) && decide (0 < row.maxGroups) &&
    decide (row.samples ≠ []) &&
    row.samples.all (fun s => decide (0 < s)) &&
    decide (row.depthFormats ≠ []) && decide (row.colorFormats ≠ [])

theorem RenderRow.wellFormed_iff (row : RenderRow) :
    row.wellFormed = true ↔ row.gut := by
  simp only [RenderRow.wellFormed, RenderRow.gut, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- The RDNA row is well formed. -/
def RenderRowRdnaGutAussage : Prop := RenderRow.rdna.gut

theorem renderRow_rdna_gut : RenderRowRdnaGutAussage := by
  refine ⟨rfl, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro s hs
    simp only [RenderRow.rdna, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> omega
  · intro h
    cases h
  · intro h
    cases h

/-- The CDNA row is well formed. -/
def RenderRowCdnaGutAussage : Prop := RenderRow.cdna.gut

theorem renderRow_cdna_gut : RenderRowCdnaGutAussage := by
  refine ⟨rfl, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro s hs
    simp only [RenderRow.cdna, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  · intro h
    cases h
  · intro h
    cases h

/-- The Xe row is well formed. -/
def RenderRowXeGutAussage : Prop := RenderRow.xe.gut

theorem renderRow_xe_gut : RenderRowXeGutAussage := by
  refine ⟨rfl, by simp only [RenderRow.xe]; omega, by simp only [RenderRow.xe]; omega,
    by simp only [RenderRow.xe]; omega, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro s hs
    simp only [RenderRow.xe, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro h
    cases h
  · intro h
    cases h

/-- The vendor path is never a well-formed catalogue row. -/
def RenderRowVendorRefusedAussage : Prop := ¬ RenderRow.vendor.gut

theorem renderRow_vendor_refused : RenderRowVendorRefusedAussage := by
  intro h
  simp only [RenderRow.gut, RenderRow.vendor, RenderFamily.documented] at h
  rcases h with ⟨hdoc, _⟩
  cases hdoc

/-- Joint satisfiability: a documented row is well formed and the vendor path
    is not. No compiler run is used. -/
def RenderRowSatisfiableAussage : Prop :=
  RenderRow.rdna.gut ∧ RenderRow.cdna.gut ∧ RenderRow.xe.gut ∧ ¬ RenderRow.vendor.gut

theorem renderRow_satisfiable : RenderRowSatisfiableAussage :=
  ⟨renderRow_rdna_gut, renderRow_cdna_gut, renderRow_xe_gut,
    renderRow_vendor_refused⟩

def RenderRowAussage : Prop :=
  RenderRowRdnaGutAussage ∧ RenderRowCdnaGutAussage ∧ RenderRowXeGutAussage ∧
    RenderRowVendorRefusedAussage ∧ RenderRowSatisfiableAussage

theorem renderRow_aussage : RenderRowAussage :=
  ⟨renderRow_rdna_gut, renderRow_cdna_gut, renderRow_xe_gut,
    renderRow_vendor_refused, renderRow_satisfiable⟩

end Gabbro.Core.Ast.LowLevel.AccelRender
