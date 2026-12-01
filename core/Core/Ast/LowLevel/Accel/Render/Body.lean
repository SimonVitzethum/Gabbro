module

public import Core.Ast.LowLevel.Accel.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Ast.LowLevel.Accel

/-- The kernel body language of rendering. A geometry or fragment kernel is a
    compute-kernel function of the existing model; its body is a list of
    guarded operations. The eight body forms are appended at the end of this
    inductive, never in front of existing constructors:
    `mesh.vertex` and `lane.vertex` emit one vertex each, `mesh.primitive`
    emits one primitive with its vertex index, `mesh.counts` declares the
    emitted counts, `group.lane` and `grid.group` read the lane and group
    identity like the compute-kernel index forms, `discard` drops the fragment,
    and the two derivative forms read neighbouring lanes. -/
inductive RenderBodyOp where
  | meshVertex (value : Nat)
  | meshPrimitive (index : Nat)
  | meshCounts (vertices primitives : Nat)
  | laneVertex (value : Nat)
  | groupLane (lane : Nat)
  | gridGroup (group : Nat)
  | discard
  | deriv (value : Nat)
  | derivImplicit
  deriving DecidableEq, Repr

/-- One guarded body operation: the control path to the operation and the
    operation itself. Uniformity of the path is decided by the existing
    subgroup analysis `uniformPathDecide`. -/
structure RenderGuardedOp where
  path : List BranchCondition
  op : RenderBodyOp
  deriving DecidableEq, Repr

/-- Emitted vertex count derived from the body: one per `mesh.vertex` and
    `lane.vertex` operation. -/
def bodyEmitV : List RenderGuardedOp → Nat
  | [] => 0
  | guarded :: rest =>
      match guarded.op with
      | .meshVertex _ => 1 + bodyEmitV rest
      | .laneVertex _ => 1 + bodyEmitV rest
      | _ => bodyEmitV rest

/-- Emitted primitive count derived from the body: one per `mesh.primitive`. -/
def bodyEmitP : List RenderGuardedOp → Nat
  | [] => 0
  | guarded :: rest =>
      match guarded.op with
      | .meshPrimitive _ => 1 + bodyEmitP rest
      | _ => bodyEmitP rest

/-- Primitive indices read by the rasterizer, derived from the body. -/
def bodyIndices : List RenderGuardedOp → List Nat
  | [] => []
  | guarded :: rest =>
      match guarded.op with
      | .meshPrimitive index => index :: bodyIndices rest
      | _ => bodyIndices rest

/-- How often `mesh.counts` runs on the body: the number of its operations. -/
def bodyCountsCalls : List RenderGuardedOp → Nat
  | [] => 0
  | guarded :: rest =>
      match guarded.op with
      | .meshCounts _ _ => 1 + bodyCountsCalls rest
      | _ => bodyCountsCalls rest

/-- Group-uniformity of every `mesh.counts` operation, decided by the existing
    subgroup uniformity analysis. Non-count operations impose nothing. -/
def bodyCountsUniform : List RenderGuardedOp → Bool
  | [] => true
  | guarded :: rest =>
      match guarded.op with
      | .meshCounts _ _ => uniformPathDecide guarded.path && bodyCountsUniform rest
      | _ => bodyCountsUniform rest

/-- Quad-uniformity of every derivative operation, decided by the same
    uniformity analysis as the subgroup forms. -/
def bodyDerivUniform : List RenderGuardedOp → Bool
  | [] => true
  | guarded :: rest =>
      match guarded.op with
      | .deriv _ => uniformPathDecide guarded.path && bodyDerivUniform rest
      | .derivImplicit => uniformPathDecide guarded.path && bodyDerivUniform rest
      | _ => bodyDerivUniform rest

/-- Per-operation cost of the cost model: emission costs two, counts and
    identity reads cost one, derivatives cost three. -/
def renderOpCost : RenderBodyOp → Nat
  | .meshVertex _ => 2
  | .meshPrimitive _ => 2
  | .meshCounts _ _ => 1
  | .laneVertex _ => 1
  | .groupLane _ => 1
  | .gridGroup _ => 1
  | .discard => 1
  | .deriv _ => 3
  | .derivImplicit => 3

/-- Cost of a kernel body derived from its operations. -/
def bodyCost : List RenderGuardedOp → Nat
  | [] => 0
  | guarded :: rest => renderOpCost guarded.op + bodyCost rest

/-- The declared bound covers the derived body cost. A missing bound never
    covers. -/
def bodyCostCovered (body : List RenderGuardedOp) (bound : Option Nat) : Bool :=
  match bound with
  | none => false
  | some limit => decide (bodyCost body ≤ limit)

theorem bodyCostCovered_some_iff (body : List RenderGuardedOp) (limit : Nat) :
    bodyCostCovered body (some limit) = true ↔ bodyCost body ≤ limit := by
  simp only [bodyCostCovered, decide_eq_true_eq]

theorem bodyCostCovered_none (body : List RenderGuardedOp) :
    bodyCostCovered body none = false := by
  rfl

end Gabbro.Core.Ast.LowLevel.AccelRender
