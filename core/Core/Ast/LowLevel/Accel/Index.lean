module

public import Core.Ast.LowLevel.Accel.Kernel
public import Core.Ast.Aggregate.Types.Model
public import Core.Annahme.Waechter

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Ast Katalog Gabbro.Core.Annahme

/-- L19.3. The three kernel index expressions. They are pure: their value comes from the
    lane's context only, never from memory, a device answer or a mutable local. -/
inductive AccelIndexKind where
  | grid
  | group
  | lane
  deriving DecidableEq, Repr

/-- A linear index expression: `scale * base + offset`. Its type is an interval, so the guard
    that the base is in range and the interval of the written index are both decided. -/
structure AccelIndexExpr where
  kind : AccelIndexKind
  scale : Nat
  offset : Nat
  deriving DecidableEq, Repr

def accelIndexBase (kind : AccelIndexKind) (context : LaneContext) : Nat :=
  match kind with
  | .grid => context.grid
  | .group => context.group
  | .lane => context.lane

def accelIndexValue (expr : AccelIndexExpr) (context : LaneContext) : Nat :=
  expr.scale * accelIndexBase expr.kind context + expr.offset

/-- The source language an index expression can be built from. Memory, device answers and mutable
    locals are constructors of this type, so a read of one is visible structurally. -/
inductive AccelIndexSource where
  | constant (value : Nat)
  | lane
  | group
  | grid
  | memory (slot : Identifier)
  | device (name : Identifier)
  | local (slot : Identifier)
  | scale (factor : Nat) (source : AccelIndexSource)
  | add (left right : AccelIndexSource)

/-- The slots a source expression reads. Only the three read constructors contribute. -/
def AccelIndexSource.reads : AccelIndexSource → List Identifier
  | .constant _ | .lane | .group | .grid => []
  | .memory slot => [slot]
  | .device name => [name]
  | .local slot => [slot]
  | .scale _ source => source.reads
  | .add left right => left.reads ++ right.reads

/-- Denotation of the source language in a lane context. Read constructors have no value in a
    lane context; they can only denote after a frame or an answer is supplied, which this type
    deliberately does not carry. -/
def AccelIndexSource.denote : AccelIndexSource → LaneContext → Nat
  | .constant value, _ => value
  | .lane, context => context.lane
  | .group, context => context.group
  | .grid, context => context.grid
  | .memory _, _ => 0
  | .device _, _ => 0
  | .local _, _ => 0
  | .scale factor source, context => factor * source.denote context
  | .add left right, context => left.denote context + right.denote context

/-- The structural reading of an index expression: a scaled lane, group or grid base and a
    constant offset, with no read constructor. -/
def AccelIndexExpr.asSource (expr : AccelIndexExpr) : AccelIndexSource :=
  let base := match expr.kind with
    | .grid => AccelIndexSource.grid
    | .group => AccelIndexSource.group
    | .lane => AccelIndexSource.lane
  .add (.scale expr.scale base) (.constant expr.offset)

theorem accelIndex_asSource_denote (expr : AccelIndexExpr) (context : LaneContext) :
    expr.asSource.denote context = accelIndexValue expr context := by
  cases expr with
  | mk kind scale offset =>
      cases kind <;> rfl

/-- The range type of an index expression for a declared bound. Its endpoints are computed
    from the bound, the scale and the offset; no user type is needed. -/
def accelIndexType (expr : AccelIndexExpr) (size : Nat) : Ty .value :=
  .int (expr.offset : Int) ((expr.scale * (size - 1) + expr.offset : Nat) : Int)

/-- A base outside the declared bound fails the pinned index guard. -/
def AccelIndexGuardAussage : Prop :=
  ∀ (size : Nat) (kind : AccelIndexKind) (context : LaneContext),
    waechterBedarf .index (accelIndexBase kind context, size) ↔
      accelIndexBase kind context < size

theorem accelIndexGuard : AccelIndexGuardAussage := by
  intro size kind context
  rfl

/-- Every lane context produced by a kernel keeps its bases in range when the sizes are
    admissible. The grid base is the lane, the group base is its workgroup and the lane base is
    its position inside the workgroup. -/
def AccelIndexContextAussage : Prop :=
  ∀ (gridSize groupSize lane : Nat) (kind : AccelIndexKind), 0 < gridSize →
    0 < groupSize → lane < gridSize →
    let context := laneContext gridSize groupSize gridSize lane
    accelIndexBase kind context < gridSize

theorem accelIndexContext : AccelIndexContextAussage := by
  intro gridSize groupSize lane kind gridPositive groupPositive inGrid
  dsimp only
  cases kind with
  | grid => exact inGrid
  | group =>
      simp only [laneContext, accelIndexBase]
      have hle : lane / groupSize ≤ lane := Nat.div_le_self lane groupSize
      omega
  | lane =>
      simp only [laneContext, accelIndexBase]
      have hmod : lane % groupSize < groupSize := Nat.mod_lt lane groupPositive
      have hle : lane % groupSize ≤ lane := Nat.mod_le lane groupSize
      omega

/-- The value of a pure index expression lies in exactly the interval its range type names. -/
def AccelIndexTypeAussage : Prop :=
  ∀ (size : Nat) (expr : AccelIndexExpr) (context : LaneContext), 0 < size →
    accelIndexBase expr.kind context < size →
    let value := accelIndexValue expr context
    let ty := accelIndexType expr size
    (expr.offset : Int) ≤ (value : Int) ∧
      (value : Int) ≤ ((expr.scale * (size - 1) + expr.offset : Nat) : Int)

theorem accelIndexType_bound : AccelIndexTypeAussage := by
  intro size expr context sizePositive inRange
  dsimp only
  have lowerNat : expr.offset ≤ accelIndexValue expr context := by
    simp only [accelIndexValue]
    exact Nat.le_add_left expr.offset (expr.scale * accelIndexBase expr.kind context)
  have basePred : accelIndexBase expr.kind context ≤ size - 1 :=
    Nat.le_pred_of_lt inRange
  have upperNat : accelIndexValue expr context ≤ expr.scale * (size - 1) + expr.offset := by
    simp only [accelIndexValue]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left expr.scale basePred) expr.offset
  exact ⟨Int.ofNat_le.mpr lowerNat, Int.ofNat_le.mpr upperNat⟩

/-- Structural purity: an index expression reads no memory, no device answer and no mutable
    local. Its only sources are the lane, group and grid bases and constants, and that reading
    denotes exactly the value the evaluator uses. -/
def AccelIndexNoReadAussage : Prop :=
  ∀ (expr : AccelIndexExpr),
    expr.asSource.reads = [] ∧
      (∀ context, expr.asSource.denote context = accelIndexValue expr context)

theorem accelIndexNoRead : AccelIndexNoReadAussage := by
  intro expr
  refine ⟨?_, accelIndex_asSource_denote expr⟩
  cases expr with
  | mk kind scale offset =>
      cases kind <;> rfl

/-- Satisfiability: one concrete bounded expression inside a concrete lane context. -/
def AccelIndexSatisfiableAussage : Prop :=
  ∃ (size : Nat) (expr : AccelIndexExpr) (context : LaneContext),
    0 < size ∧ accelIndexBase expr.kind context < size ∧
    waechterBedarf .index (accelIndexBase expr.kind context, size) ∧
    (expr.offset : Int) ≤ (accelIndexValue expr context : Int) ∧
    (accelIndexValue expr context : Int) ≤
      ((expr.scale * (size - 1) + expr.offset : Nat) : Int)

theorem accelIndex_satisfiable : AccelIndexSatisfiableAussage := by
  let expr : AccelIndexExpr := ⟨.lane, 2, 1⟩
  let context : LaneContext := ⟨3, 0, 0, 2⟩
  refine ⟨4, expr, context, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · simp only [expr, context, accelIndexBase]
    omega
  · exact (accelIndexGuard 4 .lane context).mpr (by
      simp only [expr, context, accelIndexBase]
      omega)
  · simp only [expr, context, accelIndexValue, accelIndexBase]
    omega
  · simp only [expr, context, accelIndexValue, accelIndexBase]
    omega

def AccelIndexAussage : Prop :=
  AccelIndexGuardAussage ∧ AccelIndexContextAussage ∧ AccelIndexTypeAussage ∧
    AccelIndexNoReadAussage ∧ AccelIndexSatisfiableAussage

theorem accelIndex_aussage : AccelIndexAussage :=
  ⟨accelIndexGuard, accelIndexContext, accelIndexType_bound, accelIndexNoRead,
    accelIndex_satisfiable⟩

end Gabbro.Core.Ast.LowLevel
