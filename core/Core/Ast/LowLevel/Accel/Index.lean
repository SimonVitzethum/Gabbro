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

/-- Purity: the value depends on the context and the expression alone. -/
def AccelIndexPureAussage : Prop :=
  ∀ (expr : AccelIndexExpr) (first second : LaneContext),
    first = second → accelIndexValue expr first = accelIndexValue expr second

theorem accelIndexPure : AccelIndexPureAussage := by
  intro expr first second equal
  subst second
  rfl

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
    AccelIndexPureAussage ∧ AccelIndexSatisfiableAussage

theorem accelIndex_aussage : AccelIndexAussage :=
  ⟨accelIndexGuard, accelIndexContext, accelIndexType_bound, accelIndexPure,
    accelIndex_satisfiable⟩

end Gabbro.Core.Ast.LowLevel
