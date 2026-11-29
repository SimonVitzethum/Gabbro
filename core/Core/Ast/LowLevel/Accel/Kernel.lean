module

public import Core.Ast.LowLevel.Accel.Device

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Ast Katalog

/-- L19.2. A kernel declaration. It is checked like a function, but its body is evaluated as
    one context per lane; the grid and group sizes are plain integers from the launch. The cost
    bound is a checker clause: without it the declaration is refused, not warned about. -/
structure KernelDecl where
  name : Identifier
  gridSize : Nat
  groupSize : Nat
  subgroupSize : Nat
  costBound : Option Nat

inductive KernelRefusal where
  | missingCostBound
  | invalidSize

inductive KernelDecision where
  | accepted (declaration : KernelDecl)
  | refused (reason : KernelRefusal)

/-- A kernel needs a cost bound and positive, ordered sizes. The decision is total. -/
def kernelDecision (declaration : KernelDecl) : KernelDecision :=
  match declaration.costBound with
  | none => .refused .missingCostBound
  | some _ =>
      if 0 < declaration.gridSize ∧ 0 < declaration.groupSize ∧
          0 < declaration.subgroupSize ∧ declaration.groupSize ≤ declaration.gridSize then
        .accepted declaration
      else .refused .invalidSize

/-- One execution context per lane, with the lane's workgroup and subgroup. -/
structure LaneContext where
  grid : Nat
  group : Nat
  subgroup : Nat
  lane : Nat
  deriving DecidableEq, Repr

def laneContext (gridSize groupSize subgroupSize lane : Nat) : LaneContext :=
  ⟨lane, lane / groupSize, lane / groupSize / subgroupSize, lane % groupSize⟩

def laneContexts (gridSize groupSize subgroupSize : Nat) : List LaneContext :=
  (List.range gridSize).map (laneContext gridSize groupSize subgroupSize)

/-- A kernel without a cost bound is refused, never accepted with a warning. -/
def KernelCostRefusalAussage : Prop :=
  ∀ declaration : KernelDecl, declaration.costBound = none →
    kernelDecision declaration = .refused .missingCostBound

theorem kernelCostRefusal : KernelCostRefusalAussage := by
  intro declaration missing
  simp only [kernelDecision, missing]

/-- A kernel with a cost bound and admissible sizes is accepted. -/
def KernelAcceptanceAussage : Prop :=
  ∀ (declaration : KernelDecl) (bound : Nat),
    declaration.costBound = some bound →
    0 < declaration.gridSize → 0 < declaration.groupSize →
    0 < declaration.subgroupSize → declaration.groupSize ≤ declaration.gridSize →
    kernelDecision declaration = .accepted declaration

theorem kernelAcceptance : KernelAcceptanceAussage := by
  intro declaration bound hasBound gridPositive groupPositive subPositive ordered
  simp only [kernelDecision, hasBound]
  rw [if_pos ⟨gridPositive, groupPositive, subPositive, ordered⟩]

/-- The context of lane `i` carries that lane and its workgroup; its lane index stays below
    the group size, so every written index expression stays inside a bounded type. -/
def KernelContextRangeAussage : Prop :=
  ∀ (gridSize groupSize subgroupSize lane : Nat), 0 < groupSize →
    let context := laneContext gridSize groupSize subgroupSize lane
    context.grid = lane ∧ context.group = lane / groupSize ∧
      context.lane = lane % groupSize ∧ context.lane < groupSize

theorem kernelContextRange : KernelContextRangeAussage := by
  intro gridSize groupSize subgroupSize lane positive
  simp only [laneContext, Nat.mod_lt lane positive, true_and]

/-- There is exactly one context per lane: distinct lanes give distinct contexts and the
    generated list has one entry for every lane of the grid. -/
def KernelOneContextPerLaneAussage : Prop :=
  ∀ (gridSize groupSize subgroupSize : Nat),
    Function.Injective (laneContext gridSize groupSize subgroupSize) ∧
    (laneContexts gridSize groupSize subgroupSize).length = gridSize ∧
    (laneContexts gridSize groupSize subgroupSize).Nodup

theorem kernelOneContextPerLane : KernelOneContextPerLaneAussage := by
  intro gridSize groupSize subgroupSize
  refine ⟨?_, ?_, ?_⟩
  · intro first second equal
    exact congrArg LaneContext.grid equal
  · simp only [laneContexts, List.length_map, List.length_range]
  · apply List.Nodup.map
    · intro first second equal
      exact congrArg LaneContext.grid equal
    · exact List.nodup_range

private def kernelName : Identifier :=
  keywordName 'k' ['e', 'r', 'n', 'e', 'l'] (by decide) (by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Satisfiability of the accepted branch: one concrete bounded kernel is accepted. -/
def KernelSatisfiableAussage : Prop :=
  ∃ (declaration : KernelDecl) (bound : Nat),
    declaration.costBound = some bound ∧ 0 < declaration.gridSize ∧
    0 < declaration.groupSize ∧ 0 < declaration.subgroupSize ∧
    declaration.groupSize ≤ declaration.gridSize ∧
    kernelDecision declaration = .accepted declaration

theorem kernel_satisfiable : KernelSatisfiableAussage := by
  let declaration : KernelDecl := ⟨kernelName, 256, 32, 8, some 10000⟩
  refine ⟨declaration, 10000, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [declaration]; omega
  · simp only [declaration]; omega
  · simp only [declaration]; omega
  · simp only [declaration]; omega
  · simp only [kernelDecision, declaration, if_pos (by omega :
      0 < 256 ∧ 0 < 32 ∧ 0 < 8 ∧ 32 ≤ 256)]

/-- The refusal branch is jointly satisfiable: a kernel without a cost bound exists. -/
def KernelRefusedErfuellbarAussage : Prop :=
  ∃ declaration : KernelDecl, declaration.costBound = none ∧
    kernelDecision declaration = .refused .missingCostBound

theorem kernelRefused_erfuellbar : KernelRefusedErfuellbarAussage := by
  let declaration : KernelDecl := ⟨kernelName, 256, 32, 8, none⟩
  exact ⟨declaration, rfl, kernelCostRefusal declaration rfl⟩

def KernelAussage : Prop :=
  KernelCostRefusalAussage ∧ KernelAcceptanceAussage ∧ KernelContextRangeAussage ∧
    KernelOneContextPerLaneAussage ∧ KernelSatisfiableAussage ∧ KernelRefusedErfuellbarAussage

theorem kernel_aussage : KernelAussage :=
  ⟨kernelCostRefusal, kernelAcceptance, kernelContextRange, kernelOneContextPerLane,
    kernel_satisfiable, kernelRefused_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel
