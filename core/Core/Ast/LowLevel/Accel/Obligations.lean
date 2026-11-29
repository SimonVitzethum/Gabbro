module

public import Core.Ast.LowLevel.Accel.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Accel

open Gabbro.Core.Speicher

/-- L19.5 duty: a barrier needs a well-formed group and a counter that stays
    below the group size. Only then can a step be admitted. -/
def BarrierPflichtAussage : Prop :=
  ∀ (group : GroupShape) (state : BarrierState),
    GroupShape.wellFormed group → state.arrived < group.lanes.length →
      ∃ outcome, barrierStep group [] state = outcome ∧ outcome ≠ BarrierOutcome.refused

/-- L19.6 duty: a subgroup operation is a pure value function over the lane
    values and admits non-uniform participation nowhere. -/
def SubgroupPflichtAussage : Prop :=
  ∀ (group : GroupShape) (path : List BranchCondition) (values : Nat → Nat) (source : Nat),
    GroupShape.wellFormed group → uniformPathDecide path = true → source ∈ group.lanes →
      ∃ result,
        subgroupShuffle group path values source = SubgroupOutcome.value result ∧
        subgroupReduceAdd group path values = SubgroupOutcome.value
          (subgroupReduceAddResult values group.lanes) ∧
        subgroupBallot group path (fun lane => lane > 0) values = SubgroupOutcome.value
          (subgroupBallotResult (fun lane => lane > 0) values group.lanes)

/-- L19.7 duty: the scope lattice is ordered, the meet lies below both actors,
    and a narrow scope cannot create synchronisation. -/
def ScopedAtomicPflichtAussage : Prop :=
  ∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E),
    scopeLe (commonScope (S.scope a) (S.scope b)) access →
      (S.scopedSw access a b ↔ S.project.sw a b)

end Gabbro.Core.Ast.LowLevel.Accel
