module

public import Core.Trusted.Proofs.K3.Goal.Assembly
public import Core.Trusted.Proofs.K3.SC.Sim
public import Core.Trusted.Proofs.K3.PG.ChainB
public import Core.Trusted.Proofs.K3.SRe.Main

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The assembly of the legs of `GabbroGoal` for `M0` with the sequential-consistency conjunct
  (`k3_sc`) and the `ProgressesB` conjunct (`k3_progressesB`) discharged; only `SRealises` at
  `M0` is taken as a hypothesis in `k3_goal_legs_of_sr`, and `k3_goal_legs` discharges it by
  `k3_sRealises`: every leg of `GabbroGoal` holds for `M0` without hypotheses.
-/

/-- The legs of `GabbroGoal` for `M0`, assuming only `SRealises` at `M0`. -/
theorem k3_goal_legs_of_sr (hsr : ∀ p, M0.accepts p → M0.SRealises p) : GabbroGoalLegs M0 := by
  refine k3_goal_legs_of ?_ ?_ hsr
  · intro p h hp hr
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact k3_sc h hr
  · intro p h hp hr _ hcpu
    have hp0 : p = p0 := (m0_accepts_iff p).mp hp
    subst hp0
    exact k3_progressesB hr hcpu

/-- Every leg of `GabbroGoal` holds for the test model `M0`. -/
theorem k3_goal_legs : GabbroGoalLegs M0 := k3_goal_legs_of_sr k3_sRealises

end Gabbro.Core.Goal
