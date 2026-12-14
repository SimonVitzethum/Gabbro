module

public import Core.Trusted.Proofs.K3.Goal.Assembly
public import Core.Trusted.Proofs.K3.SRe.Main

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The assembly of the legs of `GabbroGoal` for `M0` without the `SRealises` hypothesis
  (assignment K3-SRE): `k3_sRealises` discharges it, leaving only the sequential
  consistency and progress-over-B conjuncts as hypotheses.
-/

/-- The legs of `GabbroGoal` for `M0`, assembled from the `k3_*` legs at `p0`, assuming
    only the SC conjunct (`hsc`) and progress over B (`hpb`). -/
theorem k3_goal_legs_of'
    (hsc : ∀ p h, M0.accepts p → M0.rowsHold p h → Code.ScOnly (M0.code p) →
      Code.ClockFree (M0.code p) → ∀ x, M0.execsB p h x →
      (x.NoOutsideWrites (M0.decl p).outside ∨ h.mca = true) →
      ∃ y, M0.execsA p h y ∧ SameThreadsComm x y)
    (hpb : ∀ p h, M0.accepts p → M0.rowsHold p h → h.cpuFaults = false →
      ProgressesB (M0.execsB p h) (M0.code p) h
        (fun c => (M0.decl p).outside c || deviceCtx p c) (deviceCtx p)) :
    GabbroGoalLegs M0 :=
  k3_goal_legs_of hsc hpb k3_sRealises

end Gabbro.Core.Goal
