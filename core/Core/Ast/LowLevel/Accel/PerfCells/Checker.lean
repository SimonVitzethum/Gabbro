module

public import Core.Ast.LowLevel.Accel.PerfCells.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

theorem perfCheck_missingBound : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody),
    kernel.base.costBound = none →
    perfKernelCheck kernel dispatch body = .refused .missingCostBound := by
  intro kernel dispatch body hcb
  simp only [perfKernelCheck, hcb]

theorem perfCheck_fastMath : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = true →
    perfKernelCheck kernel dispatch body = .refused .fastMath := by
  intro kernel dispatch body bound hcb hfast
  simp only [perfKernelCheck, hcb, hfast, if_true]

theorem perfCheck_staticSize : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = false →
    perfKernelCheck kernel dispatch body = .refused .invalidSize := by
  intro kernel dispatch body bound hcb hfast hstatic
  simp only [perfKernelCheck, hcb, hfast, Bool.false_eq_true, if_false,
    hstatic, Bool.not_false, if_true]

theorem perfCheck_baseSize : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = false →
    perfKernelCheck kernel dispatch body = .refused .invalidSize := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc
  simp only [perfKernelCheck, hcb, hfast, Bool.false_eq_true, if_false,
    hstatic, Bool.not_true, Bool.false_eq_true, if_false]
  cases hdec : kernelDecision kernel.base with
  | refused _ => rfl
  | accepted _ =>
      have hcon : perfDecisionAccepted (kernelDecision kernel.base) = true := by
        rw [hdec, perfDecisionAccepted_accepted]
      rw [hcon] at hisAcc
      cases hisAcc

theorem perfCheck_costExceeded : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    bound < perfBodyCost body →
    perfKernelCheck kernel dispatch body = .refused .costExceeded := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hlt
  have hcost : decide (bound < perfBodyCost body) = true :=
    decide_true_of hlt
  simp only [perfKernelCheck, hcb, hfast, Bool.false_eq_true, if_false,
    hstatic, Bool.not_true, Bool.false_eq_true, if_false]
  cases hdec : kernelDecision kernel.base with
  | refused _ =>
      have hcon : perfDecisionAccepted (kernelDecision kernel.base) = false := by
        rw [hdec, perfDecisionAccepted_refused]
      rw [hcon] at hisAcc
      cases hisAcc
  | accepted _ =>
      simp only [hcost, if_true]

theorem perfCheck_nonConvergent : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyDisciplined body = true →
    perfBodyConvergent body = false →
    perfKernelCheck kernel dispatch body = .refused .nonConvergent := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hle hdisc hconv
  have hcost : decide (bound < perfBodyCost body) = false :=
    decide_false_of (by omega)
  simp only [perfKernelCheck, hcb, hfast, Bool.false_eq_true, if_false,
    hstatic, Bool.not_true, Bool.false_eq_true, if_false]
  cases hdec : kernelDecision kernel.base with
  | refused _ =>
      have hcon : perfDecisionAccepted (kernelDecision kernel.base) = false := by
        rw [hdec, perfDecisionAccepted_refused]
      rw [hcon] at hisAcc
      cases hisAcc
  | accepted _ =>
      simp only [hcost, Bool.false_eq_true, if_false, hdisc, Bool.not_true,
        Bool.false_eq_true, if_false, hconv, Bool.not_false, if_true]

theorem perfCheck_undisciplined : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyConvergent body = true →
    perfBodyDisciplined body = false →
    perfKernelCheck kernel dispatch body = .refused .undisciplined := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hle hconv hdisc
  have hcost : decide (bound < perfBodyCost body) = false :=
    decide_false_of (by omega)
  simp only [perfKernelCheck, hcb, hfast, Bool.false_eq_true, if_false,
    hstatic, Bool.not_true, Bool.false_eq_true, if_false]
  cases hdec : kernelDecision kernel.base with
  | refused _ =>
      have hcon : perfDecisionAccepted (kernelDecision kernel.base) = false := by
        rw [hdec, perfDecisionAccepted_refused]
      rw [hcon] at hisAcc
      cases hisAcc
  | accepted _ =>
      simp only [hcost, Bool.false_eq_true, if_false, hconv, Bool.not_true,
        Bool.false_eq_true, if_false, hdisc, Bool.not_false, if_true]

theorem perfCheck_nonResidentGrid : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyConvergent body = true →
    perfBodyDisciplined body = true →
    perfStmtsHaveGridBarrier body = true →
    gridBarrierAdmissible dispatch (perfGroupCount kernel) = false →
    perfKernelCheck kernel dispatch body = .refused .nonResidentGrid := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hle hconv hdisc
    hgrid hnres
  have hcost : decide (bound < perfBodyCost body) = false :=
    decide_false_of (by omega)
  have hcond : (perfStmtsHaveGridBarrier body &&
      !gridBarrierAdmissible dispatch (perfGroupCount kernel)) = true := by
    simp only [hgrid, hnres, Bool.not_false, Bool.true_and]
  simp only [perfKernelCheck, hcb, hfast, Bool.false_eq_true, if_false,
    hstatic, Bool.not_true, Bool.false_eq_true, if_false]
  cases hdec : kernelDecision kernel.base with
  | refused _ =>
      have hcon : perfDecisionAccepted (kernelDecision kernel.base) = false := by
        rw [hdec, perfDecisionAccepted_refused]
      rw [hcon] at hisAcc
      cases hisAcc
  | accepted _ =>
      simp only [hcost, Bool.false_eq_true, if_false, hconv, Bool.not_true,
        Bool.false_eq_true, if_false, hdisc, Bool.not_true, Bool.false_eq_true,
        if_false, hcond, if_true]

theorem perfCheck_accepted_cost : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound →
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyCost body ≤ bound := by
  intro kernel dispatch body bound hcb hacc
  simp only [perfKernelCheck, hcb] at hacc
  cases hfm : kernel.fastMath with
  | true =>
      simp only [if_true] at hacc
      cases hacc
  | false =>
      simp only [Bool.false_eq_true, if_false] at hacc
      cases hst : perfStaticSizesOk kernel with
      | false =>
          simp only [Bool.not_false, if_true] at hacc
          cases hacc
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, if_false] at hacc
          cases hdec : kernelDecision kernel.base with
          | refused _ =>
              cases hacc
          | accepted _ =>
              cases hcost : decide (bound < perfBodyCost body) with
              | true =>
                  simp only [hcost, if_true] at hacc
                  cases hacc
              | false =>
                  simp only [hcost, Bool.false_eq_true, if_false] at hacc
                  exact of_decide_eq_false hcost

theorem perfCheck_accepted_convergent : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyConvergent body = true := by
  intro kernel dispatch body hacc
  cases hcb : kernel.base.costBound with
  | none =>
      simp only [perfKernelCheck, hcb] at hacc
      cases hacc
  | some bound =>
      simp only [perfKernelCheck, hcb] at hacc
      cases hfm : kernel.fastMath with
      | true =>
          simp only [if_true] at hacc
          cases hacc
      | false =>
          simp only [Bool.false_eq_true, if_false] at hacc
          cases hst : perfStaticSizesOk kernel with
          | false =>
              simp only [Bool.not_false, if_true] at hacc
              cases hacc
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, if_false] at hacc
          cases hdec : kernelDecision kernel.base with
          | refused _ =>
              cases hacc
          | accepted _ =>
              cases hcost : decide (bound < perfBodyCost body) with
              | true =>
                  simp only [hcost, if_true] at hacc
                  cases hacc
              | false =>
                  simp only [hcost, Bool.false_eq_true, if_false] at hacc
                  cases hconv : perfBodyConvergent body with
                  | false =>
                      simp only [hconv, Bool.not_false, if_true] at hacc
                      cases hacc
                  | true => exact hconv

theorem perfCheck_accepted_disciplined : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyDisciplined body = true := by
  intro kernel dispatch body hacc
  cases hcb : kernel.base.costBound with
  | none =>
      simp only [perfKernelCheck, hcb] at hacc
      cases hacc
  | some bound =>
      simp only [perfKernelCheck, hcb] at hacc
      cases hfm : kernel.fastMath with
      | true =>
          simp only [if_true] at hacc
          cases hacc
      | false =>
          simp only [Bool.false_eq_true, if_false] at hacc
          cases hst : perfStaticSizesOk kernel with
          | false =>
              simp only [Bool.not_false, if_true] at hacc
              cases hacc
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, if_false] at hacc
          cases hdec : kernelDecision kernel.base with
          | refused _ =>
              cases hacc
          | accepted _ =>
              cases hcost : decide (bound < perfBodyCost body) with
              | true =>
                  simp only [hcost, if_true] at hacc
                  cases hacc
              | false =>
                  simp only [hcost, Bool.false_eq_true, if_false] at hacc
                  cases hconv : perfBodyConvergent body with
                  | false =>
                      simp only [hconv, Bool.not_false, if_true] at hacc
                      cases hacc
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, if_false]
                        at hacc
                      cases hdisc : perfBodyDisciplined body with
                      | false =>
                          simp only [hdisc, Bool.not_false, if_true] at hacc
                          cases hacc
                      | true => exact hdisc

/-- The static stage accepts with an empty body once the shared decision
    accepts: the empty body costs nothing, converges and is disciplined. -/
theorem perfCheck_staticAccept : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfKernelCheck kernel dispatch [] = .accepted kernel := by
  intro kernel dispatch bound hcb hfast hstatic hisAcc
  have hcost : decide (bound < perfBodyCost []) = false := by
    have hzero : perfBodyCost [] = 0 := rfl
    rw [hzero]
    exact decide_false_of (by omega)
  have hconv : perfBodyConvergent [] = true := rfl
  have hdisc : perfBodyDisciplined [] = true := rfl
  have hgrid : perfStmtsHaveGridBarrier [] = false := rfl
  simp only [perfKernelCheck, hcb, hfast, Bool.false_eq_true, if_false,
    hstatic, Bool.not_true, Bool.false_eq_true, if_false]
  cases hdec : kernelDecision kernel.base with
  | refused _ =>
      have hcon : perfDecisionAccepted (kernelDecision kernel.base) = false := by
        rw [hdec, perfDecisionAccepted_refused]
      rw [hcon] at hisAcc
      cases hisAcc
  | accepted _ =>
      simp only [hdec, hcost, Bool.false_eq_true, if_false, hconv,
        Bool.not_true, Bool.false_eq_true, if_false, hdisc, Bool.not_true,
        Bool.false_eq_true, if_false, hgrid, Bool.false_and,
        Bool.false_eq_true, if_false]

/-- The checker decides the static part over the shared kernel declaration. -/
theorem perfCheck_static : PerfKernelStaticAussage := by
  refine ⟨fun kernel hcb => perfCheck_missingBound kernel default [] hcb,
    fun kernel hfast hne => by
      cases hcb : kernel.base.costBound with
      | none => exact (hne hcb).elim
      | some bound =>
          exact perfCheck_fastMath kernel default [] bound hcb hfast,
    fun kernel hfast hne hstatic => by
      cases hcb : kernel.base.costBound with
      | none => exact (hne hcb).elim
      | some bound =>
          exact perfCheck_staticSize kernel default [] bound hcb hfast
            hstatic,
    ?_⟩
  intro kernel hfast hgrid hgroup hsub horder hcluster hcorder bound hcb
  have hstatic : perfStaticSizesOk kernel = true := by
    have hconj : (0 < kernel.base.gridSize ∧ 0 < kernel.base.groupSize ∧
        0 < kernel.base.subgroupSize ∧
        kernel.base.groupSize ≤ kernel.base.gridSize ∧ 0 < kernel.clusterSize ∧
        kernel.clusterSize ≤ kernel.base.gridSize) :=
      ⟨hgrid, hgroup, hsub, horder, hcluster, hcorder⟩
    have hdec : decide (0 < kernel.base.gridSize ∧ 0 < kernel.base.groupSize ∧
        0 < kernel.base.subgroupSize ∧
        kernel.base.groupSize ≤ kernel.base.gridSize ∧ 0 < kernel.clusterSize ∧
        kernel.clusterSize ≤ kernel.base.gridSize) = true :=
      decide_true_of hconj
    simp only [perfStaticSizesOk, hdec]
  have hacc : perfDecisionAccepted (kernelDecision kernel.base) = true := by
    have h := kernelAcceptance kernel.base bound hcb hgrid hgroup hsub horder
    rw [h, perfDecisionAccepted_accepted]
  exact ⟨kernel, perfCheck_staticAccept kernel default bound hcb hfast hstatic
    hacc⟩

end Gabbro.Core.Ast.LowLevel.PerfCells
