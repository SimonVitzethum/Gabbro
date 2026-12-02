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
  simp only [perfKernelCheck, hcb]
  rw [if_pos hfast]

theorem perfCheck_staticSize : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = false →
    perfKernelCheck kernel dispatch body = .refused .invalidSize := by
  intro kernel dispatch body bound hcb hfast hstatic
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_pos hstatic]

theorem perfCheck_baseSize : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = false →
    perfKernelCheck kernel dispatch body = .refused .invalidSize := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc
  have hbase : perfDecisionAccepted (kernelDecision kernel.base) = false :=
    hisAcc
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_neg (by rw [hstatic]; decide)]
  rw [if_pos hbase]

theorem perfCheck_costExceeded : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    bound < perfBodyCost body →
    perfKernelCheck kernel dispatch body = .refused .costExceeded := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hlt
  have hbase : perfDecisionAccepted (kernelDecision kernel.base) = true :=
    hisAcc
  have hcost : decide (bound < perfBodyCost body) = true :=
    decide_true_of hlt
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_neg (by rw [hstatic]; decide)]
  rw [if_neg (by rw [hbase]; decide)]
  rw [if_pos hcost]

theorem perfCheck_nonConvergent : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyDisciplined body = true →
    perfBodyConvergent body = false →
    perfKernelCheck kernel dispatch body = .refused .nonConvergent := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hle hdisc hconv
  have hbase : perfDecisionAccepted (kernelDecision kernel.base) = true :=
    hisAcc
  have hcost : decide (bound < perfBodyCost body) = false :=
    decide_false_of (by omega)
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_neg (by rw [hstatic]; decide)]
  rw [if_neg (by rw [hbase]; decide)]
  rw [if_neg (by rw [hcost]; decide)]
  rw [if_pos hconv]

theorem perfCheck_undisciplined : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyConvergent body = true →
    perfBodyDisciplined body = false →
    perfKernelCheck kernel dispatch body = .refused .undisciplined := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hle hconv hdisc
  have hbase : perfDecisionAccepted (kernelDecision kernel.base) = true :=
    hisAcc
  have hcost : decide (bound < perfBodyCost body) = false :=
    decide_false_of (by omega)
  have hcg : perfBodyConvergent body = true := hconv
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_neg (by rw [hstatic]; decide)]
  rw [if_neg (by rw [hbase]; decide)]
  rw [if_neg (by rw [hcost]; decide)]
  rw [if_neg (by rw [hcg]; decide)]
  rw [if_pos hdisc]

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
  have hbase : perfDecisionAccepted (kernelDecision kernel.base) = true :=
    hisAcc
  have hcost : decide (bound < perfBodyCost body) = false :=
    decide_false_of (by omega)
  have hcg : perfBodyConvergent body = true := hconv
  have hdi : perfBodyDisciplined body = true := hdisc
  have hcond : (perfStmtsHaveGridBarrier body &&
      !gridBarrierAdmissible dispatch (perfGroupCount kernel)) = true := by
    simp only [hgrid, hnres, Bool.not_false, Bool.true_and]
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_neg (by rw [hstatic]; decide)]
  rw [if_neg (by rw [hbase]; decide)]
  rw [if_neg (by rw [hcost]; decide)]
  rw [if_neg (by rw [hcg]; decide)]
  rw [if_neg (by rw [hdi]; decide)]
  rw [if_pos hcond]

theorem perfCheck_race : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyConvergent body = true →
    perfBodyDisciplined body = true →
    (perfStmtsHaveGridBarrier body &&
      !gridBarrierAdmissible dispatch (perfGroupCount kernel)) = false →
    perfBodyRaceFree body = false →
    perfKernelCheck kernel dispatch body = .refused .race := by
  intro kernel dispatch body bound hcb hfast hstatic hisAcc hle hconv hdisc
    hgrid hrace
  have hbase : perfDecisionAccepted (kernelDecision kernel.base) = true :=
    hisAcc
  have hcost : decide (bound < perfBodyCost body) = false :=
    decide_false_of (by omega)
  have hcg : perfBodyConvergent body = true := hconv
  have hdi : perfBodyDisciplined body = true := hdisc
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_neg (by rw [hstatic]; decide)]
  rw [if_neg (by rw [hbase]; decide)]
  rw [if_neg (by rw [hcost]; decide)]
  rw [if_neg (by rw [hcg]; decide)]
  rw [if_neg (by rw [hdi]; decide)]
  rw [if_neg (by rw [hgrid]; decide)]
  rw [if_pos hrace]

theorem perfCheck_accepted_cost : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound →
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyCost body ≤ bound := by
  intro kernel dispatch body bound hcb hacc
  simp only [perfKernelCheck, hcb] at hacc
  by_cases hfm : kernel.fastMath = true
  · rw [if_pos hfm] at hacc
    cases hacc
  · rw [if_neg hfm] at hacc
    by_cases hst : perfStaticSizesOk kernel = false
    · rw [if_pos hst] at hacc
      cases hacc
    · rw [if_neg hst] at hacc
      by_cases hbase : perfDecisionAccepted (kernelDecision kernel.base) = false
      · rw [if_pos hbase] at hacc
        cases hacc
      · rw [if_neg hbase] at hacc
        by_cases hcost : decide (bound < perfBodyCost body) = true
        · rw [if_pos hcost] at hacc
          cases hacc
        · rw [if_neg hcost] at hacc
          have hle : ¬ bound < perfBodyCost body :=
            fun hlt => hcost (decide_true_of hlt)
          omega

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
      by_cases hfm : kernel.fastMath = true
      · rw [if_pos hfm] at hacc
        cases hacc
      · rw [if_neg hfm] at hacc
        by_cases hst : perfStaticSizesOk kernel = false
        · rw [if_pos hst] at hacc
          cases hacc
        · rw [if_neg hst] at hacc
          by_cases hbase : perfDecisionAccepted (kernelDecision kernel.base) = false
          · rw [if_pos hbase] at hacc
            cases hacc
          · rw [if_neg hbase] at hacc
            by_cases hcost : decide (bound < perfBodyCost body) = true
            · rw [if_pos hcost] at hacc
              cases hacc
            · rw [if_neg hcost] at hacc
              by_cases hconv : perfBodyConvergent body = false
              · rw [if_pos hconv] at hacc
                cases hacc
              · exact Bool.eq_true_of_ne_false hconv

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
      by_cases hfm : kernel.fastMath = true
      · rw [if_pos hfm] at hacc
        cases hacc
      · rw [if_neg hfm] at hacc
        by_cases hst : perfStaticSizesOk kernel = false
        · rw [if_pos hst] at hacc
          cases hacc
        · rw [if_neg hst] at hacc
          by_cases hbase : perfDecisionAccepted (kernelDecision kernel.base) = false
          · rw [if_pos hbase] at hacc
            cases hacc
          · rw [if_neg hbase] at hacc
            by_cases hcost : decide (bound < perfBodyCost body) = true
            · rw [if_pos hcost] at hacc
              cases hacc
            · rw [if_neg hcost] at hacc
              by_cases hconv : perfBodyConvergent body = false
              · rw [if_pos hconv] at hacc
                cases hacc
              · rw [if_neg hconv] at hacc
                by_cases hdisc : perfBodyDisciplined body = false
                · rw [if_pos hdisc] at hacc
                  cases hacc
                · exact Bool.eq_true_of_ne_false hdisc

theorem perfCheck_accepted_raceFree : ∀ (kernel : PerfKernelDecl)
    (dispatch : AccelDispatchState) (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyRaceFree body = true := by
  intro kernel dispatch body hacc
  cases hcb : kernel.base.costBound with
  | none =>
      simp only [perfKernelCheck, hcb] at hacc
      cases hacc
  | some bound =>
      simp only [perfKernelCheck, hcb] at hacc
      by_cases hfm : kernel.fastMath = true
      · rw [if_pos hfm] at hacc
        cases hacc
      · rw [if_neg hfm] at hacc
        by_cases hst : perfStaticSizesOk kernel = false
        · rw [if_pos hst] at hacc
          cases hacc
        · rw [if_neg hst] at hacc
          by_cases hbase : perfDecisionAccepted (kernelDecision kernel.base) = false
          · rw [if_pos hbase] at hacc
            cases hacc
          · rw [if_neg hbase] at hacc
            by_cases hcost : decide (bound < perfBodyCost body) = true
            · rw [if_pos hcost] at hacc
              cases hacc
            · rw [if_neg hcost] at hacc
              by_cases hconv : perfBodyConvergent body = false
              · rw [if_pos hconv] at hacc
                cases hacc
              · rw [if_neg hconv] at hacc
                by_cases hdisc : perfBodyDisciplined body = false
                · rw [if_pos hdisc] at hacc
                  cases hacc
                · rw [if_neg hdisc] at hacc
                  by_cases hgrid : (perfStmtsHaveGridBarrier body &&
                      !gridBarrierAdmissible dispatch
                        (perfGroupCount kernel)) = true
                  · rw [if_pos hgrid] at hacc
                    cases hacc
                  · rw [if_neg hgrid] at hacc
                    by_cases hrace : perfBodyRaceFree body = false
                    · rw [if_pos hrace] at hacc
                      cases hacc
                    · exact Bool.eq_true_of_ne_false hrace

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
    have hzero : perfBodyCost [] = 0 := by simp only [perfBodyCost]
    rw [hzero]
    exact decide_false_of (by omega)
  have hconv : perfBodyConvergent [] = true := by
    simp only [perfBodyConvergent, perfStmtsConvergent]
  have hdisc : perfBodyDisciplined [] = true := by
    simp only [perfBodyDisciplined, perfStmtsDisciplined]
  have hgrid : perfStmtsHaveGridBarrier [] = false := by
    simp only [perfStmtsHaveGridBarrier]
  have hbase : perfDecisionAccepted (kernelDecision kernel.base) = true :=
    hisAcc
  simp only [perfKernelCheck, hcb]
  rw [if_neg (by rw [hfast]; decide)]
  rw [if_neg (by rw [hstatic]; decide)]
  rw [if_neg (by rw [hbase]; decide)]
  rw [if_neg (by rw [hcost]; decide)]
  rw [if_neg (by rw [hconv]; decide)]
  rw [if_neg (by rw [hdisc]; decide)]
  have hrace : perfBodyRaceFree [] = true := by
    simp only [perfBodyRaceFree, perfBodyWrites, perfOpWrites]
    rfl
  have hneg : ¬((perfStmtsHaveGridBarrier [] &&
      !gridBarrierAdmissible dispatch (perfGroupCount kernel)) = true) := by
    intro hcon
    simp only [hgrid, Bool.false_and] at hcon
    cases hcon
  have hnegRace : ¬ (perfBodyRaceFree [] = false) := by
    rw [hrace]
    decide
  rw [if_neg hneg]
  rw [if_neg hnegRace]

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
        kernel.clusterSize ≤ kernel.base.gridSize) := by
      refine ⟨hgrid, hgroup, hsub, horder, hcluster, hcorder⟩
    have hdec : decide (0 < kernel.base.gridSize ∧ 0 < kernel.base.groupSize ∧
        0 < kernel.base.subgroupSize ∧
        kernel.base.groupSize ≤ kernel.base.gridSize ∧ 0 < kernel.clusterSize ∧
        kernel.clusterSize ≤ kernel.base.gridSize) = true :=
      decide_true_of hconj
    simp only [perfStaticSizesOk, hdec]
  have hacc : perfDecisionAccepted (kernelDecision kernel.base) = true := by
    have h := kernelAcceptance kernel.base bound hcb hgrid hgroup hsub horder
    simp only [h, perfDecisionAccepted_accepted]
  exact ⟨kernel, perfCheck_staticAccept kernel default bound hcb hfast hstatic
    hacc⟩

end Gabbro.Core.Ast.LowLevel.PerfCells
