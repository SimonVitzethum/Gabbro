module

public import Core.Ast.LowLevel.Accel.PerfCells.RunProofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast

def perfKernelName : Identifier :=
  keywordName 'p' ['e', 'r', 'f'] (by decide) (by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide)

/-- The shared base declaration of the kernel witnesses: 128 lanes in groups
    of 32 with subgroups of 8. -/
def witnessBase : KernelDecl :=
  ⟨perfKernelName, 128, 32, 8, some 100⟩

def tripleKernel : PerfKernelDecl :=
  ⟨witnessBase, 2, true, false⟩

def tripleDispatch : AccelDispatchState :=
  { residentGroups := 4, cooperative := true }

/-- The accepted body: an explicit fused multiply-add, a subgroup reduction
    and the grid-wide barrier. It issues nothing, so no two lanes ever write
    the same cell. The former warpgroup matrix issue wrote one accumulator
    from every lane and is refused for its race since the race check. -/
def tripleBody : PerfBody :=
  [.op (.fma 0 1 2 3 7), .op (.subgroup (.reduce .add) 0 1 2 3 7),
    .op (.gridBarrier 7)]

/-- The observation frame: three lanes with values ten above the lane index,
    the three tiles held and free, four groups running. -/
def obsState : PerfState :=
  { group := ⟨[0, 1, 2], 1⟩
    laneVals := fun _ lane => lane + 10
    buffers := [4, 5, 6]
    groupCount := 4
    clusterSize := 2
    formats := [.f4] }

/-- The joint satisfiability of the accepted triple: the checker accepts the
    body, which is convergent and disciplined and stays within the bound of
    the shared declaration. -/
def PerfAcceptedTripleAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody),
    kernel = tripleKernel ∧ dispatch = tripleDispatch ∧ body = tripleBody ∧
    perfKernelCheck kernel dispatch body = .accepted kernel ∧
    perfBodyConvergent body = true ∧ perfBodyDisciplined body = true ∧
    perfBodyCost body ≤ 100

theorem perfAcceptedTriple_erfuellbar : PerfAcceptedTripleAussage := by
  refine ⟨tripleKernel, tripleDispatch, tripleBody, rfl, rfl, rfl, ?_, ?_, ?_,
    ?_⟩
  · have h1 : tripleKernel.base.costBound = some 100 := rfl
    have h2 : tripleKernel.fastMath = false := rfl
    have h3 : perfStaticSizesOk tripleKernel = true := rfl
    have h4 : kernelDecision tripleKernel.base =
        .accepted tripleKernel.base := rfl
    have h5 : decide (100 < perfBodyCost tripleBody) = false := by
      simp only [tripleBody, perfBodyCost, perfOpCost]
      rfl
    have h6 : perfBodyConvergent tripleBody = true := by
      simp only [tripleBody, perfBodyConvergent, perfStmtsConvergent,
        perfOpNeedsConvergence]
      rfl
    have h7 : perfBodyDisciplined tripleBody = true := by
      simp only [tripleBody, perfBodyDisciplined, perfStmtsDisciplined,
        perfOpIssue, perfOpWait, perfOpReads]
      rfl
    have h8 : (perfStmtsHaveGridBarrier tripleBody &&
        !gridBarrierAdmissible tripleDispatch
          (perfGroupCount tripleKernel)) = false := by
      simp only [tripleBody, tripleDispatch, tripleKernel, witnessBase,
        perfStmtsHaveGridBarrier, perfGroupCount, gridBarrierAdmissible]
      rfl
    have h9 : perfBodyRaceFree tripleBody = true := by
      simp only [tripleBody, perfBodyRaceFree, perfBodyWrites, perfOpWrites,
        List.nil_append, List.append_nil]
      rfl
    simp only [perfKernelCheck, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  · simp only [tripleBody, perfBodyConvergent, perfStmtsConvergent,
      perfOpNeedsConvergence]
    rfl
  · simp only [tripleBody, perfBodyDisciplined, perfStmtsDisciplined,
      perfOpIssue, perfOpWait, perfOpReads]
    rfl
  · simp only [tripleBody, perfBodyCost, perfOpCost]
    omega

/-- The accepted body runs cleanly: no step reads a guarded buffer, every
    convergent step runs jointly, the reduction folds in lane order and the
    grid barrier steps. -/
def PerfAcceptedRunsAussage : Prop :=
  (∀ step ∈ (perfExecBody tripleDispatch obsState tripleBody true).2,
    step.result.channel = none →
    ∀ buf ∈ perfOpReads step.op, step.pre.pending.contains buf = false) ∧
  (∀ step ∈ (perfExecBody tripleDispatch obsState tripleBody true).2,
    perfOpNeedsConvergence step.op = true → step.uniform = true) ∧
  (∀ step ∈ (perfExecBody tripleDispatch obsState tripleBody true).2,
    ∀ (x pred lane out handler : Nat),
      step.op = .subgroup (.reduce .add) x pred lane out handler →
      step.uniform = true → step.pre.group.lanes ≠ [] →
      step.pre.pending.contains x = false →
      step.pre.pending.contains pred = false →
      step.result =
        .values [reduceResult .add (step.pre.laneVals x)
          step.pre.group.lanes]) ∧
  (∀ step ∈ (perfExecBody tripleDispatch obsState tripleBody true).2,
    (∃ handler, step.op = .gridBarrier handler) → step.result = .stepped) ∧
  perfRunCost (perfExecBody tripleDispatch obsState tripleBody true).2 ≤ 100

theorem perfAcceptedRuns_erfuellbar : PerfAcceptedRunsAussage := by
  have hconv : perfBodyConvergent tripleBody = true := by
    simp only [tripleBody, perfBodyConvergent, perfStmtsConvergent,
      perfOpNeedsConvergence]
    rfl
  have hcoop : tripleDispatch.cooperative = true := rfl
  have hres : obsState.groupCount ≤ tripleDispatch.residentGroups := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro step hmem hchan buf hbuf
    exact perfRun_readFree_aux tripleDispatch obsState tripleBody true step
      hmem hchan buf hbuf
  · intro step hmem hneed
    exact perfRun_convergent_aux tripleDispatch obsState tripleBody true hconv
      step hmem hneed
  · intro step hmem x pred lane out handler hop huni hne hfreeX hfreePred
    exact perfRun_reduce_aux tripleDispatch obsState tripleBody true step hmem
      .add x pred lane out handler hop huni hne hfreeX hfreePred
  · intro step hmem hop
    exact perfRun_grid_aux tripleDispatch obsState tripleBody true hcoop hres
      step hmem hop
  · have hle := perfRunCost_le_bodyCost_aux tripleDispatch obsState tripleBody
      true
    have hcost : perfBodyCost tripleBody ≤ 100 := by
      simp only [tripleBody, perfBodyCost, perfOpCost]
      omega
    omega

/-- Counterprogram one: a kernel without a cost bound is refused. -/
def PerfMissingBoundAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    kernel.base.costBound = none ∧
    perfKernelCheck kernel dispatch body = .refused .missingCostBound

theorem perfMissingBound_refused : PerfMissingBoundAussage := by
  refine ⟨⟨⟨perfKernelName, 128, 32, 8, none⟩, 2, true, false⟩,
    tripleDispatch, [], rfl, ?_⟩
  exact perfCheck_missingBound _ _ _ rfl

/-- Counterprogram two: a kernel with fast-math is refused. -/
def PerfFastMathAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    kernel.fastMath = true ∧
    perfKernelCheck kernel dispatch body = .refused .fastMath

theorem perfFastMath_refused : PerfFastMathAussage := by
  refine ⟨⟨witnessBase, 2, true, true⟩, tripleDispatch, [], rfl, ?_⟩
  exact perfCheck_fastMath _ _ _ 100 rfl rfl

/-- Counterprogram three: a kernel with an empty cluster is refused. -/
def PerfInvalidSizeAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    kernel.clusterSize = 0 ∧
    perfKernelCheck kernel dispatch body = .refused .invalidSize

theorem perfInvalidSize_refused : PerfInvalidSizeAussage := by
  refine ⟨⟨witnessBase, 0, true, false⟩, tripleDispatch, [], rfl, ?_⟩
  exact perfCheck_staticSize _ _ _ 100 rfl rfl rfl

/-- Counterprogram four: a body whose cost exceeds the bound is refused. -/
def PerfCostExceededAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    kernel.base.costBound = some 0 ∧ perfBodyCost body = 1 ∧
    perfKernelCheck kernel dispatch body = .refused .costExceeded

theorem perfCostExceeded_refused : PerfCostExceededAussage := by
  refine ⟨⟨⟨perfKernelName, 128, 32, 8, some 0⟩, 2, true, false⟩,
    tripleDispatch, [.op (.fma 0 1 2 3 7)], rfl, ?_, ?_⟩
  · have hcost : perfBodyCost [.op (.fma 0 1 2 3 7)] = 1 := by
      simp only [perfBodyCost, perfOpCost]
    exact hcost
  have hstatic : perfStaticSizesOk
      ⟨⟨perfKernelName, 128, 32, 8, some 0⟩, 2, true, false⟩ = true := rfl
  have hisAcc : perfDecisionAccepted (kernelDecision
      ⟨perfKernelName, 128, 32, 8, some 0⟩) = true := rfl
  have hlt : 0 < perfBodyCost [.op (.fma 0 1 2 3 7)] := by
    simp only [perfBodyCost, perfOpCost]
    omega
  exact perfCheck_costExceeded _ _ _ 0 rfl rfl hstatic hisAcc hlt

/-- Counterprogram five: a subgroup operation under a lane-dependent branch
    is refused instead of splitting the subgroup. -/
def PerfDivergentShuffleAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    body = [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] ∧
    perfKernelCheck kernel dispatch body = .refused .nonConvergent

theorem perfDivergentShuffle_refused : PerfDivergentShuffleAussage := by
  refine ⟨tripleKernel, tripleDispatch,
    [.branch (.laneLess 4) [.op (.subgroup .shuffle 0 1 2 3 7)] []], rfl, ?_⟩
  have hle : perfBodyCost [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] ≤ 100 := by
    simp only [perfBodyCost, perfOpCost]
    omega
  have hdisc : perfBodyDisciplined [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] = true := by
    simp only [perfBodyDisciplined, perfStmtsDisciplined, perfOpIssue,
      perfOpWait, perfOpReads]
    rfl
  have hconv : perfBodyConvergent [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] = false := by
    simp only [perfBodyConvergent, perfStmtsConvergent,
      perfOpNeedsConvergence]
    rfl
  have hstatic : perfStaticSizesOk tripleKernel = true := rfl
  have hisAcc : perfDecisionAccepted (kernelDecision tripleKernel.base) = true := rfl
  exact perfCheck_nonConvergent _ _ _ 100 rfl rfl hstatic hisAcc hle hdisc
    hconv

/-- Counterprogram six: a token that is never waited for is refused. -/
def PerfUndisciplinedAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    body = [.op (.asyncCopy .groupCopy 4 5 0 7)] ∧
    perfKernelCheck kernel dispatch body = .refused .undisciplined

theorem perfUndisciplined_refused : PerfUndisciplinedAussage := by
  refine ⟨tripleKernel, tripleDispatch,
    [.op (.asyncCopy .groupCopy 4 5 0 7)], rfl, ?_⟩
  have hle : perfBodyCost [.op (.asyncCopy .groupCopy 4 5 0 7)] ≤ 100 := by
    simp only [perfBodyCost, perfOpCost]
    omega
  have hconv : perfBodyConvergent
      [.op (.asyncCopy .groupCopy 4 5 0 7)] = true := by
    simp only [perfBodyConvergent, perfStmtsConvergent, perfOpNeedsConvergence]
    rfl
  have hdisc : perfBodyDisciplined
      [.op (.asyncCopy .groupCopy 4 5 0 7)] = false := by
    simp only [perfBodyDisciplined, perfStmtsDisciplined, perfOpIssue,
      perfOpWait, perfOpReads]
    rfl
  have hstatic : perfStaticSizesOk tripleKernel = true := rfl
  have hisAcc : perfDecisionAccepted (kernelDecision tripleKernel.base) = true := rfl
  exact perfCheck_undisciplined _ _ _ 100 rfl rfl hstatic hisAcc hle hconv
    hdisc

/-- Counterprogram seven: a grid-wide barrier without a resident cooperative
    dispatch takes the refusal instead of hanging. -/
def PerfNonResidentGridAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    dispatch.cooperative = false ∧ body = [.op (.gridBarrier 7)] ∧
    perfKernelCheck kernel dispatch body = .refused .nonResidentGrid

theorem perfNonResidentGrid_refused : PerfNonResidentGridAussage := by
  refine ⟨tripleKernel, default, [.op (.gridBarrier 7)], rfl, rfl, ?_⟩
  have hle : perfBodyCost [.op (.gridBarrier 7)] ≤ 100 := by
    simp only [perfBodyCost, perfOpCost]
    omega
  have hconv : perfBodyConvergent [.op (.gridBarrier 7)] = true := by
    simp only [perfBodyConvergent, perfStmtsConvergent, perfOpNeedsConvergence]
    rfl
  have hdisc : perfBodyDisciplined [.op (.gridBarrier 7)] = true := by
    simp only [perfBodyDisciplined, perfStmtsDisciplined, perfOpIssue,
      perfOpWait, perfOpReads]
    rfl
  have hstatic : perfStaticSizesOk tripleKernel = true := rfl
  have hisAcc : perfDecisionAccepted (kernelDecision tripleKernel.base) = true := rfl
  have hnres : gridBarrierAdmissible default
      (perfGroupCount tripleKernel) = false := rfl
  have hgrid : perfStmtsHaveGridBarrier [.op (.gridBarrier 7)] = true := by
    simp only [perfStmtsHaveGridBarrier]
  exact perfCheck_nonResidentGrid _ _ _ 100 rfl rfl hstatic hisAcc hle hconv
    hdisc hgrid hnres

/-- Counterprogram eight: two lanes writing the same cell without a barrier
    are refused for their race. The warpgroup matrix issue writes one
    accumulator from every lane, so the static write footprint is nonempty
    although cost, convergence, discipline and residency all pass. -/
def PerfRaceRefusedAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    body = [.op (.wgmma .f4 4 5 6 0 3 7), .op (.asyncWait 0 7)] ∧
    perfKernelCheck kernel dispatch body = .refused .race

theorem perfRace_refused : PerfRaceRefusedAussage := by
  refine ⟨tripleKernel, tripleDispatch,
    [.op (.wgmma .f4 4 5 6 0 3 7), .op (.asyncWait 0 7)], rfl, ?_⟩
  have hle : perfBodyCost [.op (.wgmma .f4 4 5 6 0 3 7),
      .op (.asyncWait 0 7)] ≤ 100 := by
    simp only [perfBodyCost, perfOpCost]
    omega
  have hconv : perfBodyConvergent [.op (.wgmma .f4 4 5 6 0 3 7),
      .op (.asyncWait 0 7)] = true := by
    simp only [perfBodyConvergent, perfStmtsConvergent, perfOpNeedsConvergence]
    rfl
  have hdisc : perfBodyDisciplined [.op (.wgmma .f4 4 5 6 0 3 7),
      .op (.asyncWait 0 7)] = true := by
    simp only [perfBodyDisciplined, perfStmtsDisciplined, perfOpIssue,
      perfOpWait, perfOpReads]
    rfl
  have hgrid : (perfStmtsHaveGridBarrier [.op (.wgmma .f4 4 5 6 0 3 7),
      .op (.asyncWait 0 7)] &&
      !gridBarrierAdmissible tripleDispatch
        (perfGroupCount tripleKernel)) = false := by
    simp only [perfStmtsHaveGridBarrier, Bool.false_and]
  have hrace : perfBodyRaceFree [.op (.wgmma .f4 4 5 6 0 3 7),
      .op (.asyncWait 0 7)] = false := by
    simp only [perfBodyRaceFree, perfBodyWrites, perfOpWrites,
      List.nil_append, List.append_nil]
    rfl
  have hstatic : perfStaticSizesOk tripleKernel = true := rfl
  have hisAcc : perfDecisionAccepted (kernelDecision tripleKernel.base) = true := rfl
  exact perfCheck_race _ _ _ 100 rfl rfl hstatic hisAcc hle hconv hdisc hgrid
    hrace

/-- The joint satisfiability of the accepted triple and its runs. -/
def PerfKernelsErfuellbarAussage : Prop :=
  PerfAcceptedTripleAussage ∧ PerfAcceptedRunsAussage

/-- The joint refusal of the seven counterprograms. -/
def PerfCounterRefusedAussage : Prop :=
  PerfMissingBoundAussage ∧ PerfFastMathAussage ∧ PerfInvalidSizeAussage ∧
    PerfCostExceededAussage ∧ PerfDivergentShuffleAussage ∧
    PerfUndisciplinedAussage ∧ PerfNonResidentGridAussage

theorem perfKernels_erfuellbar : PerfKernelsErfuellbarAussage :=
  ⟨perfAcceptedTriple_erfuellbar, perfAcceptedRuns_erfuellbar⟩

theorem perfCounter_refused : PerfCounterRefusedAussage :=
  ⟨perfMissingBound_refused, perfFastMath_refused, perfInvalidSize_refused,
    perfCostExceeded_refused, perfDivergentShuffle_refused,
    perfUndisciplined_refused, perfNonResidentGrid_refused⟩

end Gabbro.Core.Ast.LowLevel.PerfCells
