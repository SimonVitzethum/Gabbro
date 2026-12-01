module

public import Core.Ast.LowLevel.Accel.PerfCells.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog

private def gemmKernel : PerfKernel :=
  ⟨128, 128, 2, false, false, some 100000⟩

private def gemmState : PerfState :=
  { clusterSize := 2
    formats := [.f16, .bf16, .tf32, .f8]
    buffers := [4, 5, 6] }

private def reduceState : PerfState :=
  { lanes := [0, 1, 2]
    laneVals := fun _ lane => lane + 10
    scalars := fun _ => 0 }

private def pipeStart : PerfState :=
  { buffers := [8, 9] }

private def pipeIssued : PerfState :=
  { buffers := [8, 9]
    pending := [9]
    tokens := [(0, false)]
    tokenDest := [(0, 9)]
    nextToken := 1
    pc := 1 }

private def pipeArrived : PerfState :=
  { buffers := [8, 9]
    pending := [9]
    tokens := [(0, true)]
    tokenDest := [(0, 9)]
    nextToken := 1
    pc := 1 }

private def pipeDone : PerfState :=
  { buffers := [8, 9]
    tokens := [(0, true)]
    nextToken := 1
    pc := 2 }

/-- A GEMM kernel with a two-group cluster and a warpgroup matrix operation:
    its declaration is accepted, the f16 format is admitted on its held tiles
    and rank one of the cluster resolves. -/
def PerfGemmKernelAussage : Prop :=
  ∃ (kernel : PerfKernel) (s : PerfState),
    kernel = gemmKernel ∧ s = gemmState ∧
    perfKernelDecision kernel = .accepted kernel ∧
    wgmmaAdmissible s .f16 4 5 6 0 = true ∧
    clusterRankAdmissible s 1 = true

theorem perfGemm_erfuellbar : PerfGemmKernelAussage := by
  refine ⟨gemmKernel, gemmState, rfl, rfl, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

/-- A reduction kernel over three lanes: the subgroup reduction adds the lane
    values in lane order. -/
def PerfReductionKernelAussage : Prop :=
  ∃ (s : PerfState) (result : List Nat),
    s = reduceState ∧
    evaluateSubgroup s [] (.reduce .add) 0 1 2 7 = some (s, .values result) ∧
    result = [33]

theorem perfReduction_erfuellbar : PerfReductionKernelAussage := by
  refine ⟨reduceState, [33], rfl, ?_, rfl⟩
  rfl

/-- A copy pipeline over two buffers: the issue guards the destination, the
    read before the wait is refused, the device answer completes the token and
    the wait releases the destination readable again. -/
def PerfPipelineKernelAussage : Prop :=
  ∃ (s mid arrived next : PerfState),
    s = pipeStart ∧
    evaluateCopy s 8 9 0 7 = some (mid, .issued 0 9) ∧
    mid = pipeIssued ∧ readAdmissible mid 9 = false ∧
    arrived = pipeArrived ∧
    evaluateWait (tokenArrive mid 0) 0 7 = some (next, .waited 0 9) ∧
    next = pipeDone ∧ readAdmissible next 9 = true ∧ next.pending = []

theorem perfPipeline_erfuellbar : PerfPipelineKernelAussage := by
  refine ⟨pipeStart, pipeIssued, pipeArrived, pipeDone,
    rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Counterprogram one: a shuffle on a lane-dependent path is refused instead
    of splitting the subgroup. -/
def PerfDivergentShuffleAussage : Prop :=
  ∃ (s : PerfState) (path : List BranchCondition),
    path = [.laneLess 4] ∧
    evaluateSubgroup s path .shuffle 0 1 2 7 = some (s, .elseCell 7)

theorem perfDivergentShuffle_refused : PerfDivergentShuffleAussage := by
  let s : PerfState :=
    { lanes := [0, 1], laneVals := fun _ lane => lane, scalars := fun _ => 0 }
  refine ⟨s, [.laneLess 4], rfl, ?_⟩
  have hd : uniformPathDecide [.laneLess 4] = false := by
    simp only [uniformPathDecide, BranchCondition.uniform, Bool.false_and]
  have hc : ¬ (subgroupPathAdmissible [.laneLess 4] = true ∧ s.lanes ≠ []) := by
    intro hc
    rcases hc with ⟨hc1, _⟩
    simp only [subgroupPathAdmissible, hd, Bool.false_eq_true] at hc1
  rw [evaluateSubgroup, if_neg hc]

/-- Counterprogram two: reading a buffer with an outstanding copy is refused. -/
def PerfReadBeforeWaitAussage : Prop :=
  ∃ (s : PerfState),
    s.buffers = [8, 9] ∧ s.pending = [9] ∧ readAdmissible s 9 = false

theorem perfReadBeforeWait_refused : PerfReadBeforeWaitAussage := by
  let s : PerfState := { buffers := [8, 9], pending := [9] }
  refine ⟨s, rfl, rfl, ?_⟩
  rfl

/-- Counterprogram three: a grid-wide barrier without every group resident
    takes the else channel instead of hanging. -/
def PerfNonResidentGridAussage : Prop :=
  ∃ (s : PerfState),
    s.cooperative = true ∧ s.groupCount = 4 ∧ s.residentGroups = 2 ∧
    evaluateGridBarrier s 7 = some (s, .elseCell 7)

theorem perfNonResidentGrid_refused : PerfNonResidentGridAussage := by
  let s : PerfState := { cooperative := true, groupCount := 4, residentGroups := 2 }
  refine ⟨s, rfl, rfl, rfl, ?_⟩
  have hne : ¬ gridBarrierAdmissible s = true := by
    intro ht
    obtain ⟨_, hres⟩ := (gridBarrierAdmissible_iff s).1 ht
    have hle : (4:Nat) ≤ (2:Nat) := hres
    omega
  rw [evaluateGridBarrier, if_neg hne]

/-- Counterprogram four: a warp pipeline with more stages than the row allows
    is refused instead of hanging. -/
def PerfHangingPipeAussage : Prop :=
  ∃ (s : PerfState),
    s.maxStages = 2 ∧ s.warpsPerGroup = 4 ∧
    evaluatePipe s 2 2 5 7 = some (s, .elseCell 7)

theorem perfHangingPipe_refused : PerfHangingPipeAussage := by
  let s : PerfState := { maxStages := 2, warpsPerGroup := 4 }
  refine ⟨s, rfl, rfl, ?_⟩
  have hnot : ¬ (0 < 2 ∧ 0 < 2 ∧ 0 < 5 ∧ 5 ≤ (2:Nat) ∧
      2 + 2 ≤ (4:Nat)) := by
    omega
  have hbad : pipeAdmissible s 2 2 5 = false := decide_eq_false hnot
  rw [evaluatePipe, if_pos hbad]

/-- The joint satisfiability of the accepted kernels: GEMM with cluster and
    warpgroup operation, subgroup reduction and the copy pipeline. -/
def PerfKernelsErfuellbarAussage : Prop :=
  PerfGemmKernelAussage ∧ PerfReductionKernelAussage ∧ PerfPipelineKernelAussage

/-- The joint refusal of the four counterprograms: divergent shuffle, read
    before wait, non-resident grid barrier and hanging warp pipeline. -/
def PerfCounterRefusedAussage : Prop :=
  PerfDivergentShuffleAussage ∧ PerfReadBeforeWaitAussage ∧
    PerfNonResidentGridAussage ∧ PerfHangingPipeAussage

theorem perfKernels_erfuellbar : PerfKernelsErfuellbarAussage :=
  ⟨perfGemm_erfuellbar, perfReduction_erfuellbar, perfPipeline_erfuellbar⟩

theorem perfCounter_refused : PerfCounterRefusedAussage :=
  ⟨perfDivergentShuffle_refused, perfReadBeforeWait_refused,
    perfNonResidentGrid_refused, perfHangingPipe_refused⟩

end Gabbro.Core.Ast.LowLevel.PerfCells
