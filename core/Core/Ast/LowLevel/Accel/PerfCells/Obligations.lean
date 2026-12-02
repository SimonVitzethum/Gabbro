module

public import Core.Ast.LowLevel.Accel.PerfCells.Body

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Text Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- Every performance-cell form prints to exactly its canonical token
    production. -/
def PerfCellPrintAussage : Prop :=
  ∀ (form : PerfCellForm) (tree : PerfCellTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a slot, a token or a handler. -/
def PerfCellElaborateAussage : Prop :=
  ∀ (form : PerfCellForm) (tree : PerfCellTree form) (scope : PerfCellScope)
    (op : PerfCellInstruction),
    elaboratePerfCell scope tree = some op →
    PerfCellElaborationResult tree scope op

/-- The checker decides the static part over the shared kernel declaration:
    a missing bound, fast-math or bad sizes are refused; admissible static
    sizes with a bound pass the static stage. -/
def PerfKernelStaticAussage : Prop :=
  (∀ kernel : PerfKernelDecl, kernel.base.costBound = none →
    perfKernelCheck kernel default [] = .refused .missingCostBound) ∧
  (∀ kernel : PerfKernelDecl, kernel.fastMath = true → kernel.base.costBound ≠ none →
    perfKernelCheck kernel default [] = .refused .fastMath) ∧
  (∀ kernel : PerfKernelDecl, kernel.fastMath = false → kernel.base.costBound ≠ none →
    perfStaticSizesOk kernel = false →
    perfKernelCheck kernel default [] = .refused .invalidSize) ∧
  (∀ kernel : PerfKernelDecl, kernel.fastMath = false →
    0 < kernel.base.gridSize → 0 < kernel.base.groupSize →
    0 < kernel.base.subgroupSize →
    kernel.base.groupSize ≤ kernel.base.gridSize → 0 < kernel.clusterSize →
    kernel.clusterSize ≤ kernel.base.gridSize →
    ∀ bound : Nat, kernel.base.costBound = some bound →
    ∃ accepted, perfKernelCheck kernel default [] = .accepted accepted)

/-- The checker decides the body cost against the bound of the shared
    declaration: the bound is over the body, not beside it. -/
def PerfBodyCostAussage : Prop :=
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody)
    (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyConvergent body = true → perfBodyDisciplined body = true →
    (perfStmtsHaveGridBarrier body = false ∨
      gridBarrierAdmissible dispatch (perfGroupCount kernel) = true) →
    bound < perfBodyCost body →
    perfKernelCheck kernel dispatch body = .refused .costExceeded) ∧
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody)
    (bound : Nat),
    kernel.base.costBound = some bound →
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyCost body ≤ bound)

/-- The checker decides convergence from the control flow of the body:
    subgroup operations and cluster barriers under a lane-dependent branch
    are refused, never executed divergently. -/
def PerfBodyConvergentAussage : Prop :=
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody)
    (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyDisciplined body = true →
    perfBodyConvergent body = false →
    perfKernelCheck kernel dispatch body = .refused .nonConvergent) ∧
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyConvergent body = true)

/-- The checker decides the token discipline of the body: every issued token
    is waited on all paths before the body ends, and no guarded destination
    is read before its wait. -/
def PerfBodyDisciplineAussage : Prop :=
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody)
    (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyConvergent body = true →
    perfBodyDisciplined body = false →
    perfKernelCheck kernel dispatch body = .refused .undisciplined) ∧
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyDisciplined body = true)

/-- The checker decides static race freedom from the write footprint of the
    body: a body with a static write on any path is refused for its race,
    since every lane runs the same body and two lanes would write the same
    cell; an accepted body is write-free. -/
def PerfBodyRaceAussage : Prop :=
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody)
    (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyConvergent body = true →
    perfBodyDisciplined body = true →
    (perfStmtsHaveGridBarrier body &&
      !gridBarrierAdmissible dispatch (perfGroupCount kernel)) = false →
    perfBodyRaceFree body = false →
    perfKernelCheck kernel dispatch body = .refused .race) ∧
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyRaceFree body = true)

/-- Every subgroup result is a pure function of the lane values, flags and
    scalar slots: two frames agreeing on every lane value, on the flags of
    their group lanes and on the scalar slot give the same outcome. The
    reduction order is the lane order of the shared group shape. -/
def PerfSubgroupPureAussage : Prop :=
  ∀ (s s' : PerfState) (path : List BranchCondition) (op : PerfSubgroupOp)
    (x pred lane handler : Nat),
    s.group.lanes = s'.group.lanes →
    (∀ l, s.laneVals x l = s'.laneVals x l) →
    (∀ l ∈ s.group.lanes, s.laneVals pred l = s'.laneVals pred l) →
    s.scalars lane = s'.scalars lane →
    subgroupValue op s x pred lane = subgroupValue op s' x pred lane

/-- A lane-dependent control path sends every subgroup operation to the
    refusal channel instead of splitting the subgroup. -/
def PerfSubgroupStepAussage : Prop :=
  ∀ (s : PerfState) (path : List BranchCondition) (op : PerfSubgroupOp)
    (x pred lane handler : Nat),
    (∃ condition ∈ path, condition.uniform = false) →
    evaluateSubgroup s path op x pred lane handler = some (s, .elseCell handler)

/-- In every run of every body, no lane reads a buffer of an asynchronous
    copy before the wait of its token: every step whose outcome is not a
    refusal reads only buffers free in its pre-state. -/
def PerfReadAfterWaitAussage : Prop :=
  ∀ (dispatch : AccelDispatchState) (s : PerfState) (body : PerfBody)
    (final : PerfState) (trace : List PerfStep),
    perfExecBody dispatch s body true = (final, trace) →
    ∀ step ∈ trace, step.result.channel = none →
      ∀ buf ∈ perfOpReads step.op, step.pre.pending.contains buf = false

/-- In every run of a convergent body, every subgroup operation and every
    cluster barrier executes under a uniform control-flow prefix: all active
    lanes of the subgroup execute it jointly. -/
def PerfSubgroupConvergentAussage : Prop :=
  ∀ (dispatch : AccelDispatchState) (s : PerfState) (body : PerfBody)
    (final : PerfState) (trace : List PerfStep),
    perfExecBody dispatch s body true = (final, trace) →
    perfBodyConvergent body = true →
    ∀ step ∈ trace, perfOpNeedsConvergence step.op = true → step.uniform = true

/-- An issued copy guards its destination with a fresh incomplete token: the
    destination is unreadable and unwritable until the wait after the device
    answer. -/
def PerfCopyTokenAussage : Prop :=
  (∀ (s : PerfState) (src dst token handler : Nat) (next : PerfState),
    copyAdmissible s src dst token = true →
    evaluateCopy s src dst token handler = some (next, .issued token dst) →
    dst ∈ next.pending ∧ next.pending.contains dst = true ∧
    readAdmissible next dst = false ∧
    (next.tokenDest.find? (fun p => p.1 == token)) = some (token, dst)) ∧
  (∀ (s : PerfState) (buf : Nat),
    s.buffers.contains buf = true → s.pending.contains buf = true →
    readAdmissible s buf = false)

/-- Waiting after the device answer releases the destination; before the
    answer the queue stays pending without halting; an unissued token takes
    the else channel. -/
def PerfCopyWaitAussage : Prop :=
  (∀ (s : PerfState) (token handler dst : Nat) (next : PerfState),
    s.tokenDest.find? (fun p => p.1 == token) = some (token, dst) →
    (tokenArrive s token).tokens.find? (fun p => p.1 == token) = some (token, true) →
    evaluateWait (tokenArrive s token) token handler = some (next, .waited token dst) →
    next.pending.contains dst = false) ∧
  (∀ (s : PerfState) (token handler : Nat),
    s.tokenDest.find? (fun p => p.1 == token) = none →
    evaluateWait s token handler = some (s, .elseCell handler)) ∧
  (∀ (s : PerfState) (token handler dst : Nat),
    s.tokenDest.find? (fun p => p.1 == token) = some (token, dst) →
    s.tokens.find? (fun p => p.1 == token) = some (token, false) →
    evaluateWait s token handler = some (s, .pending))

/-- The cluster barrier needs the convergent path, the rank lies below the
    cluster size, and a shared buffer is held, free and with its rank in
    range. -/
def PerfClusterAussage : Prop :=
  (∀ (s : PerfState) (path : List BranchCondition) (handler : Nat),
    (∃ condition ∈ path, condition.uniform = false) →
    evaluateClusterBarrier s path handler = some (s, .elseCell handler)) ∧
  (∀ (s : PerfState) (rank handler : Nat),
    rank < s.clusterSize →
    evaluateClusterRank s rank handler = some (s, .values [rank])) ∧
  (∀ (s : PerfState) (buf rank handler : Nat),
    s.buffers.contains buf = true → rank < s.clusterSize →
    s.pending.contains buf = false →
    evaluateClusterShared s buf rank handler = some (s, .values [buf]))

/-- The grid-wide barrier advances only for a cooperative dispatch with every
    group resident; otherwise the else channel is taken and no lane hangs. -/
def PerfGridBarrierStepAussage : Prop :=
  (∀ (dispatch : AccelDispatchState) (s : PerfState) (handler : Nat) (next : PerfState),
    dispatch.cooperative = true → s.groupCount ≤ dispatch.residentGroups →
    evaluateGridBarrier dispatch s handler = some (next, .stepped) →
    next.pc = s.pc + 1) ∧
  (∀ (dispatch : AccelDispatchState) (s : PerfState) (handler : Nat),
    (dispatch.cooperative = false ∨ s.groupCount > dispatch.residentGroups) →
    evaluateGridBarrier dispatch s handler = some (s, .elseCell handler))

/-- In every run of a resident cooperative dispatch, every grid barrier of
    the body advances with all groups; a body with a grid barrier is refused
    for a dispatch that is not resident and cooperative. -/
def PerfGridBarrierAussage : Prop :=
  (∀ (dispatch : AccelDispatchState) (s : PerfState) (body : PerfBody)
    (final : PerfState) (trace : List PerfStep),
    perfExecBody dispatch s body true = (final, trace) →
    dispatch.cooperative = true → s.groupCount ≤ dispatch.residentGroups →
    ∀ step ∈ trace, (∃ handler, step.op = .gridBarrier handler) →
      step.result = .stepped) ∧
  (∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (body : PerfBody)
    (bound : Nat),
    kernel.base.costBound = some bound → kernel.fastMath = false →
    perfStaticSizesOk kernel = true →
    perfDecisionAccepted (kernelDecision kernel.base) = true →
    perfBodyCost body ≤ bound → perfBodyConvergent body = true →
    perfBodyDisciplined body = true →
    perfStmtsHaveGridBarrier body = true →
    gridBarrierAdmissible dispatch (perfGroupCount kernel) = false →
    perfKernelCheck kernel dispatch body = .refused .nonResidentGrid)

/-- A matrix operation needs the row format, held and free tiles and a fresh
    token; the issue guards the accumulator until the wait, and no fused
    operation is ever introduced. -/
def PerfWgmmaAussage : Prop :=
  (∀ (s : PerfState) (format : MmaFormat) (aTile bDesc acc token handler : Nat)
    (next : PerfState),
    s.formats.contains format = true → s.buffers.contains aTile = true →
    s.buffers.contains bDesc = true → s.buffers.contains acc = true →
    s.pending.contains aTile = false → s.pending.contains bDesc = false →
    s.pending.contains acc = false → token = s.nextToken →
    evaluateWgmma s format aTile bDesc acc token handler =
      some (next, .issued token acc) →
    acc ∈ next.pending ∧ readAdmissible next acc = false) ∧
  (∀ (s : PerfState) (format : MmaFormat) (aTile bDesc acc token handler : Nat),
    s.formats.contains format = false →
    evaluateWgmma s format aTile bDesc acc token handler =
      some (s, .elseCell handler))

/-- Warp specialization is hang-free exactly for positive fixed roles, a
    positive stage count within the row limit and roles that fit one group:
    such a pipe always steps, anything else is refused without hanging. -/
def PerfPipeHangFreeAussage : Prop :=
  (∀ (s : PerfState) (producers consumers stages handler : Nat) (next : PerfState),
    0 < producers → 0 < consumers → 0 < stages → stages ≤ s.maxStages →
    producers + consumers ≤ s.warpsPerGroup →
    evaluatePipe s producers consumers stages handler = some (next, .stepped) →
    (producers, consumers, stages) ∈ next.pipes) ∧
  (∀ (s : PerfState) (producers consumers stages handler : Nat),
    (producers = 0 ∨ consumers = 0 ∨ stages = 0 ∨
      s.maxStages < stages ∨ s.warpsPerGroup < producers + consumers) →
    evaluatePipe s producers consumers stages handler =
      some (s, .elseCell handler)) ∧
  (∀ (r : PerfCellResult), r.halts = false)

/-- The only fused multiply-add is the explicit `fma` form over free slots:
    it computes exactly `a * b + c` and never takes the refusal channel. A
    reduction or scan over a single lane is that lane's value: nothing is
    reordered or fused. -/
def PerfNoFastMathAussage : Prop :=
  (∀ (s : PerfState) (a b c handler : Nat),
    s.pending.contains a = false → s.pending.contains b = false →
    s.pending.contains c = false →
    evaluateFma s a b c handler =
      some (s, .values [fmaResult (s.scalars a) (s.scalars b) (s.scalars c)])) ∧
  (∀ (a b c : Nat), fmaResult a b c = a * b + c) ∧
  (∀ (op : PerfReduceOp) (values : Nat → Nat) (lane : Nat),
    reduceResult op values [lane] = values lane ∧
    scanResult op values [lane] = [values lane])

/-- Reduction and scan are deterministic in lane order: in every run, a
    jointly executed reduction over free slots folds the lane values in lane
    order, a scan lists every prefix in lane order, and reordering the lanes
    changes the scan. -/
def PerfReduceDeterministicAussage : Prop :=
  (∀ (dispatch : AccelDispatchState) (s : PerfState) (body : PerfBody)
    (final : PerfState) (trace : List PerfStep),
    perfExecBody dispatch s body true = (final, trace) →
    ∀ (step : PerfStep) (rop : PerfReduceOp) (x pred lane out handler : Nat),
      step ∈ trace →
      step.op = .subgroup (.reduce rop) x pred lane out handler →
      step.uniform = true → step.pre.group.lanes ≠ [] →
      step.pre.pending.contains x = false →
      step.pre.pending.contains pred = false →
      step.result =
        .values [reduceResult rop (step.pre.laneVals x) step.pre.group.lanes]) ∧
  (∀ (dispatch : AccelDispatchState) (s : PerfState) (body : PerfBody)
    (final : PerfState) (trace : List PerfStep),
    perfExecBody dispatch s body true = (final, trace) →
    ∀ (step : PerfStep) (rop : PerfReduceOp) (x pred lane out handler : Nat),
      step ∈ trace →
      step.op = .subgroup (.scan rop) x pred lane out handler →
      step.uniform = true → step.pre.group.lanes ≠ [] →
      step.pre.pending.contains x = false →
      step.pre.pending.contains pred = false →
      step.result =
        .values (scanResult rop (step.pre.laneVals x) step.pre.group.lanes)) ∧
  (∃ (lanes : List Nat) (values : Nat → Nat) (rop : PerfReduceOp),
    lanes ≠ [] ∧
    scanResult rop values lanes ≠ scanResult rop values lanes.reverse)

/-- The cost of every run of an accepted body stays within the bound of the
    shared declaration. -/
def PerfCostAussage : Prop :=
  ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState) (s : PerfState)
    (body : PerfBody) (bound : Nat),
    kernel.base.costBound = some bound →
    perfKernelCheck kernel dispatch body = .accepted kernel →
    ∀ (final : PerfState) (trace : List PerfStep),
      perfExecBody dispatch s body true = (final, trace) →
      perfRunCost trace ≤ bound

/-- Without the named unit the same source has the same meaning: the
    subgroup value never reads the row formats, so lowering to vector cells
    changes speed only. -/
def PerfRowVectorAussage : Prop :=
  ∀ (op : PerfSubgroupOp) (s : PerfState) (x pred lane : Nat)
    (formats : List MmaFormat),
    subgroupValue op { s with formats := formats } x pred lane =
    subgroupValue op s x pred lane

/-- The complete proved statement of the performance-cell forms. -/
def PerfCellFormAussage : Prop :=
  PerfCellPrintAussage ∧ PerfCellElaborateAussage

/-- The complete proved packet of the performance-cell family. -/
def PerfCellAussage : Prop :=
  PerfCellFormAussage ∧ PerfKernelStaticAussage ∧ PerfBodyCostAussage ∧
    PerfBodyConvergentAussage ∧ PerfBodyDisciplineAussage ∧
    PerfSubgroupPureAussage ∧ PerfSubgroupStepAussage ∧
    PerfReadAfterWaitAussage ∧ PerfSubgroupConvergentAussage ∧
    PerfCopyTokenAussage ∧ PerfCopyWaitAussage ∧
    PerfClusterAussage ∧ PerfGridBarrierStepAussage ∧ PerfGridBarrierAussage ∧
    PerfWgmmaAussage ∧ PerfPipeHangFreeAussage ∧ PerfNoFastMathAussage ∧
    PerfReduceDeterministicAussage ∧ PerfCostAussage ∧ PerfRowVectorAussage

end Gabbro.Core.Ast.LowLevel.PerfCells
