module

public import Core.Ast.LowLevel.Accel.PerfCells.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Text Gabbro.Core.Ast.LowLevel.Accel Katalog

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

/-- A kernel without a cost bound or with fast-math is refused, never warned
    about; admissible sizes with a bound are accepted. -/
def PerfKernelDecisionAussage : Prop :=
  (∀ kernel : PerfKernel, kernel.costBound = none →
    perfKernelDecision kernel = .refused .missingCostBound) ∧
  (∀ kernel : PerfKernel, kernel.fastMath = true → kernel.costBound ≠ none →
    perfKernelDecision kernel = .refused .fastMath) ∧
  (∀ kernel : PerfKernel, kernel.fastMath = false →
    0 < kernel.gridSize → 0 < kernel.groupSize →
    kernel.groupSize ≤ kernel.gridSize → 0 < kernel.clusterSize →
    kernel.clusterSize ≤ kernel.gridSize →
    kernel.costBound ≠ none → ∃ accepted, perfKernelDecision kernel = .accepted accepted)

/-- Every subgroup result is a pure function of the lane values, flags and
    scalar slots: two frames agreeing on every lane value, on the flags of
    their lanes and on the scalar slot give the same outcome. The reduction
    order is the lane order. -/
def PerfSubgroupPureAussage : Prop :=
  ∀ (s s' : PerfState) (path : List BranchCondition) (op : PerfSubgroupOp)
    (x pred lane handler : Nat),
    s.lanes = s'.lanes →
    (∀ l, s.laneVals x l = s'.laneVals x l) →
    (∀ l ∈ s.lanes, s.laneVals pred l = s'.laneVals pred l) →
    s.scalars lane = s'.scalars lane →
    subgroupValue op s x pred lane = subgroupValue op s' x pred lane

/-- A lane-dependent control path sends every subgroup operation to the
    refusal channel instead of splitting the subgroup. -/
def PerfSubgroupConvergentAussage : Prop :=
  ∀ (s : PerfState) (path : List BranchCondition) (op : PerfSubgroupOp)
    (x pred lane handler : Nat),
    (∃ condition ∈ path, condition.uniform = false) →
    evaluateSubgroup s path op x pred lane handler = some (s, .elseCell handler)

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
    cluster size, and a shared buffer is held with its rank in range. -/
def PerfClusterAussage : Prop :=
  (∀ (s : PerfState) (path : List BranchCondition) (handler : Nat),
    (∃ condition ∈ path, condition.uniform = false) →
    evaluateClusterBarrier s path handler = some (s, .elseCell handler)) ∧
  (∀ (s : PerfState) (rank handler : Nat),
    rank < s.clusterSize →
    evaluateClusterRank s rank handler = some (s, .values [rank])) ∧
  (∀ (s : PerfState) (buf rank handler : Nat),
    s.buffers.contains buf = true → rank < s.clusterSize →
    evaluateClusterShared s buf rank handler = some (s, .values [buf]))

/-- The grid-wide barrier advances only for a cooperative kernel with every
    group resident; otherwise the else channel is taken and no lane hangs. -/
def PerfGridBarrierAussage : Prop :=
  (∀ (s : PerfState) (handler : Nat) (next : PerfState),
    s.cooperative = true → s.groupCount ≤ s.residentGroups →
    evaluateGridBarrier s handler = some (next, .stepped) →
    next.pc = s.pc + 1) ∧
  (∀ (s : PerfState) (handler : Nat),
    (s.cooperative = false ∨ s.residentGroups < s.groupCount) →
    evaluateGridBarrier s handler = some (s, .elseCell handler))

/-- A matrix operation needs the row format, held tiles and a free
    accumulator; the issue guards the accumulator until the wait, and no
    fused operation is ever introduced. -/
def PerfWgmmaAussage : Prop :=
  (∀ (s : PerfState) (format : MmaFormat) (aTile bDesc acc token handler : Nat)
    (next : PerfState),
    s.formats.contains format = true → s.buffers.contains aTile = true →
    s.buffers.contains bDesc = true → s.buffers.contains acc = true →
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

/-- The only fused multiply-add is the explicit `fma` form: it computes
    exactly `a * b + c` and never takes the refusal channel. A reduction or
    scan over a single lane is that lane's value: nothing is reordered or
    fused. -/
def PerfNoFastMathAussage : Prop :=
  (∀ (s : PerfState) (a b c handler : Nat),
    evaluateFma s a b c handler =
      some (s, .values [fmaResult (s.scalars a) (s.scalars b) (s.scalars c)])) ∧
  (∀ (a b c : Nat), fmaResult a b c = a * b + c) ∧
  (∀ (op : PerfReduceOp) (values : Nat → Nat) (lane : Nat),
    reduceResult op values [lane] = values lane ∧
    scanResult op values [lane] = [values lane])

/-- Without the named unit the same source has the same meaning: the
    subgroup value never reads the row formats, so lowering to vector cells
    changes speed only. -/
def PerfRowVectorAussage : Prop :=
  ∀ (op : PerfSubgroupOp) (s : PerfState) (x pred lane : Nat)
    (formats : List MmaFormat),
    subgroupValue op { s with formats := formats } x pred lane =
    subgroupValue op s x pred lane

/-- The complete proved statement of the performance-cell family. -/
def PerfCellFormAussage : Prop :=
  PerfCellPrintAussage ∧ PerfCellElaborateAussage

/-- The complete proved packet of the performance-cell family. -/
def PerfCellAussage : Prop :=
  PerfCellFormAussage ∧ PerfKernelDecisionAussage ∧ PerfSubgroupPureAussage ∧
    PerfSubgroupConvergentAussage ∧ PerfCopyTokenAussage ∧ PerfCopyWaitAussage ∧
    PerfClusterAussage ∧ PerfGridBarrierAussage ∧ PerfWgmmaAussage ∧
    PerfPipeHangFreeAussage ∧ PerfNoFastMathAussage ∧ PerfRowVectorAussage

end Gabbro.Core.Ast.LowLevel.PerfCells
