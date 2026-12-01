module

public import Core.Ast.LowLevel.Accel.PerfCells.Syntax
public import Core.Ast.LowLevel.Accel.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog

/-- A performance-cell kernel declaration. The grid holds `gridSize` lanes in
    groups of `groupSize`; `clusterSize` groups form one cluster (`1` without
    clustering). A cooperative kernel may use the grid-wide barrier. The cost
    bound is a checker clause: without it the declaration is refused. -/
structure PerfKernel where
  gridSize : Nat
  groupSize : Nat
  clusterSize : Nat
  cooperative : Bool
  fastMath : Bool
  costBound : Option Nat

inductive PerfKernelRefusal where
  | missingCostBound
  | invalidSize
  | fastMath

inductive PerfKernelDecision where
  | accepted (kernel : PerfKernel)
  | refused (reason : PerfKernelRefusal)

/-- The kernel decision is total: a cost bound, positive ordered sizes and no
    fast-math are required. Fast-math is refused rather than warned about. -/
def perfKernelDecision (kernel : PerfKernel) : PerfKernelDecision :=
  match kernel.costBound with
  | none => .refused .missingCostBound
  | some _ =>
      if kernel.fastMath = true then .refused .fastMath
      else if 0 < kernel.gridSize ∧ 0 < kernel.groupSize ∧
          kernel.groupSize ≤ kernel.gridSize ∧ 0 < kernel.clusterSize ∧
          kernel.clusterSize ≤ kernel.gridSize then
        .accepted kernel
      else .refused .invalidSize

/-- The neutral performance-cell part of the machine frame. `lanes` are the
    lanes of the running group; `buffers` the held buffers and tiles;
    `pending` those with outstanding asynchronous work; `tokens` the issued
    tokens with their completion answer; `tokenDest` the destination each
    token guards. Residency, row formats and pipe limits come from the
    selected catalogue row, never from a raw number. -/
structure PerfState where
  pc : Nat := 0
  lanes : List Nat := []
  buffers : List Nat := []
  pending : List Nat := []
  tokens : List (Nat × Bool) := []
  tokenDest : List (Nat × Nat) := []
  nextToken : Nat := 0
  laneVals : Nat → Nat → Nat := fun _ _ => 0
  scalars : Nat → Nat := fun _ => 0
  residentGroups : Nat := 0
  groupCount : Nat := 0
  cooperative : Bool := false
  clusterSize : Nat := 1
  formats : List MmaFormat := []
  maxStages : Nat := 0
  warpsPerGroup : Nat := 0
  pipes : List (Nat × Nat × Nat) := []

/-- A subgroup operation is admitted exactly on a convergent control path,
    decided by the shared uniform-path rule. -/
def subgroupPathAdmissible (path : List BranchCondition) : Bool :=
  uniformPathDecide path

theorem subgroupPathAdmissible_iff (path : List BranchCondition) :
    subgroupPathAdmissible path = true ↔ uniformPathDecide path = true := by
  simp only [subgroupPathAdmissible]

/-- An asynchronous copy is admitted when both buffers are held, the
    destination has no outstanding work and the token is fresh. -/
def copyAdmissible (s : PerfState) (src dst token : Nat) : Bool :=
  decide (s.buffers.contains src = true ∧ s.buffers.contains dst = true ∧
    s.pending.contains dst = false ∧ token = s.nextToken)

theorem copyAdmissible_iff (s : PerfState) (src dst token : Nat) :
    copyAdmissible s src dst token = true ↔
      s.buffers.contains src = true ∧ s.buffers.contains dst = true ∧
      s.pending.contains dst = false ∧ token = s.nextToken := by
  simp only [copyAdmissible, decide_eq_true_eq]

/-- A wait names an issued token. Completion itself is a device answer read by
    the evaluation, never invented by the checker. -/
def waitAdmissible (s : PerfState) (token : Nat) : Bool :=
  decide ((s.tokenDest.find? (fun p => p.1 == token)).isSome = true)

theorem waitAdmissible_iff (s : PerfState) (token : Nat) :
    waitAdmissible s token = true ↔
      ∃ dst, s.tokenDest.find? (fun p => p.1 == token) = some (token, dst) := by
  simp only [waitAdmissible, decide_eq_true_eq]
  constructor
  · intro h
    cases hfind : s.tokenDest.find? (fun p => p.1 == token) with
    | none =>
        simp only [hfind, Option.isSome_none, Bool.false_eq_true] at h
    | some p =>
        rcases p with ⟨issued, dst⟩
        have heq : issued = token := by
          have hmem := List.find?_some (p := fun p : Nat × Nat => p.1 == token) hfind
          simp only [beq_iff_eq] at hmem
          exact hmem
        subst heq
        exact ⟨dst, hfind⟩
  · rintro ⟨dst, hfind⟩
    simp only [hfind, Option.isSome_some]

/-- A buffer is readable and writable only with no outstanding token guarding
    it. Reading before the wait is refused. -/
def readAdmissible (s : PerfState) (buf : Nat) : Bool :=
  decide (s.buffers.contains buf = true ∧ s.pending.contains buf = false)

theorem readAdmissible_iff (s : PerfState) (buf : Nat) :
    readAdmissible s buf = true ↔
      s.buffers.contains buf = true ∧ s.pending.contains buf = false := by
  simp only [readAdmissible, decide_eq_true_eq]

/-- A cluster barrier needs the same convergent path as every barrier; a rank
    lies below the cluster size; a shared buffer is held and its rank is in
    range. -/
def clusterBarrierAdmissible (path : List BranchCondition) : Bool :=
  uniformPathDecide path

def clusterRankAdmissible (s : PerfState) (rank : Nat) : Bool :=
  decide (rank < s.clusterSize)

def clusterSharedAdmissible (s : PerfState) (buf rank : Nat) : Bool :=
  decide (s.buffers.contains buf = true ∧ rank < s.clusterSize)

/-- The grid-wide barrier is admitted only for a cooperative kernel whose
    every group is resident within the row capacity. Otherwise the else
    channel is taken; the barrier never hangs. -/
def gridBarrierAdmissible (s : PerfState) : Bool :=
  decide (s.cooperative = true ∧ s.groupCount ≤ s.residentGroups)

theorem gridBarrierAdmissible_iff (s : PerfState) :
    gridBarrierAdmissible s = true ↔
      s.cooperative = true ∧ s.groupCount ≤ s.residentGroups := by
  simp only [gridBarrierAdmissible, decide_eq_true_eq]

/-- A matrix operation is admitted when the row names its format, the input
    tiles are held, the accumulator tile has no outstanding work and the
    token is fresh. -/
def wgmmaAdmissible (s : PerfState) (format : MmaFormat) (aTile bDesc acc token : Nat) : Bool :=
  decide (s.formats.contains format = true ∧ s.buffers.contains aTile = true ∧
    s.buffers.contains bDesc = true ∧ s.buffers.contains acc = true ∧
    s.pending.contains acc = false ∧ token = s.nextToken)

theorem wgmmaAdmissible_iff (s : PerfState) (format : MmaFormat)
    (aTile bDesc acc token : Nat) :
    wgmmaAdmissible s format aTile bDesc acc token = true ↔
      s.formats.contains format = true ∧ s.buffers.contains aTile = true ∧
      s.buffers.contains bDesc = true ∧ s.buffers.contains acc = true ∧
      s.pending.contains acc = false ∧ token = s.nextToken := by
  simp only [wgmmaAdmissible, decide_eq_true_eq]

/-- Warp specialization is hang-free for positive fixed roles, a positive
    stage count within the row limit and roles that fit one group. The checker
    decides it; anything else takes the refusal channel. -/
def pipeAdmissible (s : PerfState) (producers consumers stages : Nat) : Bool :=
  decide (0 < producers ∧ 0 < consumers ∧ 0 < stages ∧ stages ≤ s.maxStages ∧
    producers + consumers ≤ s.warpsPerGroup)

theorem pipeAdmissible_iff (s : PerfState) (producers consumers stages : Nat) :
    pipeAdmissible s producers consumers stages = true ↔
      0 < producers ∧ 0 < consumers ∧ 0 < stages ∧ stages ≤ s.maxStages ∧
      producers + consumers ≤ s.warpsPerGroup := by
  simp only [pipeAdmissible, decide_eq_true_eq]

end Gabbro.Core.Ast.LowLevel.PerfCells
