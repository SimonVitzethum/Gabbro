module

public import Core.Ast.LowLevel.Accel.PerfCells.Syntax
public import Core.Ast.LowLevel.Accel.Meaning
public import Core.Ast.LowLevel.Accel.Kernel
public import Core.Ast.LowLevel.Accel.Dispatch.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- A performance kernel declaration. It extends the shared kernel declaration
    (`KernelDecl`: grid and group sizes, the cost bound) with the cluster shape
    of the launch: `clusterSize` groups form one cluster (`1` without
    clustering) and `cooperative` records the cooperative launch. `fastMath`
    is refused, never warned about. -/
structure PerfKernelDecl where
  base : KernelDecl
  clusterSize : Nat
  cooperative : Bool
  fastMath : Bool

/-- The static sizes of a performance kernel: the shared decision on the base
    declaration plus positive ordered cluster sizes within the grid. The
    subgroup size of the shared declaration is included, so the static stage
    decides every size the shared decision needs. -/
def perfStaticSizesOk (kernel : PerfKernelDecl) : Bool :=
  decide (0 < kernel.base.gridSize ∧ 0 < kernel.base.groupSize ∧
    0 < kernel.base.subgroupSize ∧ kernel.base.groupSize ≤ kernel.base.gridSize ∧
    0 < kernel.clusterSize ∧ kernel.clusterSize ≤ kernel.base.gridSize)

/-- Whether the shared kernel decision accepts. -/
def perfDecisionAccepted : KernelDecision → Bool
  | .accepted _ => true
  | .refused _ => false

theorem perfDecisionAccepted_accepted (kernel : KernelDecl) :
    perfDecisionAccepted (.accepted kernel) = true := rfl

theorem perfDecisionAccepted_refused (reason : KernelRefusal) :
    perfDecisionAccepted (.refused reason) = false := rfl

/-- The neutral performance-cell part of the machine frame. The lanes of the
    running group are the shared `GroupShape` of the accelerator machine; the
    residency of the grid (`residentGroups`, `cooperative`) is a property of
    the dispatch, never of this frame. `buffers` are the held buffers and
    tiles; `pending` those with outstanding asynchronous work; `tokens` the
    issued tokens with their completion answer; `tokenDest` the destination
    each token guards. Row formats, the cluster size and pipe limits come from
    the selected catalogue row, never from a raw number. -/
structure PerfState where
  pc : Nat := 0
  group : GroupShape := ⟨[], 1⟩
  buffers : List Nat := []
  pending : List Nat := []
  tokens : List (Nat × Bool) := []
  tokenDest : List (Nat × Nat) := []
  nextToken : Nat := 0
  laneVals : Nat → Nat → Nat := fun _ _ => 0
  scalars : Nat → Nat := fun _ => 0
  groupCount : Nat := 0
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

/-- An asynchronous copy is admitted when both buffers are held, neither has
    outstanding work, and the token is fresh. The source is unreadable while
    pending: no lane reads a buffer of an asynchronous copy before the wait of
    its token. -/
def copyAdmissible (s : PerfState) (src dst token : Nat) : Bool :=
  decide (s.buffers.contains src = true ∧ s.buffers.contains dst = true ∧
    s.pending.contains src = false ∧ s.pending.contains dst = false ∧
    token = s.nextToken)

theorem copyAdmissible_iff (s : PerfState) (src dst token : Nat) :
    copyAdmissible s src dst token = true ↔
      s.buffers.contains src = true ∧ s.buffers.contains dst = true ∧
      s.pending.contains src = false ∧ s.pending.contains dst = false ∧
      token = s.nextToken := by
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
        have hmem := List.find?_some (p := fun p : Nat × Nat => p.1 == token) hfind
        rcases p with ⟨issued, dst⟩
        have heq : issued = token := by
          simp only [beq_iff_eq] at hmem
          exact hmem
        subst heq
        exact ⟨dst, rfl⟩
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
    lies below the cluster size; a shared buffer is held and free with its
    rank in range. -/
def clusterBarrierAdmissible (path : List BranchCondition) : Bool :=
  uniformPathDecide path

def clusterRankAdmissible (s : PerfState) (rank : Nat) : Bool :=
  decide (rank < s.clusterSize)

def clusterSharedAdmissible (s : PerfState) (buf rank : Nat) : Bool :=
  decide (s.buffers.contains buf = true ∧ rank < s.clusterSize ∧
    s.pending.contains buf = false)

theorem clusterSharedAdmissible_iff (s : PerfState) (buf rank : Nat) :
    clusterSharedAdmissible s buf rank = true ↔
      s.buffers.contains buf = true ∧ rank < s.clusterSize ∧
      s.pending.contains buf = false := by
  simp only [clusterSharedAdmissible, decide_eq_true_eq]

/-- The grid-wide barrier is admitted only for a cooperative dispatch whose
    every group is resident within the row capacity. Residency is a property of
    the dispatch; otherwise the else channel is taken and the barrier never
    hangs. -/
def gridBarrierAdmissible (dispatch : AccelDispatchState) (groupCount : Nat) : Bool :=
  decide (dispatch.cooperative = true ∧ groupCount ≤ dispatch.residentGroups)

theorem gridBarrierAdmissible_iff (dispatch : AccelDispatchState) (groupCount : Nat) :
    gridBarrierAdmissible dispatch groupCount = true ↔
      dispatch.cooperative = true ∧ groupCount ≤ dispatch.residentGroups := by
  simp only [gridBarrierAdmissible, decide_eq_true_eq]

/-- A matrix operation is admitted when the row names its format, the input
    tiles are held and free, the accumulator tile is held and free, and the
    token is fresh. -/
def wgmmaAdmissible (s : PerfState) (format : MmaFormat) (aTile bDesc acc token : Nat) : Bool :=
  decide (s.formats.contains format = true ∧ s.buffers.contains aTile = true ∧
    s.buffers.contains bDesc = true ∧ s.buffers.contains acc = true ∧
    s.pending.contains aTile = false ∧ s.pending.contains bDesc = false ∧
    s.pending.contains acc = false ∧ token = s.nextToken)

theorem wgmmaAdmissible_iff (s : PerfState) (format : MmaFormat)
    (aTile bDesc acc token : Nat) :
    wgmmaAdmissible s format aTile bDesc acc token = true ↔
      s.formats.contains format = true ∧ s.buffers.contains aTile = true ∧
      s.buffers.contains bDesc = true ∧ s.buffers.contains acc = true ∧
      s.pending.contains aTile = false ∧ s.pending.contains bDesc = false ∧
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
