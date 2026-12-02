module

public import Core.Ast.LowLevel.Accel.PerfCells.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

theorem decide_true_of {p : Prop} [Decidable p] (h : p) : decide p = true := by
  cases hdec : decide p with
  | true => rfl
  | false => exact (of_decide_eq_false hdec h).elim

theorem decide_false_of {p : Prop} [Decidable p] (h : ¬p) : decide p = false :=
  decide_eq_false h

/-- A kernel body: straight-line performance-cell instructions with explicit
    branches on the shared branch conditions. Convergence is decided from this
    control flow, never from an accompanying path list. -/
inductive PerfStmt where
  | op (instr : PerfCellInstruction)
  | branch (cond : BranchCondition) (thenBranch elseBranch : List PerfStmt)

abbrev PerfBody := List PerfStmt

/-- The refusal handler carried by an instruction. -/
def perfOpHandler : PerfCellInstruction → Nat
  | .subgroup _ _ _ _ _ handler => handler
  | .fma _ _ _ _ handler => handler
  | .asyncCopy _ _ _ _ handler => handler
  | .asyncWait _ handler => handler
  | .cluster _ _ _ handler => handler
  | .gridBarrier handler => handler
  | .wgmma _ _ _ _ _ _ handler => handler
  | .warpSplit _ _ _ handler => handler

/-- The buffer slots an instruction reads. A guarded destination is never read
    before the wait of its token. -/
def perfOpReads : PerfCellInstruction → List Nat
  | .subgroup _ x pred _ _ _ => [x, pred]
  | .fma a b c _ _ => [a, b, c]
  | .asyncCopy _ src _ _ _ => [src]
  | .asyncWait _ _ => []
  | .cluster .rank _ _ _ => []
  | .cluster .shared buf _ _ => [buf]
  | .cluster .barrier _ _ _ => []
  | .gridBarrier _ => []
  | .wgmma _ aTile bDesc _ _ _ _ => [aTile, bDesc]
  | .warpSplit _ _ _ _ => []

/-- The token and destination an instruction issues, if any. -/
def perfOpIssue : PerfCellInstruction → Option (Nat × Nat)
  | .asyncCopy _ _ dst token _ => some (token, dst)
  | .wgmma _ _ _ acc token _ _ => some (token, acc)
  | _ => none

/-- The token an instruction waits for, if any. -/
def perfOpWait : PerfCellInstruction → Option Nat
  | .asyncWait token _ => some token
  | _ => none

/-- Whether an instruction needs a convergent control path: subgroup
    operations and the cluster barrier. -/
def perfOpNeedsConvergence : PerfCellInstruction → Bool
  | .subgroup _ _ _ _ _ _ => true
  | .cluster .barrier _ _ _ => true
  | _ => false

/-- The unit cost of one instruction in the model's cost model over the kernel
    body. Matrix operations cost more than scalar ones; branches cost one plus
    the worst of both sides. -/
def perfOpCost : PerfCellInstruction → Nat
  | .subgroup _ _ _ _ _ _ => 2
  | .fma _ _ _ _ _ => 1
  | .asyncCopy _ _ _ _ _ => 3
  | .asyncWait _ _ => 1
  | .cluster .barrier _ _ _ => 2
  | .cluster _ _ _ _ => 1
  | .gridBarrier _ => 2
  | .wgmma _ _ _ _ _ _ _ => 16
  | .warpSplit _ _ _ _ => 1

/-- The worst-case cost of a body: straight-line cost plus, for a branch,
    one plus the cost of both sides. -/
def perfBodyCost : PerfBody → Nat
  | [] => 0
  | .op instr :: rest => perfOpCost instr + perfBodyCost rest
  | .branch _ thenB elseB :: rest =>
      (1 + perfBodyCost thenB + perfBodyCost elseB) + perfBodyCost rest

/-- Convergence from the control flow: subgroup operations and cluster
    barriers occur only under a uniform prefix. A branch on a lane-dependent
    condition makes its nested paths non-uniform. -/
def perfStmtsConvergent : PerfBody → Bool → Bool
  | [], _ => true
  | .op instr :: rest, uniform =>
      ((!perfOpNeedsConvergence instr) || uniform) && perfStmtsConvergent rest uniform
  | .branch cond thenB elseB :: rest, uniform =>
      perfStmtsConvergent thenB (uniform && cond.uniform) &&
        perfStmtsConvergent elseB (uniform && cond.uniform) &&
        perfStmtsConvergent rest uniform

def perfBodyConvergent (body : PerfBody) : Bool :=
  perfStmtsConvergent body true

/-- Whether a body contains a grid-wide barrier. -/
def perfStmtsHaveGridBarrier : PerfBody → Bool
  | [] => false
  | .op (.gridBarrier _) :: _ => true
  | .op _ :: rest => perfStmtsHaveGridBarrier rest
  | .branch _ thenB elseB :: rest =>
      perfStmtsHaveGridBarrier thenB || perfStmtsHaveGridBarrier elseB ||
        perfStmtsHaveGridBarrier rest

/-- The static token discipline of a body, over the guards held on entry:
    an issue needs a fresh token and unread guarded destinations, a read
    never names a guarded destination, and both sides of a branch end with
    the same guards. `none` is a refused body. -/
def perfStmtsDisciplined : PerfBody → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], guards => some guards
  | .op instr :: rest, guards =>
      match perfOpIssue instr, perfOpWait instr with
      | some (token, dest), _ =>
          if guards.any (fun p => p.1 == token) then none
          else if (perfOpReads instr).any (fun b => guards.any (fun p => p.2 == b)) then none
          else perfStmtsDisciplined rest ((token, dest) :: guards)
      | none, some token =>
          perfStmtsDisciplined rest (guards.filter (fun p => p.1 != token))
      | none, none =>
          if (perfOpReads instr).any (fun b => guards.any (fun p => p.2 == b)) then none
          else perfStmtsDisciplined rest guards
  | .branch _ thenB elseB :: rest, guards =>
      match perfStmtsDisciplined thenB guards, perfStmtsDisciplined elseB guards with
      | some guards₁, some guards₂ =>
          if decide (guards₁ = guards₂) then perfStmtsDisciplined rest guards₁
          else none
      | _, _ => none

/-- A disciplined body issues every token, waits every issued token on all
    paths before it ends, and never reads a guarded destination. -/
def perfBodyDisciplined (body : PerfBody) : Bool :=
  match perfStmtsDisciplined body [] with
  | some [] => true
  | _ => false

/-- The number of groups of a kernel launch. -/
def perfGroupCount (kernel : PerfKernelDecl) : Nat :=
  if kernel.base.groupSize = 0 then 0
  else kernel.base.gridSize / kernel.base.groupSize

/-- The buffer slots an instruction writes: the destinations its issue
    guards. Reads never write; an instruction without an issue writes
    nothing shared. -/
def perfOpWrites : PerfCellInstruction → List Nat
  | .asyncCopy _ _ dst _ _ => [dst]
  | .wgmma _ _ _ acc _ _ _ => [acc]
  | _ => []

/-- Every issued destination of the instruction agrees with its write
    footprint: the footprint covers exactly the issues. -/
theorem perfOpWrites_issue (instr : PerfCellInstruction) :
    perfOpWrites instr =
      match perfOpIssue instr with
      | some (_, dst) => [dst]
      | none => [] := by
  cases instr <;> rfl

/-- The atomic slots of an instruction. The body language has no atomic
    instructions, so the exclusion of sufficiently scoped atomics from the
    race check is vacuous. A future atomic form extends this list and the
    check below. -/
def perfOpAtomics : PerfCellInstruction → List Nat
  | _ => []

/-- The body language holds no atomics: the atomic footprint is empty. -/
theorem perfOpAtomics_empty (instr : PerfCellInstruction) :
    perfOpAtomics instr = [] := by
  cases instr <;> rfl

/-- The static write footprint of a body: every issued destination on every
    path, including both sides of every branch. Reads never conflict, so
    only writes are collected. -/
def perfBodyWrites : PerfBody → List Nat
  | [] => []
  | .op instr :: rest => perfOpWrites instr ++ perfBodyWrites rest
  | .branch _ thenB elseB :: rest =>
      perfBodyWrites thenB ++ perfBodyWrites elseB ++ perfBodyWrites rest

/-- Static race freedom: the body has no static write. Every lane runs the
    same body, so any static write is written by every lane to the same
    cell and two lanes conflict. Barrier markers never conflict, so phases
    separated by a barrier do not help: both accesses still appear in the
    same event list. -/
def perfBodyRaceFree (body : PerfBody) : Bool :=
  decide (perfBodyWrites body = [])

/-- The checker reasons for a kernel body. The static reasons reuse the
    shared kernel decision; the body reasons are decided over the body:
    its cost against the bound, convergence from its control flow, its
    token discipline, the residency of its grid barrier, and static race
    freedom from its write footprint. -/
inductive PerfCheckRefusal where
  | missingCostBound
  | invalidSize
  | fastMath
  | costExceeded
  | nonConvergent
  | undisciplined
  | nonResidentGrid
  | race
  deriving DecidableEq

inductive PerfCheckDecision where
  | accepted (kernel : PerfKernelDecl)
  | refused (reason : PerfCheckRefusal)

def perfKernelCheck (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody) : PerfCheckDecision :=
  match kernel.base.costBound with
  | none => .refused .missingCostBound
  | some bound =>
      if kernel.fastMath = true then .refused .fastMath
      else if perfStaticSizesOk kernel = false then .refused .invalidSize
      else if perfDecisionAccepted (kernelDecision kernel.base) = false then
        .refused .invalidSize
      else if decide (bound < perfBodyCost body) = true then
        .refused .costExceeded
      else if perfBodyConvergent body = false then .refused .nonConvergent
      else if perfBodyDisciplined body = false then .refused .undisciplined
      else if (perfStmtsHaveGridBarrier body &&
          !gridBarrierAdmissible dispatch (perfGroupCount kernel)) = true then
        .refused .nonResidentGrid
      else if perfBodyRaceFree body = false then .refused .race
      else .accepted kernel

/-- One recorded step of a body run: the instruction, the uniformity of its
    control-flow prefix, the frame before it and its outcome. -/
structure PerfStep where
  op : PerfCellInstruction
  uniform : Bool
  pre : PerfState
  result : PerfCellResult

/-- The value of a branch condition for a group run. Lane-dependent
    conditions are decided unanimously over the lanes of the group; the
    checker only ever uses their uniformity. -/
def perfCondHolds (cond : BranchCondition) (s : PerfState) : Bool :=
  match cond with
  | .constant value => value
  | .laneLess bound => s.group.lanes.all (fun lane => decide (lane < bound))
  | .laneEqual lane bound =>
      decide (s.scalars lane = bound) && s.group.lanes.all (fun l => l == lane)

def forceElse (fallback : PerfState × PerfCellResult) :
    Option (PerfState × PerfCellResult) → PerfState × PerfCellResult
  | some result => result
  | none => fallback

/-- One instruction of a body run. A subgroup operation or cluster barrier
    under a non-uniform prefix takes the refusal channel without evaluating,
    so a subgroup can never split at an operation. The grid barrier reads
    the residency of the dispatch. -/
def perfExecOp (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (uniform : Bool) : PerfState × PerfCellResult :=
  match instr with
  | .subgroup o x pred lane out handler =>
      if !uniform then (s, .elseCell handler)
      else forceElse (s, .elseCell handler) (evaluateSubgroup s [] o x pred lane handler)
  | .fma a b c out handler =>
      forceElse (s, .elseCell handler) (evaluateFma s a b c handler)
  | .asyncCopy kind src dst token handler =>
      forceElse (s, .elseCell handler) (evaluateCopy s src dst token handler)
  | .asyncWait token handler =>
      forceElse (s, .elseCell handler) (evaluateWait s token handler)
  | .cluster .barrier buf out handler =>
      if !uniform then (s, .elseCell handler)
      else forceElse (s, .elseCell handler) (evaluateClusterBarrier s [] handler)
  | .cluster .rank buf out handler =>
      forceElse (s, .elseCell handler)
        (evaluateClusterRank s (s.scalars buf) handler)
  | .cluster .shared buf out handler =>
      forceElse (s, .elseCell handler)
        (evaluateClusterShared s buf (s.scalars out) handler)
  | .gridBarrier handler =>
      forceElse (s, .elseCell handler) (evaluateGridBarrier dispatch s handler)
  | .wgmma format aTile bDesc acc token out handler =>
      forceElse (s, .elseCell handler) (evaluateWgmma s format aTile bDesc acc token handler)
  | .warpSplit producers consumers stages handler =>
      forceElse (s, .elseCell handler) (evaluatePipe s producers consumers stages handler)

/-- The run cost of one step: the static cost of its instruction. -/
def perfStepCost (step : PerfStep) : Nat :=
  perfOpCost step.op

def perfRunCost (trace : List PerfStep) : Nat :=
  match trace with
  | [] => 0
  | step :: rest => perfStepCost step + perfRunCost rest

/-- The execution of a body from a frame: every step is recorded with its
    uniformity prefix. The executor is total: every instruction evaluates.
    Branch directions follow the group unanimously. -/
def perfExecBody (dispatch : AccelDispatchState) (s : PerfState) :
    PerfBody → Bool → PerfState × List PerfStep
  | [], _ => (s, [])
  | .op instr :: rest, uniform =>
      ((perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest uniform).1,
       ⟨instr, uniform, s, (perfExecOp dispatch s instr uniform).2⟩ ::
         (perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest uniform).2)
  | .branch cond thenB elseB :: rest, uniform =>
      match hcond : perfCondHolds cond s with
      | true =>
          ((perfExecBody dispatch
              (perfExecBody dispatch s thenB (uniform && cond.uniform)).1 rest uniform).1,
           (perfExecBody dispatch s thenB (uniform && cond.uniform)).2 ++
             (perfExecBody dispatch
                (perfExecBody dispatch s thenB (uniform && cond.uniform)).1 rest uniform).2)
      | false =>
          ((perfExecBody dispatch
              (perfExecBody dispatch s elseB (uniform && cond.uniform)).1 rest uniform).1,
           (perfExecBody dispatch s elseB (uniform && cond.uniform)).2 ++
             (perfExecBody dispatch
                (perfExecBody dispatch s elseB (uniform && cond.uniform)).1 rest uniform).2)

/-- Equation lemma for one operation step. -/
theorem perfExecBody_op (dispatch : AccelDispatchState) (s : PerfState)
    (instr : PerfCellInstruction) (rest : PerfBody) (uniform : Bool) :
    perfExecBody dispatch s (.op instr :: rest) uniform =
      ((perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest uniform).1,
       ⟨instr, uniform, s, (perfExecOp dispatch s instr uniform).2⟩ ::
         (perfExecBody dispatch (perfExecOp dispatch s instr uniform).1 rest uniform).2) := by
  simp only [perfExecBody]

end Gabbro.Core.Ast.LowLevel.PerfCells
