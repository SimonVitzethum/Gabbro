module

public import Core.Ast.LowLevel.Accel.PerfCells.Kernels
public import Core.Ast.LowLevel.Accel.Memory

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- The identity of one lane inside the grid: its group, its subgroup and
    the lane itself. -/
structure KernelLaneId where
  group : Nat
  subgroup : Nat
  lane : Nat
  deriving DecidableEq, Repr

/-- One memory event of a lane: its identity, the scope of the accessed
    space, the buffer, whether it writes, and the read or written value.
    Barrier participation is a separate marker event per lane. -/
structure KernelMemEvent where
  lane : KernelLaneId
  scope : SyncScope
  buffer : Nat
  isWrite : Bool
  value : Nat
  isBarrier : Bool
  deriving DecidableEq, Repr

/-- The scope of a memory space: the row extension laid over RC11. Global
    and constant memory is visible system-wide, group memory to one group,
    private memory to one subgroup. -/
def spaceScope : AccelMemClass → SyncScope
  | .global => .system
  | .group => .group
  | AccelMemClass.«private» => .subgroup
  | .constant => .system

def readEv (id : KernelLaneId) (scope : SyncScope) (buf val : Nat) :
    KernelMemEvent :=
  ⟨id, scope, buf, false, val, false⟩

def writeEv (id : KernelLaneId) (scope : SyncScope) (buf val : Nat) :
    KernelMemEvent :=
  ⟨id, scope, buf, true, val, false⟩

def barrierEv (id : KernelLaneId) (scope : SyncScope) : KernelMemEvent :=
  ⟨id, scope, 0, false, 0, true⟩

/-- Two events conflict when they touch the same buffer from different lanes
    and at least one writes. Barrier markers never conflict. -/
def gridConflict (e₁ e₂ : KernelMemEvent) : Prop :=
  e₁.isBarrier = false ∧ e₂.isBarrier = false ∧ e₁.lane ≠ e₂.lane ∧
  e₁.buffer = e₂.buffer ∧ (e₁.isWrite ∨ e₂.isWrite)

/-- A lane rest pairs every remaining statement with the uniformity of its
    own control-flow prefix, exactly as the shared executor threads it:
    branches push `uniform && cond.uniform` for their sides, the suffix keeps
    its flag. -/
abbrev GridRest := List (PerfStmt × Bool)

def gridTagBody : PerfBody → GridRest
  | [] => []
  | stmt :: tail => (stmt, true) :: gridTagBody tail

def gridUntag : GridRest → PerfBody
  | [] => []
  | ((stmt, _) :: tail) => stmt :: gridUntag tail

theorem gridUntag_tag (body : PerfBody) : gridUntag (gridTagBody body) = body := by
  induction body with
  | nil => rfl
  | cons head tail ih =>
      simp only [gridTagBody, gridUntag, ih]

theorem gridUntag_append (a b : GridRest) :
    gridUntag (a ++ b) = gridUntag a ++ gridUntag b := by
  induction a with
  | nil =>
      have hnil : ([] : GridRest) ++ b = b := rfl
      rw [hnil]
      simp only [gridUntag]
      have hnil2 : ([] : PerfBody) ++ gridUntag b = gridUntag b := rfl
      rw [hnil2]
  | cons head tail ih =>
      rcases head with ⟨stmt, u⟩
      have hcons : ((stmt, u) :: tail) ++ b = (stmt, u) :: (tail ++ b) := rfl
      rw [hcons]
      simp only [gridUntag, ih]
      have hcons2 : (stmt :: gridUntag tail) ++ gridUntag b =
          stmt :: (gridUntag tail ++ gridUntag b) := rfl
      rw [hcons2]

theorem gridUntag_map_tag (body : PerfBody) (u : Bool) :
    gridUntag (body.map fun stmt => (stmt, u)) = body := by
  induction body with
  | nil => rfl
  | cons head tail ih =>
      have hcons : List.map (fun stmt => (stmt, u)) (head :: tail) =
          (head, u) :: List.map (fun stmt => (stmt, u)) tail := rfl
      rw [hcons]
      simp only [gridUntag, ih]

/-- Tagging a body with a uniformity flag, as its own recursion. -/
def gridTagRest : PerfBody → Bool → GridRest
  | [], _ => []
  | stmt :: tail, u => (stmt, u) :: gridTagRest tail u

theorem gridUntag_tagRest (b : PerfBody) (u : Bool) :
    gridUntag (gridTagRest b u) = b := by
  induction b with
  | nil => rfl
  | cons head tail ih =>
      simp only [gridTagRest, gridUntag, ih]

/-- The joint instructions: subgroup operations and the two barriers. Only
    these synchronise lanes; everything else is a single-lane step. -/
def isJointInstr : PerfCellInstruction → Bool
  | .subgroup _ _ _ _ _ _ => false
  | .fma _ _ _ _ _ => false
  | .asyncCopy _ _ _ _ _ => false
  | .asyncWait _ _ => false
  | .cluster .barrier _ _ _ => true
  | .cluster _ _ _ _ => false
  | .gridBarrier _ => true
  | .wgmma _ _ _ _ _ _ _ => false
  | .warpSplit _ _ _ _ => false

/-- One grid lane: its identity, its own frame, its tagged remainder and the
    shared body it runs. The residency of the grid is a property of the
    dispatch, never of a lane. -/
structure GridLane where
  id : KernelLaneId
  state : PerfState
  rest : GridRest

/-- The grid state: every lane with its remainder, and the shared memory of
    the global and group spaces. -/
structure GridState where
  lanes : List GridLane
  mem : Nat → Nat

def gridGetLane : List GridLane → Nat → Option GridLane
  | [], _ => none
  | lane :: _, 0 => some lane
  | _ :: rest, n + 1 => gridGetLane rest n

def gridSetLane : List GridLane → Nat → GridLane → List GridLane
  | [], _, _ => []
  | _ :: rest, 0, lane' => lane' :: rest
  | lane :: rest, n + 1, lane' => lane :: gridSetLane rest n lane'

/-- The uniformity of a lane is the flag of its head, `true` when done. -/
def laneUniformAux : GridRest → Bool
  | [] => true
  | (_, u) :: _ => u

def laneUniform (lane : GridLane) : Bool :=
  laneUniformAux lane.rest

/-- The barrier instruction at a lane head with a uniform prefix, if any.
    Only such a head waits; a divergent barrier head takes the refusal
    channel in one single step and never blocks. -/
def laneBarrierHead : PerfStmt × Bool → Option PerfCellInstruction
  | ((.op instr, true)) =>
      match instr with
      | .cluster .barrier _ _ _ => some instr
      | .gridBarrier _ => some instr
      | _ => none
  | _ => none

def laneBarrierAux : GridRest → Option PerfCellInstruction
  | [] => none
  | head :: _ => laneBarrierHead head

def laneBarrierInstr (lane : GridLane) : Option PerfCellInstruction :=
  laneBarrierAux lane.rest

theorem laneBarrierHead_joint (head : PerfStmt × Bool)
    (instr : PerfCellInstruction) :
    laneBarrierHead head = some instr → isJointInstr instr = true := by
  intro h
  rcases head with ⟨stmt, u⟩
  cases stmt with
  | branch c t e =>
      have hnone : laneBarrierHead ((.branch c t e, u)) = none := rfl
      rw [hnone] at h
      cases h
  | op opInstr =>
      cases u with
      | false =>
          have hnone : laneBarrierHead ((.op opInstr, false)) = none := rfl
          rw [hnone] at h
          cases h
      | true =>
          cases opInstr with
          | subgroup a b c d e f =>
              have hnone :
                  laneBarrierHead ((.op (.subgroup a b c d e f), true)) = none :=
                rfl
              rw [hnone] at h
              cases h
          | fma a b c d e =>
              have hnone :
                  laneBarrierHead ((.op (.fma a b c d e), true)) = none := rfl
              rw [hnone] at h
              cases h
          | asyncCopy k s d t hh =>
              have hnone :
                  laneBarrierHead ((.op (.asyncCopy k s d t hh), true)) = none :=
                rfl
              rw [hnone] at h
              cases h
          | asyncWait t hh =>
              have hnone :
                  laneBarrierHead ((.op (.asyncWait t hh), true)) = none := rfl
              rw [hnone] at h
              cases h
          | wgmma f a b c t o hh =>
              have hnone :
                  laneBarrierHead ((.op (.wgmma f a b c t o hh), true)) = none :=
                rfl
              rw [hnone] at h
              cases h
          | warpSplit p c s hh =>
              have hnone :
                  laneBarrierHead ((.op (.warpSplit p c s hh), true)) = none :=
                rfl
              rw [hnone] at h
              cases h
          | cluster op a b c =>
              cases op with
              | barrier =>
                  have hsome :
                      laneBarrierHead
                        ((.op (.cluster .barrier a b c), true)) =
                        some (.cluster .barrier a b c) := rfl
                  rw [hsome] at h
                  cases h
                  rfl
              | rank =>
                  have hnone :
                      laneBarrierHead
                        ((.op (.cluster .rank a b c), true)) = none := rfl
                  rw [hnone] at h
                  cases h
              | shared =>
                  have hnone :
                      laneBarrierHead
                        ((.op (.cluster .shared a b c), true)) = none := rfl
                  rw [hnone] at h
                  cases h
          | gridBarrier hh =>
              have hsome :
                  laneBarrierHead ((.op (.gridBarrier hh), true)) =
                  some (.gridBarrier hh) := rfl
              rw [hsome] at h
              cases h
              rfl

theorem laneBarrierInstr_joint (lane : GridLane) (instr : PerfCellInstruction) :
    laneBarrierInstr lane = some instr → isJointInstr instr = true := by
  intro h
  change laneBarrierAux lane.rest = some instr at h
  cases hrest : lane.rest with
  | nil =>
      rw [hrest] at h
      have hnone : laneBarrierAux ([] : GridRest) = none := rfl
      rw [hnone] at h
      cases h
  | cons head tail =>
      rw [hrest] at h
      have hcons : laneBarrierAux (head :: tail) = laneBarrierHead head := rfl
      rw [hcons] at h
      exact laneBarrierHead_joint head instr h

/-- A copy writes the value of its source cell, a matrix operation the value
    of its first tile: both are pure functions of the shared memory before
    the step. No other instruction writes shared memory. -/
def gridWriteValue (instr : PerfCellInstruction) (mem : Nat → Nat) : Nat :=
  match instr with
  | .asyncCopy _ src _ _ _ => mem src
  | .wgmma _ aTile _ _ _ _ _ => mem aTile
  | _ => 0

/-- Whether a head waits: exactly the uniform barrier heads. -/
def isWaitingHead (head : PerfStmt × Bool) : Bool :=
  (laneBarrierHead head).isSome

theorem isWaitingHead_barrier (lane : GridLane)
    (instr : PerfCellInstruction) :
    laneBarrierInstr lane = some instr →
    ∃ head tail, lane.rest = head :: tail ∧ isWaitingHead head = true := by
  intro h
  change laneBarrierAux lane.rest = some instr at h
  cases hrest : lane.rest with
  | nil =>
      rw [hrest] at h
      have hnone : laneBarrierAux ([] : GridRest) = none := rfl
      rw [hnone] at h
      cases h
  | cons head tail =>
      rw [hrest] at h
      have hcons : laneBarrierAux (head :: tail) = laneBarrierHead head := rfl
      rw [hcons] at h
      refine ⟨head, tail, rfl, ?_⟩
      show ((laneBarrierHead head).isSome) = true
      cases hhead : laneBarrierHead head with
      | none =>
          rw [hhead] at h
          cases h
      | some _ => rfl

/-- One single step of a lane: a non-joint operation head runs through the
    shared executor and records its reads and its issue as scoped events; a
    branch head resolves through the shared condition and tags its side. A
    uniform barrier head is not single-runnable: it waits for its group. -/
def gridSingleStepAux (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (id : KernelLaneId) (state : PerfState) :
    GridRest → (Nat → Nat) →
    Option (PerfState × GridRest × Option PerfStep × List KernelMemEvent ×
      (Nat → Nat))
  | [], _ => none
  | ((.op instr, u) :: tail), mem =>
      if isWaitingHead ((.op instr, u)) then none
      else
        let res := perfExecOp dispatch state instr u
        let reads := (perfOpReads instr).map fun buf =>
          readEv id (spaceScope (spaceOf buf)) buf (mem buf)
        let writes : List KernelMemEvent :=
          match perfOpIssue instr with
          | some (_, dst) =>
              [writeEv id (spaceScope (spaceOf dst)) dst
                (gridWriteValue instr mem)]
          | none => []
        let mem' : Nat → Nat :=
          match perfOpIssue instr with
          | some (_, dst) => Function.update mem dst (gridWriteValue instr mem)
          | none => mem
        some (res.1, tail, some ⟨instr, u, state, res.2⟩, reads ++ writes, mem')
  | ((.branch cond thenB elseB, u) :: tail), mem =>
      let side := if perfCondHolds cond state then thenB else elseB
      let flagged := side.map fun stmt => (stmt, (u && cond.uniform))
      some (state, flagged ++ tail, none, [], mem)

def gridSingleStep (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat) :
    Option (GridLane × Option PerfStep × List KernelMemEvent × (Nat → Nat)) :=
  match gridSingleStepAux dispatch spaceOf lane.id lane.state lane.rest mem with
  | none => none
  | some (state', rest', ostep, evs, mem') =>
      some ({ lane with state := state', rest := rest' }, ostep, evs, mem')

theorem gridSingleStepAux_restOp (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (id : KernelLaneId) (state : PerfState)
    (instr : PerfCellInstruction) (u : Bool) (tail : GridRest)
    (mem : Nat → Nat) :
    isWaitingHead ((.op instr, u)) = false →
    gridSingleStepAux dispatch spaceOf id state
      (((.op instr, u)) :: tail) mem =
      some ((perfExecOp dispatch state instr u).1, tail,
        some ⟨instr, u, state, (perfExecOp dispatch state instr u).2⟩,
        ((perfOpReads instr).map fun buf =>
          readEv id (spaceScope (spaceOf buf)) buf (mem buf)) ++
          (match perfOpIssue instr with
          | some (_, dst) =>
              [writeEv id (spaceScope (spaceOf dst)) dst
                (gridWriteValue instr mem)]
          | none => []),
        (match perfOpIssue instr with
        | some (_, dst) => Function.update mem dst (gridWriteValue instr mem)
        | none => mem)) := by
  intro hwait
  have hneg : ¬ isWaitingHead ((.op instr, u)) = true := by
    rw [hwait]
    decide
  simp only [gridSingleStepAux]
  rw [if_neg hneg]

theorem gridSingleStepAux_restBranch (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (id : KernelLaneId) (state : PerfState)
    (cond : BranchCondition) (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest) (mem : Nat → Nat) (hside : perfCondHolds cond state = true) :
    gridSingleStepAux dispatch spaceOf id state
      (((.branch cond thenB elseB, u)) :: tail) mem =
      some (state, (thenB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail,
        none, [], mem) := by
  simp only [gridSingleStepAux]
  rw [if_pos hside]

theorem gridSingleStepAux_restBranchFalse (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (id : KernelLaneId) (state : PerfState)
    (cond : BranchCondition) (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest) (mem : Nat → Nat)
    (hside : perfCondHolds cond state = false) :
    gridSingleStepAux dispatch spaceOf id state
      (((.branch cond thenB elseB, u)) :: tail) mem =
      some (state, (elseB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail,
        none, [], mem) := by
  have hneg : ¬ perfCondHolds cond state = true := by
    rw [hside]
    decide
  simp only [gridSingleStepAux]
  rw [if_neg hneg]

theorem gridSingleStep_ofAux (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (state' : PerfState) (rest' : GridRest) (ostep : Option PerfStep)
    (evs : List KernelMemEvent) (mem' : Nat → Nat) :
    gridSingleStepAux dispatch spaceOf lane.id lane.state lane.rest mem =
      some (state', rest', ostep, evs, mem') →
    gridSingleStep dispatch spaceOf lane mem =
      some ({ lane with state := state', rest := rest' }, ostep, evs, mem') := by
  intro haux
  show (match gridSingleStepAux dispatch spaceOf lane.id lane.state lane.rest
      mem with
    | none => (none : Option (GridLane × Option PerfStep ×
        List KernelMemEvent × (Nat → Nat)))
    | some (s', r', o', e', m') =>
        some ({ lane with state := s', rest := r' }, o', e', m')) = _
  rw [haux]

theorem gridSingleStep_restOp (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (instr : PerfCellInstruction) (u : Bool) (tail : GridRest) :
    lane.rest = ((.op instr, u) :: tail) →
    isWaitingHead ((.op instr, u)) = false →
    ∃ (state' : PerfState) (step : PerfStep) (evs : List KernelMemEvent)
      (mem' : Nat → Nat),
      gridSingleStep dispatch spaceOf lane mem =
        some ({ lane with state := state', rest := tail }, some step, evs,
          mem') := by
  intro hrest hwait
  have haux := gridSingleStepAux_restOp dispatch spaceOf lane.id lane.state
    instr u tail mem hwait
  rw [← hrest] at haux
  exact ⟨_, _, _, _,
    gridSingleStep_ofAux dispatch spaceOf lane mem _ _ _ _ _ haux⟩

theorem gridSingleStep_restBranch (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (cond : BranchCondition) (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest) (hside : perfCondHolds cond lane.state = true) :
    lane.rest = ((.branch cond thenB elseB, u) :: tail) →
    gridSingleStep dispatch spaceOf lane mem =
      some ({ lane with
        rest := (thenB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail },
        none, [], mem) := by
  intro hrest
  have haux := gridSingleStepAux_restBranch dispatch spaceOf lane.id lane.state
    cond thenB elseB u tail mem hside
  rw [← hrest] at haux
  exact gridSingleStep_ofAux dispatch spaceOf lane mem _ _ _ _ _ haux

theorem gridSingleStep_restBranchFalse (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat)
    (cond : BranchCondition) (thenB elseB : PerfBody) (u : Bool)
    (tail : GridRest) (hside : perfCondHolds cond lane.state = false) :
    lane.rest = ((.branch cond thenB elseB, u) :: tail) →
    gridSingleStep dispatch spaceOf lane mem =
      some ({ lane with
        rest := (elseB.map fun stmt => (stmt, (u && cond.uniform))) ++ tail },
        none, [], mem) := by
  intro hrest
  have haux := gridSingleStepAux_restBranchFalse dispatch spaceOf lane.id
    lane.state cond thenB elseB u tail mem hside
  rw [← hrest] at haux
  exact gridSingleStep_ofAux dispatch spaceOf lane mem _ _ _ _ _ haux
end Gabbro.Core.Ast.LowLevel.AccelRuns
