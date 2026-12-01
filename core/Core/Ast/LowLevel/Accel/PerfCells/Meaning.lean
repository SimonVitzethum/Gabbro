module

public import Core.Ast.LowLevel.Accel.PerfCells.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- The exact operation of a reduction operator over two lane values. Every
    case is total and exact; there is no fast-math variant that could reorder,
    drop or fuse the operation. -/
def arithApply : PerfReduceOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .min, a, b => Nat.min a b
  | .max, a, b => Nat.max a b
  | .and, a, b => Nat.land a b
  | .or, a, b => Nat.lor a b
  | .xor, a, b => Nat.xor a b

/-- A reduction folds the lane values in lane order with the head as the
    start. The order is fixed by the lane list, so the result is
    deterministic. -/
def reduceResult (op : PerfReduceOp) (values : Nat → Nat) (lanes : List Nat) : Nat :=
  match laneValues values lanes with
  | [] => 0
  | first :: rest => rest.foldl (arithApply op) first

def scanGo (op : PerfReduceOp) (acc : Nat) : List Nat → List Nat
  | [] => []
  | value :: rest =>
      let current := arithApply op acc value
      current :: scanGo op current rest

/-- A scan lists every prefix in lane order, starting with the first lane. -/
def scanResult (op : PerfReduceOp) (values : Nat → Nat) (lanes : List Nat) : List Nat :=
  match laneValues values lanes with
  | [] => []
  | first :: rest => first :: scanGo op first rest

/-- The predicate of a ballot or vote reads one flag per lane; a nonzero flag
    means the lane participates. -/
def flagAt (flags : Nat → Nat) (lane : Nat) : Bool :=
  decide (flags lane ≠ 0)

def ballotResult (flags : Nat → Nat) (lanes : List Nat) : Nat :=
  ballotFrom (lanes.map fun lane => flagAt flags lane)

def voteAllResult (flags : Nat → Nat) (lanes : List Nat) : Bool :=
  (lanes.map fun lane => flagAt flags lane).all id

def voteAnyResult (flags : Nat → Nat) (lanes : List Nat) : Bool :=
  (lanes.map fun lane => flagAt flags lane).any id

/-- The match mask holds the lanes whose value equals the reference lane. -/
def matchResult (values : Nat → Nat) (lanes : List Nat) (refLane : Nat) : Nat :=
  ballotFrom (lanes.map fun lane => values lane == values refLane)

def broadcastResult (values : Nat → Nat) (lanes : List Nat) (source : Nat) : Option Nat :=
  valueAtLane lanes values source

/-- Observable outcome of one performance-cell interaction. Every refusal
    takes an explicit else channel; waiting for a device answer stays pending
    without halting. -/
inductive PerfCellResult where
  | values (result : List Nat)
  | issued (token dst : Nat)
  | waited (token dst : Nat)
  | pending
  | stepped
  | elseCell (handler : Nat)
  deriving DecidableEq

def PerfCellResult.channel : PerfCellResult → Option Nat
  | .elseCell handler => some handler
  | _ => none

def PerfCellResult.halts : PerfCellResult → Bool
  | _ => false

/-- The machine instructions of the eight performance-cell forms. Operands are
    resolved slot and token indices; the handler names the refusal channel. -/
inductive PerfCellInstruction where
  | subgroup (op : PerfSubgroupOp) (x pred lane out handler : Nat)
  | fma (a b c out handler : Nat)
  | asyncCopy (kind : PerfCopyKind) (src dst token handler : Nat)
  | asyncWait (token handler : Nat)
  | cluster (op : PerfClusterOp) (buf out handler : Nat)
  | gridBarrier (handler : Nat)
  | wgmma (format : MmaFormat) (aTile bDesc acc token out handler : Nat)
  | warpSplit (producers consumers stages handler : Nat)
  deriving DecidableEq

/-- The group-wide value of one subgroup operation. Every case is a pure
    function of the lane values and flags; broadcast and shuffle read the
    source lane and fail on a lane outside the group. -/
def subgroupValue (op : PerfSubgroupOp) (s : PerfState) (x pred laneSlot : Nat) :
    Option (List Nat) :=
  let values := s.laneVals x
  let flags := s.laneVals pred
  let lane := s.scalars laneSlot
  match op with
  | .reduce rop => some [reduceResult rop values s.group.lanes]
  | .scan rop => some (scanResult rop values s.group.lanes)
  | .ballot => some [ballotResult flags s.group.lanes]
  | .all => some [if voteAllResult flags s.group.lanes then 1 else 0]
  | .any => some [if voteAnyResult flags s.group.lanes then 1 else 0]
  | .matchValues => some [matchResult values s.group.lanes lane]
  | .broadcast =>
      match broadcastResult values s.group.lanes lane with
      | some result => some [result]
      | none => none
  | .shuffle =>
      match broadcastResult values s.group.lanes lane with
      | some result => some [result]
      | none => none

/-- A subgroup operation on a convergent path with a nonempty group yields its
    pure value; anything else takes the refusal channel, so a subgroup can
    never split at an operation. A read of a slot with outstanding asynchronous
    work is refused: no lane reads a buffer of an asynchronous copy before the
    wait of its token. -/
def evaluateSubgroup (s : PerfState) (path : List BranchCondition)
    (op : PerfSubgroupOp) (x pred lane handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if subgroupPathAdmissible path = true ∧ s.group.lanes ≠ [] ∧
      s.pending.contains x = false ∧ s.pending.contains pred = false then
    match subgroupValue op s x pred lane with
    | some result => some (s, .values result)
    | none => some (s, .elseCell handler)
  else some (s, .elseCell handler)

/-- The explicit fused multiply-add over scalar slots. It is the only fused
    operation of the model and is evaluated only where written. A read of a
    slot with outstanding asynchronous work takes the refusal channel. -/
def fmaResult (a b c : Nat) : Nat := a * b + c

def evaluateFma (s : PerfState) (a b c handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if s.pending.contains a = false ∧ s.pending.contains b = false ∧
      s.pending.contains c = false then
    some (s, .values [fmaResult (s.scalars a) (s.scalars b) (s.scalars c)])
  else some (s, .elseCell handler)

/-- Issuing a copy guards its destination with a fresh incomplete token. -/
def evaluateCopy (s : PerfState) (src dst token handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if copyAdmissible s src dst token = false then
    some (s, .elseCell handler)
  else
    some ({ s with
      pc := s.pc + 1
      pending := dst :: s.pending
      tokens := (token, false) :: s.tokens
      tokenDest := (token, dst) :: s.tokenDest
      nextToken := s.nextToken + 1 }, .issued token dst)

/-- The device answer completes one issued token. -/
def tokenArrive (s : PerfState) (token : Nat) : PerfState :=
  { s with tokens := s.tokens.map fun p => if p.1 == token then (p.1, true) else p }

/-- Waiting releases the guarded destination once the device answered; before
    that the queue stays pending. An unissued token takes the else channel. -/
def evaluateWait (s : PerfState) (token handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  match s.tokenDest.find? (fun p => p.1 == token) with
  | none => some (s, .elseCell handler)
  | some (_, dst) =>
      match s.tokens.find? (fun p => p.1 == token) with
      | none => some (s, .elseCell handler)
      | some (_, done) =>
          if done = true then
            some ({ s with
              pc := s.pc + 1
              pending := s.pending.filter (fun b => b != dst)
              tokenDest := s.tokenDest.filter (fun p => p.1 != token) },
              .waited token dst)
          else some (s, .pending)

/-- The cluster barrier advances on a convergent path; the rank query answers
    a rank below the cluster size; a shared buffer resolves its held buffer
    for a rank in range. -/
def evaluateClusterBarrier (s : PerfState) (path : List BranchCondition)
    (handler : Nat) : Option (PerfState × PerfCellResult) :=
  if clusterBarrierAdmissible path = true then
    some ({ s with pc := s.pc + 1 }, .stepped)
  else some (s, .elseCell handler)

def evaluateClusterRank (s : PerfState) (rank handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if clusterRankAdmissible s rank = true then some (s, .values [rank])
  else some (s, .elseCell handler)

def evaluateClusterShared (s : PerfState) (buf rank handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if clusterSharedAdmissible s buf rank = true then some (s, .values [buf])
  else some (s, .elseCell handler)

/-- The grid-wide barrier advances only when the dispatch runs the kernel
    cooperatively with every group resident; otherwise the else channel is
    taken and no lane hangs. Residency is a property of the dispatch. -/
def evaluateGridBarrier (dispatch : AccelDispatchState) (s : PerfState) (handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if gridBarrierAdmissible dispatch s.groupCount = true then some ({ s with pc := s.pc + 1 }, .stepped)
  else some (s, .elseCell handler)

/-- Issuing a matrix operation guards its accumulator tile with a fresh
    incomplete token, like a copy guards its destination. -/
def evaluateWgmma (s : PerfState) (format : MmaFormat)
    (aTile bDesc acc token handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if wgmmaAdmissible s format aTile bDesc acc token = false then
    some (s, .elseCell handler)
  else
    some ({ s with
      pc := s.pc + 1
      pending := acc :: s.pending
      tokens := (token, false) :: s.tokens
      tokenDest := (token, acc) :: s.tokenDest
      nextToken := s.nextToken + 1 }, .issued token acc)

/-- A hang-free pipe is recorded and steps; anything else takes the refusal
    channel instead of hanging. -/
def evaluatePipe (s : PerfState) (producers consumers stages handler : Nat) :
    Option (PerfState × PerfCellResult) :=
  if pipeAdmissible s producers consumers stages = false then
    some (s, .elseCell handler)
  else
    some ({ s with
      pc := s.pc + 1
      pipes := (producers, consumers, stages) :: s.pipes }, .stepped)

def PerfCellInstruction.evaluate (op : PerfCellInstruction) (dispatch : AccelDispatchState)
    (s : PerfState) (path : List BranchCondition) : Option (PerfState × PerfCellResult) :=
  match op with
  | .subgroup o x pred lane _ handler => evaluateSubgroup s path o x pred lane handler
  | .fma a b c _ handler => evaluateFma s a b c handler
  | .asyncCopy _ src dst token handler => evaluateCopy s src dst token handler
  | .asyncWait token handler => evaluateWait s token handler
  | .cluster .barrier _ _ handler => evaluateClusterBarrier s path handler
  | .cluster .rank buf _ handler => evaluateClusterRank s (s.scalars buf) handler
  | .cluster .shared buf out handler =>
      evaluateClusterShared s buf (s.scalars out) handler
  | .gridBarrier handler => evaluateGridBarrier dispatch s handler
  | .wgmma format aTile bDesc acc token _ handler =>
      evaluateWgmma s format aTile bDesc acc token handler
  | .warpSplit producers consumers stages handler =>
      evaluatePipe s producers consumers stages handler

/-- The arrival scope binds value slots, token slots and refusal handlers. -/
structure PerfCellScope where
  slots : List Identifier := []
  tokens : List Identifier := []
  handlers : List Identifier := []

def PerfCellScope.slot (scope : PerfCellScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.slots.map Subtype.val)

def PerfCellScope.token (scope : PerfCellScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.tokens.map Subtype.val)

def PerfCellScope.handler (scope : PerfCellScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaboratePerfCell (scope : PerfCellScope) :
    PerfCellTree form → Option PerfCellInstruction
  | .subgroup op x pred lane out elseHandler => do
      let x' ← scope.slot x
      let pred' ← scope.slot pred
      let lane' ← scope.slot lane
      let out' ← scope.slot out
      let h ← scope.handler elseHandler
      some (.subgroup op x' pred' lane' out' h)
  | .fma a b c out elseHandler => do
      let a' ← scope.slot a
      let b' ← scope.slot b
      let c' ← scope.slot c
      let out' ← scope.slot out
      let h ← scope.handler elseHandler
      some (.fma a' b' c' out' h)
  | .asyncCopy kind src dst token elseHandler => do
      let src' ← scope.slot src
      let dst' ← scope.slot dst
      let token' ← scope.token token
      let h ← scope.handler elseHandler
      some (.asyncCopy kind src' dst' token' h)
  | .asyncWait token elseHandler => do
      let token' ← scope.token token
      let h ← scope.handler elseHandler
      some (.asyncWait token' h)
  | .cluster op buf out elseHandler => do
      let buf' ← scope.slot buf
      let out' ← scope.slot out
      let h ← scope.handler elseHandler
      some (.cluster op buf' out' h)
  | .gridBarrier elseHandler => do
      let h ← scope.handler elseHandler
      some (.gridBarrier h)
  | .wgmma format aTile bDesc acc token out elseHandler => do
      let aTile' ← scope.slot aTile
      let bDesc' ← scope.slot bDesc
      let acc' ← scope.slot acc
      let token' ← scope.token token
      let out' ← scope.slot out
      let h ← scope.handler elseHandler
      some (.wgmma format aTile' bDesc' acc' token' out' h)
  | .warpSplit producers consumers stages elseHandler => do
      let h ← scope.handler elseHandler
      some (.warpSplit producers consumers stages h)

def PerfCellElaborationResult (tree : PerfCellTree form)
    (scope : PerfCellScope) (op : PerfCellInstruction) : Prop :=
  match tree with
  | .subgroup o x pred lane out elseHandler =>
      ∃ x' pred' lane' out' h, scope.slot x = some x' ∧
        scope.slot pred = some pred' ∧ scope.slot lane = some lane' ∧
        scope.slot out = some out' ∧ scope.handler elseHandler = some h ∧
        op = .subgroup o x' pred' lane' out' h
  | .fma a b c out elseHandler =>
      ∃ a' b' c' out' h, scope.slot a = some a' ∧ scope.slot b = some b' ∧
        scope.slot c = some c' ∧ scope.slot out = some out' ∧
        scope.handler elseHandler = some h ∧ op = .fma a' b' c' out' h
  | .asyncCopy kind src dst token elseHandler =>
      ∃ src' dst' token' h, scope.slot src = some src' ∧
        scope.slot dst = some dst' ∧ scope.token token = some token' ∧
        scope.handler elseHandler = some h ∧
        op = .asyncCopy kind src' dst' token' h
  | .asyncWait token elseHandler =>
      ∃ token' h, scope.token token = some token' ∧
        scope.handler elseHandler = some h ∧ op = .asyncWait token' h
  | .cluster o buf out elseHandler =>
      ∃ buf' out' h, scope.slot buf = some buf' ∧
        scope.slot out = some out' ∧ scope.handler elseHandler = some h ∧
        op = .cluster o buf' out' h
  | .gridBarrier elseHandler =>
      ∃ h, scope.handler elseHandler = some h ∧ op = .gridBarrier h
  | .wgmma format aTile bDesc acc token out elseHandler =>
      ∃ aTile' bDesc' acc' token' out' h, scope.slot aTile = some aTile' ∧
        scope.slot bDesc = some bDesc' ∧ scope.slot acc = some acc' ∧
        scope.token token = some token' ∧ scope.slot out = some out' ∧
        scope.handler elseHandler = some h ∧
        op = .wgmma format aTile' bDesc' acc' token' out' h
  | .warpSplit producers consumers stages elseHandler =>
      ∃ h, scope.handler elseHandler = some h ∧
        op = .warpSplit producers consumers stages h

end Gabbro.Core.Ast.LowLevel.PerfCells
