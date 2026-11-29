module

public import Core.Ast.LowLevel.Accel.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Accel

open Gabbro.Core.Speicher

/-- The control path to a synchronising operation is uniform when none of its
    branch conditions reads the lane index. This is the single decision rule
    shared by barriers and subgroup participation. -/
def UniformPath : List BranchCondition → Prop
  | [] => True
  | condition :: rest => condition.uniform = true ∧ UniformPath rest

def uniformPathDecide : List BranchCondition → Bool
  | [] => true
  | condition :: rest => condition.uniform && uniformPathDecide rest

theorem uniformPathDecide_spec : ∀ path, uniformPathDecide path = true ↔ UniformPath path
  | [] => by simp only [uniformPathDecide, UniformPath]
  | condition :: rest => by
      change (condition.uniform && uniformPathDecide rest) = true ↔
        condition.uniform = true ∧ UniformPath rest
      simp only [Bool.and_eq_true, uniformPathDecide_spec rest]

/-- A lane-dependent condition makes the whole path non-uniform. -/
theorem uniformPathDecide_false_of_member : ∀ {path : List BranchCondition},
    (∃ condition ∈ path, condition.uniform = false) → uniformPathDecide path = false
  | [] => by
      intro h
      rcases h with ⟨condition, hmem, _⟩
      simp only [List.not_mem_nil] at hmem
  | condition :: rest => by
      intro h
      rcases h with ⟨c, hmem, hc⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp only [uniformPathDecide, hc, Bool.false_and]
      · have hrest : uniformPathDecide rest = false :=
          uniformPathDecide_false_of_member ⟨c, hmem, hc⟩
        cases hcond : condition.uniform with
        | false => simp only [uniformPathDecide, hcond, Bool.false_and]
        | true => simp only [uniformPathDecide, hcond, Bool.true_and, hrest]

/-- The lanes of a group are held as an explicit, distinct list; a subgroup is
    the same list under the group's wave count. -/
structure GroupShape where
  lanes : List Nat
  subgroups : Nat
  deriving DecidableEq, Repr

def GroupShape.wellFormed (group : GroupShape) : Prop :=
  group.lanes.Nodup ∧ group.lanes ≠ [] ∧ 0 < group.subgroups

/-- The counter/event structure of a barrier: `arrived` lanes of the current
    generation, the generation number and the number of completed barriers. -/
structure BarrierState where
  arrived : Nat
  generation : Nat
  events : Nat
  deriving DecidableEq, Repr

inductive BarrierOutcome where
  | waiting (state : BarrierState)
  | released (state : BarrierState)
  | refused
  deriving DecidableEq, Repr

/-- A barrier step either counts one more arrival, releases the whole group at
    the last arrival, or takes the refusal channel. It never halts. -/
def barrierStep (group : GroupShape) (path : List BranchCondition) (state : BarrierState) :
    BarrierOutcome :=
  if uniformPathDecide path = true ∧ group.lanes ≠ [] then
    if state.arrived + 1 < group.lanes.length then
      .waiting { state with arrived := state.arrived + 1 }
    else
      .released ⟨0, state.generation + 1, state.events + 1⟩
  else .refused

/-- Lane values are read into a list once; every subgroup result is then a pure
    function of that list. -/
def laneValues (values : Nat → Nat) : List Nat → List Nat
  | [] => []
  | lane :: rest => values lane :: laneValues values rest

def sumValues : List Nat → Nat
  | [] => 0
  | value :: rest => value + sumValues rest

def ballotFrom : List Bool → Nat
  | [] => 0
  | flag :: rest => ballotFrom rest * 2 + if flag then 1 else 0

def valueAtLane : List Nat → (Nat → Nat) → Nat → Option Nat
  | [], _, _ => none
  | lane :: rest, values, source =>
      if lane = source then some (values lane) else valueAtLane rest values source

def subgroupShuffleResult (values : Nat → Nat) (lanes : List Nat) (source : Nat) : Option Nat :=
  valueAtLane lanes values source

def subgroupReduceAddResult (values : Nat → Nat) (lanes : List Nat) : Nat :=
  sumValues (laneValues values lanes)

def subgroupBallotResult (predicate : Nat → Bool) (values : Nat → Nat) (lanes : List Nat) : Nat :=
  ballotFrom (lanes.map fun lane => predicate (values lane))

inductive SubgroupOutcome where
  | value (result : Nat)
  | refused
  deriving DecidableEq, Repr

/-- Subgroup operations are pure value functions. Non-uniform participation
    takes the refusal channel, so a subgroup can never split at an operation. -/
def subgroupShuffle (group : GroupShape) (path : List BranchCondition) (values : Nat → Nat)
    (source : Nat) : SubgroupOutcome :=
  if uniformPathDecide path = true ∧ group.lanes ≠ [] then
    match subgroupShuffleResult values group.lanes source with
    | some result => .value result
    | none => .refused
  else .refused

def subgroupReduceAdd (group : GroupShape) (path : List BranchCondition) (values : Nat → Nat) :
    SubgroupOutcome :=
  if uniformPathDecide path = true ∧ group.lanes ≠ [] then
    .value (subgroupReduceAddResult values group.lanes)
  else .refused

def subgroupBallot (group : GroupShape) (path : List BranchCondition) (predicate : Nat → Bool)
    (values : Nat → Nat) : SubgroupOutcome :=
  if uniformPathDecide path = true ∧ group.lanes ≠ [] then
    .value (subgroupBallotResult predicate values group.lanes)
  else .refused

/-- L19.7: an execution graph together with the scope of every event. The graph
    itself is the unmodified RC11 graph of `Core.Speicher`; scopes are the row
    extension laid over it. -/
structure ScopedGraph (E Ort Wert : Type) where
  base : Graph E Ort Wert
  scope : E → SyncScope

/-- The identity embedding forgets the scope layer. Every RC11 relation of the
    projection is the relation of the base graph. -/
def ScopedGraph.project (S : ScopedGraph E Ort Wert) : Graph E Ort Wert := S.base

def ScopedGraph.embedding (S : ScopedGraph E Ort Wert) :
    Graph.Einbettung S.project S.base id where
  inj := fun _ _ h => h
  lab := fun _ => rfl
  po := fun _ _ => Iff.rfl
  rf := fun _ _ => Iff.rfl
  mo := fun _ _ => Iff.rfl

/-- Synchronises-with only inside the scope of both actors: the access scope
    must contain the meet of the two event scopes. -/
def ScopedGraph.scopedSw (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E) : Prop :=
  S.project.sw a b ∧ scopeLe (commonScope (S.scope a) (S.scope b)) access

def ScopedGraph.hbStep (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E) : Prop :=
  S.project.po a b ∨ S.scopedSw access a b

def ScopedGraph.hb (S : ScopedGraph E Ort Wert) (access : SyncScope) : E → E → Prop :=
  Relation.TransGen (S.hbStep access)

/-- Two events conflict when they access the same location and at least one
    writes. -/
def ScopedGraph.conflict (S : ScopedGraph E Ort Wert) (a b : E) : Prop :=
  a ≠ b ∧ S.project.ort a = S.project.ort b ∧
    ((S.project.schreibt a ∧ (S.project.liest b ∨ S.project.schreibt b)) ∨
      (S.project.schreibt b ∧ S.project.liest a))

/-- An access is atomic for a scope only when its mode is atomic and the scope
    of the access contains the scope of the event. A too-narrow scope makes the
    access non-atomic for race purposes. -/
def ScopedGraph.atomicFor (S : ScopedGraph E Ort Wert) (access : SyncScope) (a : E) : Prop :=
  (S.project.modus a).atomar ∧ scopeLe (S.scope a) access

/-- Race freedom under the scoped model: every conflict is ordered by scoped
    happens-before, or both sides are atomic for that scope. -/
def ScopedGraph.raceFreeFor (S : ScopedGraph E Ort Wert) (access : SyncScope) : Prop :=
  ∀ a b, S.conflict a b →
    S.hb access a b ∨ S.hb access b a ∨ (S.atomicFor access a ∧ S.atomicFor access b)

end Gabbro.Core.Ast.LowLevel.Accel
