module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridJoints

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- One step of the grid: any runnable lane takes its next remainder step, or
    a whole group passes a cluster barrier together, or the device passes a
    grid barrier together. Every memory access is a scoped event; barrier
    participation is a marker event per lane. -/
inductive GridStepLabel where
  | single (idx : Nat) (step : PerfStep)
  | branchStep (idx : Nat)
  | groupBarrier (group : Nat)
  | gridBarrier

inductive GridStep (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) :
    GridState → GridState → GridStepLabel → List KernelMemEvent → Prop where
  | single {g : GridState} {i : Nat} {lane lane' : GridLane}
      {step : PerfStep} {evs : List KernelMemEvent} {mem' : Nat → Nat} :
      gridGetLane g.lanes i = some lane →
      gridSingleStep dispatch spaceOf lane g.mem =
        some (lane', some step, evs, mem') →
      GridStep dispatch spaceOf g
        ⟨gridSetLane g.lanes i lane', mem'⟩ (.single i step) evs
  | branch {g : GridState} {i : Nat} {lane lane' : GridLane}
      {mem' : Nat → Nat} :
      gridGetLane g.lanes i = some lane →
      gridSingleStep dispatch spaceOf lane g.mem =
        some (lane', none, [], mem') →
      GridStep dispatch spaceOf g
        ⟨gridSetLane g.lanes i lane', mem'⟩ (.branchStep i) []
  | groupBarrier {g : GridState} {grp : Nat} {lanes' : List GridLane} :
      (∃ lane ∈ g.lanes, lane.id.group = grp ∧ lane.rest ≠ [] ∧
        ∃ instr, laneBarrierInstr lane = some instr ∧
          isClusterBarrier instr = true) →
      (∀ lane ∈ g.lanes, lane.id.group = grp →
        lane.rest = [] ∨
          (∃ instr, laneBarrierInstr lane = some instr ∧
            isClusterBarrier instr = true)) →
      lanes' = g.lanes.map (gridGroupAdvance dispatch grp) →
      GridStep dispatch spaceOf g ⟨lanes', g.mem⟩ (.groupBarrier grp)
        (groupBarrierEvents g.lanes grp)
  | gridBarrier {g : GridState} {lanes' : List GridLane} :
      (∃ lane ∈ g.lanes, lane.rest ≠ [] ∧
        ∃ instr, laneBarrierInstr lane = some instr ∧
          isGridBarrier instr = true) →
      (∀ lane ∈ g.lanes,
        lane.rest = [] ∨
          (∃ instr, laneBarrierInstr lane = some instr ∧
            isGridBarrier instr = true)) →
      lanes' = g.lanes.map (gridDeviceAdvance dispatch) →
      GridStep dispatch spaceOf g ⟨lanes', g.mem⟩ .gridBarrier
        (deviceBarrierEvents g.lanes)

/-- A grid run: the reflexive-transitive closure of grid steps. -/
inductive GridRun (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) :
    GridState → GridState → List (GridStepLabel × List KernelMemEvent) → Prop where
  | done (g : GridState) : GridRun dispatch spaceOf g g []
  | step {g mid fin : GridState} {lbl : GridStepLabel}
      {evs : List KernelMemEvent} {rest : List (GridStepLabel × List KernelMemEvent)} :
      GridStep dispatch spaceOf g mid lbl evs →
      GridRun dispatch spaceOf mid fin rest →
      GridRun dispatch spaceOf g fin ((lbl, evs) :: rest)

theorem gridRun_trans {dispatch : AccelDispatchState}
    {spaceOf : Nat → AccelMemClass} {a b c : GridState}
    {r₁ r₂ : List (GridStepLabel × List KernelMemEvent)} :
    GridRun dispatch spaceOf a b r₁ → GridRun dispatch spaceOf b c r₂ →
    GridRun dispatch spaceOf a c (r₁ ++ r₂) := by
  intro h₁ h₂
  induction h₁ with
  | done _ =>
      have hnil : ([] : List (GridStepLabel × List KernelMemEvent)) ++ r₂ = r₂ :=
        rfl
      rw [hnil]
      exact h₂
  | step hstep _ ih =>
      have hcons : ∀ (lbl : GridStepLabel) (evs : List KernelMemEvent)
          (rest : List (GridStepLabel × List KernelMemEvent)),
          ((lbl, evs) :: rest) ++ r₂ = (lbl, evs) :: (rest ++ r₂) := by
        intro lbl evs rest
        rfl
      rw [hcons]
      exact .step hstep (ih h₂)

/-- The events of a run in order. -/
def gridRunEvents : List (GridStepLabel × List KernelMemEvent) →
    List KernelMemEvent
  | [] => []
  | (_, evs) :: rest => evs ++ gridRunEvents rest

theorem gridRunEvents_cons (lbl : GridStepLabel) (evs : List KernelMemEvent)
    (rest : List (GridStepLabel × List KernelMemEvent)) :
    gridRunEvents ((lbl, evs) :: rest) = evs ++ gridRunEvents rest := by
  rfl

/-- The cost of a tagged rest: the shared body cost of its untagged
    projection. Branch steps strictly decrease it. -/
def gridRestSize (rest : GridRest) : Nat :=
  perfBodySize (gridUntag rest)

def gridRestSum : List GridLane → Nat
  | [] => 0
  | lane :: tail => gridRestSize lane.rest + gridRestSum tail

/-- The size of a grid state: the remainder costs of all lanes. Every grid
    step strictly decreases it. -/
def gridMeasure (g : GridState) : Nat :=
  gridRestSum g.lanes

theorem perfBodySize_append (a b : PerfBody) :
    perfBodySize (a ++ b) = perfBodySize a + perfBodySize b := by
  induction a with
  | nil =>
      have hnil : ([] : PerfBody) ++ b = b := rfl
      rw [hnil]
      simp only [perfBodySize]
      omega
  | cons head tail ih =>
      have hcons : (head :: tail) ++ b = head :: (tail ++ b) := rfl
      rw [hcons]
      cases head with
      | op instr =>
          simp only [perfBodySize, ih]
          omega
      | branch cond thenB elseB =>
          simp only [perfBodySize, ih]
          omega

end Gabbro.Core.Ast.LowLevel.AccelRuns
