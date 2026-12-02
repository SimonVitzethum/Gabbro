module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridSize

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Setting a lane keeps the lane count. -/
theorem gridSetLane_length (lanes : List GridLane) (i : Nat)
    (x : GridLane) :
    (gridSetLane lanes i x).length = lanes.length := by
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero => simp only [gridSetLane, List.length]
      | succ n => simp only [gridSetLane, List.length]
  | cons head tail ih =>
      cases i with
      | zero => simp only [gridSetLane, List.length]
      | succ n => simp only [gridSetLane, List.length, ih]

/-- A lane found by index lies inside the bounds. -/
theorem gridGetLane_some_length (lanes : List GridLane) (i : Nat)
    (lane : GridLane) :
    gridGetLane lanes i = some lane → i < lanes.length := by
  intro h
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero =>
          simp only [gridGetLane] at h
          cases h
      | succ n =>
          simp only [gridGetLane] at h
          cases h
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [List.length]
          omega
      | succ n =>
          simp only [gridGetLane] at h
          simp only [List.length]
          have htail := ih n h
          omega

/-- A lane found by index is a member of the lane list. -/
theorem gridGetLane_mem (lanes : List GridLane) (i : Nat)
    (lane : GridLane) :
    gridGetLane lanes i = some lane → lane ∈ lanes := by
  intro h
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero =>
          simp only [gridGetLane] at h
          cases h
      | succ n =>
          simp only [gridGetLane] at h
          cases h
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [gridGetLane] at h
          cases h
          exact List.mem_cons.mpr (Or.inl rfl)
      | succ n =>
          simp only [gridGetLane] at h
          exact List.mem_cons.mpr (Or.inr (ih n h))

/-- Reading back the lane just written. -/
theorem gridGetLane_setLane_same (lanes : List GridLane) (i : Nat)
    (x : GridLane) (hb : i < lanes.length) :
    gridGetLane (gridSetLane lanes i x) i = some x := by
  induction lanes generalizing i with
  | nil =>
      simp only [List.length] at hb
      omega
  | cons head tail ih =>
      cases i with
      | zero => simp only [gridSetLane, gridGetLane]
      | succ n =>
          simp only [gridSetLane, gridGetLane]
          simp only [List.length] at hb
          have hb' : n < tail.length := by omega
          exact ih n hb'

/-- Reading another index after a write is unaffected. -/
theorem gridGetLane_setLane_other (lanes : List GridLane) (i j : Nat)
    (x : GridLane) (h : i ≠ j) :
    gridGetLane (gridSetLane lanes i x) j = gridGetLane lanes j := by
  induction lanes generalizing i j with
  | nil =>
      cases i with
      | zero =>
          cases j with
          | zero => exact (h rfl).elim
          | succ m => simp only [gridSetLane, gridGetLane]
      | succ n =>
          cases j with
          | zero => simp only [gridSetLane, gridGetLane]
          | succ m => simp only [gridSetLane, gridGetLane]
  | cons head tail ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact (h rfl).elim
          | succ m => simp only [gridSetLane, gridGetLane]
      | succ n =>
          cases j with
          | zero => simp only [gridSetLane, gridGetLane]
          | succ m =>
              simp only [gridSetLane, gridGetLane]
              have h' : n ≠ m := fun heq => h (congrArg Nat.succ heq)
              exact ih n m h'

/-- Writes at different indices commute. -/
theorem gridSetLane_comm (lanes : List GridLane) (i j : Nat)
    (x y : GridLane) (h : i ≠ j) :
    gridSetLane (gridSetLane lanes i x) j y =
      gridSetLane (gridSetLane lanes j y) i x := by
  induction lanes generalizing i j with
  | nil =>
      cases i with
      | zero =>
          cases j with
          | zero => exact (h rfl).elim
          | succ m => simp only [gridSetLane]
      | succ n =>
          cases j with
          | zero => simp only [gridSetLane]
          | succ m => simp only [gridSetLane]
  | cons head tail ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact (h rfl).elim
          | succ m => simp only [gridSetLane]
      | succ n =>
          cases j with
          | zero => simp only [gridSetLane]
          | succ m =>
              simp only [gridSetLane]
              have h' : n ≠ m := fun heq => h (congrArg Nat.succ heq)
              rw [ih n m h']

/-- A member of a written list is the new lane or an old member. -/
theorem gridSetLane_mem (lanes : List GridLane) (i : Nat) (x : GridLane)
    (a : GridLane) :
    a ∈ gridSetLane lanes i x → a = x ∨ a ∈ lanes := by
  intro h
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero =>
          simp only [gridSetLane] at h
          cases h
      | succ n =>
          simp only [gridSetLane] at h
          cases h
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [gridSetLane] at h
          simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons.mpr (Or.inr h))
      | succ n =>
          simp only [gridSetLane] at h
          simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
          · rcases ih n h with rfl | hm
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mpr (Or.inr hm))

/-- Getting a lane of a mapped list maps the lane. -/
theorem gridGetLane_map (f : GridLane → GridLane) (lanes : List GridLane)
    (i : Nat) :
    gridGetLane (lanes.map f) i = (gridGetLane lanes i).map f := by
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero => simp only [List.map_nil, gridGetLane, Option.map_none]
      | succ n => simp only [List.map_nil, gridGetLane, Option.map_none]
  | cons head tail ih =>
      cases i with
      | zero => simp only [List.map_cons, gridGetLane, Option.map_some]
      | succ n =>
          have hmap : (head :: tail).map f = f head :: tail.map f := rfl
          rw [hmap]
          simp only [gridGetLane]
          exact ih n

/-- Setting a mapped lane maps the set list. -/
theorem gridSetLane_map (f : GridLane → GridLane) (lanes : List GridLane)
    (i : Nat) (x : GridLane) :
    gridSetLane (lanes.map f) i (f x) = (gridSetLane lanes i x).map f := by
  induction lanes generalizing i with
  | nil =>
      cases i with
      | zero => simp only [gridSetLane, List.map_nil]
      | succ n => simp only [gridSetLane, List.map_nil]
  | cons head tail ih =>
      cases i with
      | zero => simp only [gridSetLane, List.map_cons]
      | succ n => simp only [gridSetLane, List.map_cons, ih]

/-- A finished lane takes no single step. -/
theorem gridSingleStep_none_of_nil (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lane : GridLane) (mem : Nat → Nat) :
    lane.rest = [] → gridSingleStep dispatch spaceOf lane mem = none := by
  intro hrest
  have haux : gridSingleStepAux dispatch spaceOf lane.id lane.state
      lane.rest mem = none := by
    rw [hrest]
    rfl
  exact gridSingleStep_ofNoneAux dispatch spaceOf lane mem haux

/-- A complete grid state: every lane ran its remainder to the end. -/
def gridRunComplete (g : GridState) : Prop :=
  ∀ lane ∈ g.lanes, lane.rest = []

/-- Race freedom of an event list: no two events conflict in the sense of the
    model. Barrier markers never conflict. -/
def gridEventsRaceFree (evs : List KernelMemEvent) : Prop :=
  ∀ e₁ ∈ evs, ∀ e₂ ∈ evs, ¬ gridConflict e₁ e₂

theorem gridEventsRaceFree_append_left (a b : List KernelMemEvent) :
    gridEventsRaceFree (a ++ b) → gridEventsRaceFree a := by
  intro h e₁ h₁ e₂ h₂
  exact h e₁ (List.mem_append.mpr (Or.inl h₁))
    e₂ (List.mem_append.mpr (Or.inl h₂))

theorem gridEventsRaceFree_append_right (a b : List KernelMemEvent) :
    gridEventsRaceFree (a ++ b) → gridEventsRaceFree b := by
  intro h e₁ h₁ e₂ h₂
  exact h e₁ (List.mem_append.mpr (Or.inr h₁))
    e₂ (List.mem_append.mpr (Or.inr h₂))

/-- No single step leaves a complete state. -/
theorem gridStep_none_of_complete_single (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g : GridState) (i : Nat)
    (lane lane' : GridLane) (step : PerfStep) (evs : List KernelMemEvent)
    (mem' : Nat → Nat) :
    gridRunComplete g → gridGetLane g.lanes i = some lane →
    gridSingleStep dispatch spaceOf lane g.mem =
      some (lane', some step, evs, mem') → False := by
  intro hcomp hget hstep
  have hmem := gridGetLane_mem _ _ _ hget
  have hnil := hcomp _ hmem
  have hnone := gridSingleStep_none_of_nil dispatch spaceOf lane g.mem hnil
  rw [hnone] at hstep
  cases hstep

/-- No branch step leaves a complete state. -/
theorem gridStep_none_of_complete_branch (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g : GridState) (i : Nat)
    (lane lane' : GridLane) (evs : List KernelMemEvent)
    (mem' : Nat → Nat) :
    gridRunComplete g → gridGetLane g.lanes i = some lane →
    gridSingleStep dispatch spaceOf lane g.mem =
      some (lane', none, evs, mem') → False := by
  intro hcomp hget hstep
  have hmem := gridGetLane_mem _ _ _ hget
  have hnil := hcomp _ hmem
  have hnone := gridSingleStep_none_of_nil dispatch spaceOf lane g.mem hnil
  rw [hnone] at hstep
  cases hstep

/-- No grid step leaves a complete state. -/
theorem gridStep_none_of_complete (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g g' : GridState)
    (lbl : GridStepLabel) (evs : List KernelMemEvent) :
    gridRunComplete g → GridStep dispatch spaceOf g g' lbl evs → False := by
  intro hcomp hstep
  cases hstep with
  | single hget hstep =>
      exact gridStep_none_of_complete_single _ _ _ _ _ _ _ _ _ hcomp hget
        hstep
  | branch hget hstep =>
      exact gridStep_none_of_complete_branch _ _ _ _ _ _ _ _ hcomp hget
        hstep
  | groupBarrier hex _ _ =>
      obtain ⟨lane, hmem, _, hne, _⟩ := hex
      exact hne (hcomp _ hmem)
  | gridBarrier hex _ _ =>
      obtain ⟨lane, hmem, hne, _⟩ := hex
      exact hne (hcomp _ hmem)

/-- A run from a complete state is empty and stays. -/
theorem gridRun_done_of_complete (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g fin : GridState)
    (r : List (GridStepLabel × List KernelMemEvent)) :
    GridRun dispatch spaceOf g fin r → gridRunComplete g →
    fin = g ∧ r = [] := by
  intro hrun hcomp
  induction hrun with
  | done _ => exact ⟨rfl, rfl⟩
  | step hstep _ _ih =>
      exact (gridStep_none_of_complete _ _ _ _ _ _ hcomp hstep).elim

/-- A write value only reads the buffers the instruction reads. -/
theorem gridWriteValue_reads (instr : PerfCellInstruction)
    (mem₁ mem₂ : Nat → Nat) :
    (∀ buf ∈ perfOpReads instr, mem₁ buf = mem₂ buf) →
    gridWriteValue instr mem₁ = gridWriteValue instr mem₂ := by
  intro hagree
  cases instr with
  | subgroup a b c d e f => rfl
  | fma a b c d e => rfl
  | asyncCopy k src dst token h =>
      simp only [gridWriteValue]
      exact hagree src (by
        simp only [perfOpReads, List.mem_cons, List.not_mem_nil, or_false])
  | asyncWait t h => rfl
  | cluster op a b c =>
      cases op with
      | barrier => rfl
      | rank => rfl
      | shared => rfl
  | gridBarrier h => rfl
  | wgmma f aTile bDesc acc token o h =>
      simp only [gridWriteValue]
      exact hagree aTile (by
        simp only [perfOpReads, List.mem_cons, List.not_mem_nil, or_false,
          true_or])
  | warpSplit p c s h => rfl

end Gabbro.Core.Ast.LowLevel.AccelRuns
