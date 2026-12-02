module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceConflict

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem gridStep_events_noWrites (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g g' : GridState)
    (lbl : GridStepLabel) (evs : List KernelMemEvent) :
    GridWriteFree g →
    GridStep dispatch spaceOf g g' lbl evs →
    ∀ e ∈ evs, e.isWrite = false := by
  intro hwf hstep
  cases hstep with
  | single hget hsingle =>
      rename_i i lane lane' step mem'
      have hlane := hwf lane (gridGetLane_mem g.lanes i lane hget)
      exact gridSingleStep_writeEvents_nil dispatch spaceOf lane lane'
        (some step) evs g.mem mem' hsingle hlane
  | branch hget hbranch =>
      intro e he
      cases he
  | groupBarrier _ _ _ =>
      exact groupBarrierEvents_noWrites g.lanes _
  | gridBarrier _ _ _ =>
      exact deviceBarrierEvents_noWrites g.lanes

theorem gridRun_events_noWrites (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g fin : GridState)
    (r : List (GridStepLabel × List KernelMemEvent)) :
    GridRun dispatch spaceOf g fin r →
    GridWriteFree g →
    ∀ e ∈ gridRunEvents r, e.isWrite = false := by
  intro hrun hwf e he
  induction hrun generalizing e with
  | done _ =>
      simp only [gridRunEvents, List.not_mem_nil] at he
  | step hstep htail ih =>
      rename_i g mid fin lbl evs rest
      have hwfMid := gridStep_preserves_writeFree dispatch spaceOf g mid lbl evs hwf hstep
      have heSplit : e ∈ evs ++ gridRunEvents rest := by
        simpa [gridRunEvents] using he
      rcases List.mem_append.mp heSplit with hhd | htl
      · exact gridStep_events_noWrites dispatch spaceOf g mid lbl evs hwf hstep e hhd
      · exact ih hwfMid e htl

end Gabbro.Core.Ast.LowLevel.AccelRuns
