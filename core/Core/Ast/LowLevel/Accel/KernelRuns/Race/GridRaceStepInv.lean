module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceInvariant

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem gridStep_preserves_writeFree (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g g' : GridState)
    (lbl : GridStepLabel) (evs : List KernelMemEvent) :
    GridWriteFree g →
    GridStep dispatch spaceOf g g' lbl evs →
    GridWriteFree g' := by
  intro hwf hstep
  cases hstep with
  | single hget hsingle =>
      rename_i i lane lane' step mem'
      have hlane := hwf lane (gridGetLane_mem g.lanes i lane hget)
      have hlane' := gridSingleStep_writeFree dispatch spaceOf lane lane'
        (some step) evs g.mem mem' hsingle hlane
      exact gridWriteFree_setLane g i lane' hwf hlane'
  | branch hget hbranch =>
      rename_i i lane lane' mem'
      have hlane := hwf lane (gridGetLane_mem g.lanes i lane hget)
      have hlane' := gridSingleStep_writeFree dispatch spaceOf lane lane'
        none [] g.mem mem' hbranch hlane
      exact gridWriteFree_setLane g i lane' hwf hlane'
  | groupBarrier _ _ heq =>
      subst heq
      intro lane hmem
      exact gridWriteFree_map_group dispatch _ g.lanes hwf lane hmem
  | gridBarrier _ _ heq =>
      subst heq
      intro lane hmem
      exact gridWriteFree_map_device dispatch g.lanes hwf lane hmem

theorem gridRun_preserves_writeFree (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (g fin : GridState)
    (r : List (GridStepLabel × List KernelMemEvent)) :
    GridRun dispatch spaceOf g fin r →
    GridWriteFree g →
    GridWriteFree fin := by
  intro hrun hwf
  induction hrun with
  | done _ => exact hwf
  | step hstep _ ih =>
      exact ih (gridStep_preserves_writeFree dispatch spaceOf _ _ _ _ hwf hstep)

end Gabbro.Core.Ast.LowLevel.AccelRuns
