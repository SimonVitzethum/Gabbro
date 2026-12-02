module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceProof

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem perfRaceCheckSound_core
    (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody) :
    perfKernelCheck kernel dispatch body = .accepted kernel →
    ∀ (spaceOf : Nat → AccelMemClass) (ids : List KernelLaneId)
      (mkState : KernelLaneId → PerfState) (mem : Nat → Nat)
      (fin : GridState)
      (r : List (GridStepLabel × List KernelMemEvent)),
      GridRun dispatch spaceOf
        ⟨ids.map (fun id => ⟨id, mkState id, gridTagBody body⟩), mem⟩ fin r →
      gridEventsRaceFree (gridRunEvents r) := by
  intro hacc spaceOf ids mkState mem fin r hrun
  have hrace := perfCheck_accepted_raceFree kernel dispatch body hacc
  have hwrites := perfBodyRaceFree_writes body hrace
  have hwf : GridWriteFree ⟨ids.map (fun id => ⟨id, mkState id, gridTagBody body⟩), mem⟩ := by
    intro lane hmem
    exact gridWriteFree_initLanes body ids mkState hwrites lane hmem
  have hno := gridRun_events_noWrites dispatch spaceOf _ _ _ hrun hwf
  exact gridEventsRaceFree_of_noWrites _ hno

end Gabbro.Core.Ast.LowLevel.AccelRuns
