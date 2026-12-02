module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridRaceProof

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem perfRaceCheckSound : PerfRaceCheckSoundAussage := by
  intro kernel dispatch body hacc spaceOf ids mkState mem fin r hrun
  have hrace := perfCheck_accepted_raceFree kernel dispatch body hacc
  have hwrites := perfBodyRaceFree_writes body hrace
  have hwf : GridWriteFree ⟨ids.map (fun id => ⟨id, mkState id, gridTagBody body⟩), mem⟩ := by
    intro lane hmem
    exact gridWriteFree_initLanes body ids mkState hwrites lane hmem
  have hno := gridRun_events_noWrites dispatch spaceOf _ _ _ hrun hwf
  exact gridEventsRaceFree_of_noWrites _ hno

theorem gridDrfScChecked : GridDrfScCheckedAussage := by
  intro kernel dispatch body hacc
  have hconv := perfCheck_accepted_convergent kernel dispatch body hacc
  refine ⟨hconv, ?_⟩
  intro spaceOf ids mkState mem fin₁ fin₂ r₁ r₂ hdist hR₁ hdone₁ hR₂ hdone₂
  have hrace := perfCheck_accepted_raceFree kernel dispatch body hacc
  have hwrites := perfBodyRaceFree_writes body hrace
  have hwf : GridWriteFree ⟨ids.map (fun id => ⟨id, mkState id, gridTagBody body⟩), mem⟩ := by
    intro lane hmem
    exact gridWriteFree_initLanes body ids mkState hwrites lane hmem
  have hno₁ := gridRun_events_noWrites dispatch spaceOf _ _ _ hR₁ hwf
  have hno₂ := gridRun_events_noWrites dispatch spaceOf _ _ _ hR₂ hwf
  have hnoAll : ∀ e ∈ gridRunEvents r₁ ++ gridRunEvents r₂, e.isWrite = false := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hno₁ e h1
    · exact hno₂ e h2
  have hfreeAll : gridEventsRaceFree (gridRunEvents r₁ ++ gridRunEvents r₂) :=
    gridEventsRaceFree_of_noWrites _ hnoAll
  exact (gridDrfSc kernel dispatch body hacc).2 spaceOf ids mkState mem fin₁ fin₂ r₁ r₂
    hdist hR₁ hdone₁ hR₂ hdone₂ hfreeAll

end Gabbro.Core.Ast.LowLevel.AccelRuns
