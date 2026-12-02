module

public import Core.Ast.LowLevel.Accel.PerfCells.Kernels

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- The complete proved statement of the performance-cell forms. Every
    statement is proved; none of them is a premise of acceptance. No cell
    interaction halts. -/
theorem perfCellForm_aussage : PerfCellFormAussage :=
  ⟨perfCell_print, perfCell_elaborate⟩

theorem perfBodyCost_aussage : PerfBodyCostAussage :=
  ⟨fun kernel dispatch body bound hcb hfast hstatic hisAcc _ _ _ hlt =>
    perfCheck_costExceeded kernel dispatch body bound hcb hfast hstatic
      hisAcc hlt,
    perfCheck_accepted_cost⟩

theorem perfBodyConvergent_aussage : PerfBodyConvergentAussage :=
  ⟨perfCheck_nonConvergent, perfCheck_accepted_convergent⟩

theorem perfBodyDiscipline_aussage : PerfBodyDisciplineAussage :=
  ⟨perfCheck_undisciplined, perfCheck_accepted_disciplined⟩

theorem perfBodyRace_aussage : PerfBodyRaceAussage :=
  ⟨perfCheck_race, perfCheck_accepted_raceFree⟩

theorem perfCopy_aussage : PerfCopyTokenAussage ∧ PerfCopyWaitAussage :=
  ⟨⟨perfCopy_issue, perfCopy_readRefused⟩,
    ⟨perfWait_release, perfWait_unknown, perfWait_pending⟩⟩

theorem perfCell_aussage : PerfCellAussage :=
  ⟨perfCellForm_aussage, perfCheck_static, perfBodyCost_aussage,
    perfBodyConvergent_aussage, perfBodyDiscipline_aussage, perfSubgroup_pure,
    perfSubgroup_convergent, perfRun_readFree, perfRun_subgroupConvergent,
    ⟨perfCopy_issue, perfCopy_readRefused⟩,
    ⟨perfWait_release, perfWait_unknown, perfWait_pending⟩,
    ⟨perfCluster_barrierRefused, perfCluster_rank, perfCluster_shared⟩,
    ⟨perfGrid_step, perfGrid_refused⟩, perfRun_grid,
    ⟨perfWgmma_issue, perfWgmma_formatRefused⟩,
    ⟨perfPipe_step, perfPipe_refused, perfCell_halts⟩,
    ⟨perfFma_eval, perfFma_exact, perfSingleton_reduceScan⟩,
    perfRun_reduceDeterministic, perfRun_cost, perfRow_vector⟩

end Gabbro.Core.Ast.LowLevel.PerfCells
