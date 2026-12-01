module

public import Core.Ast.LowLevel.Accel.PerfCells.Kernels

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

/-- The complete proved statement of the performance-cell forms. Every
    statement is proved; none of them is a premise of acceptance. No cell
    interaction halts. -/
theorem perfCellForm_aussage : PerfCellFormAussage :=
  ⟨perfCell_print, perfCell_elaborate⟩

theorem perfKernel_aussage : PerfKernelDecisionAussage :=
  ⟨perfKernel_costRefusal, perfKernel_fastMathRefusal, perfKernel_accept⟩

theorem perfCopy_aussage : PerfCopyTokenAussage ∧ PerfCopyWaitAussage :=
  ⟨⟨perfCopy_issue, perfCopy_readRefused⟩,
    ⟨perfWait_release, perfWait_unknown, perfWait_pending⟩⟩

theorem perfCell_aussage : PerfCellAussage :=
  ⟨perfCellForm_aussage, perfKernel_aussage, perfSubgroup_pure,
    perfSubgroup_convergent,
    ⟨perfCopy_issue, perfCopy_readRefused⟩,
    ⟨perfWait_release, perfWait_unknown, perfWait_pending⟩,
    ⟨perfCluster_barrierRefused, perfCluster_rank, perfCluster_shared⟩,
    ⟨perfGrid_step, perfGrid_refused⟩,
    ⟨perfWgmma_issue, perfWgmma_formatRefused⟩,
    ⟨perfPipe_step, perfPipe_refused, perfCell_halts⟩,
    ⟨perfFma_eval, perfFma_exact, perfSingleton_reduceScan⟩,
    perfRow_vector⟩

end Gabbro.Core.Ast.LowLevel.PerfCells
