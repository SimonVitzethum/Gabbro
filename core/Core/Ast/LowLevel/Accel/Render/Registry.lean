module

public import Core.Ast.LowLevel.Accel.Render.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

/-- The complete proved statement of the rendering forms. Every statement is
    proved; none of them is a premise of acceptance. No rendering
    interaction halts. -/
theorem renderForm_aussage : RenderFormAussage :=
  ⟨render_print, render_elaborate, render_satisfiable⟩

theorem render_aussage : RenderAussage :=
  ⟨renderForm_aussage, render_else, render_noHalt, render_targetsWrittenOnly,
    render_indexInBounds, render_countsOnce, render_completion,
    render_budget, render_mismatch_refused, render_counts_refused,
    render_index_refused, render_countsOnce_refused, render_deriv_refused,
    render_targets_refused, render_cost_refused, render_vendor_refused⟩

end Gabbro.Core.Ast.LowLevel.AccelRender
