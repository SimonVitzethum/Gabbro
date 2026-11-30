module

public import Core.Ast.LowLevel.Exec.DeviceCoherence.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

/-- The complete proved statement of the L2.7 form. Every statement is proved;
    none of them is a premise of acceptance. No declaration halts: the result
    type has no halt constructor. -/
theorem coherenceDecl_aussage : CoherenceDeclAussage :=
  ⟨coherence_print, coherence_elaborate, coherence_satisfiable⟩

theorem deviceCoherence_aussage : DeviceCoherenceAussage :=
  ⟨coherenceDecl_aussage, coherence_admissible, coherence_else, coherence_declared,
    coherence_frame⟩

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
