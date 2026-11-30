module

public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CoreId

/-- The complete proved statement of the L5.6 form. Every statement is proved;
    none of them is a premise of acceptance. A read does not halt. -/
theorem coreIdRead_aussage : CoreIdReadAussage :=
  ⟨coreId_print, coreId_elaborate, coreId_satisfiable⟩

theorem coreId_aussage : CoreIdAussage :=
  ⟨coreIdRead_aussage, coreId_admissible, coreId_else, coreId_stability, coreId_bound⟩

end Gabbro.Core.Ast.LowLevel.CoreId
