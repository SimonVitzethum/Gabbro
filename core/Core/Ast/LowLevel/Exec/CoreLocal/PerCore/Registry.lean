module

public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerCore

/-- The complete proved statement of the L5.5 form. Every statement is proved;
    none of them is a premise of acceptance. A declaration does not halt. -/
theorem perCoreDecl_aussage : PerCoreDeclAussage :=
  ⟨perCore_print, perCore_elaborate, perCore_satisfiable⟩

theorem perCore_aussage : PerCoreAussage :=
  ⟨perCoreDecl_aussage, perCore_admissible, perCore_else, perCore_install,
    perCore_isolation, perCore_own_access⟩

end Gabbro.Core.Ast.LowLevel.PerCore
