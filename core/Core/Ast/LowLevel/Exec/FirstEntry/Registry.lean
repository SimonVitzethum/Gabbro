module

public import Core.Ast.LowLevel.Exec.FirstEntry.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

/-- The complete proved statement of the L5.4 form. Every statement is proved;
    none of them is a premise of acceptance. No first entry halts. -/
theorem firstEntry_form_aussage : FirstEntryFormAussage :=
  ⟨firstEntry_print, firstEntry_elaborate, firstEntry_satisfiable⟩

theorem firstEntry_aussage : FirstEntryAussage :=
  ⟨firstEntry_form_aussage, firstEntry_admissible, firstEntry_else, firstEntry_installed,
    firstEntry_frame⟩

end Gabbro.Core.Ast.LowLevel.FirstEntry
