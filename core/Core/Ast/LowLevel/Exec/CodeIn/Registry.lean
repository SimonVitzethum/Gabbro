module

public import Core.Ast.LowLevel.Exec.CodeIn.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

/-- The complete proved statement of the L4.2 form. Every statement is proved;
    none of them is a premise of acceptance. No placement halts. -/
theorem codeIn_form_aussage : CodeInFormAussage :=
  ⟨codeIn_print, codeIn_elaborate, codeIn_satisfiable⟩

theorem codeIn_aussage : CodeInAussage :=
  ⟨codeIn_form_aussage, codeIn_admissible, codeIn_else, codeIn_placed, codeIn_frame⟩

end Gabbro.Core.Ast.LowLevel.CodeIn
