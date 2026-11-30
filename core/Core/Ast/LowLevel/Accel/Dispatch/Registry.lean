module

public import Core.Ast.LowLevel.Accel.Dispatch.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- The complete proved statement of the L19.9 form. Every statement is proved;
    none of them is a premise of acceptance. No queue interaction halts. -/
theorem accelDispatchForm_aussage : AccelDispatchFormAussage :=
  ⟨accelDispatch_print, accelDispatch_elaborate, accelDispatch_satisfiable⟩

theorem accelDispatch_aussage : AccelDispatchAussage :=
  ⟨accelDispatchForm_aussage, accelDispatch_admissible, accelDispatch_else,
    accelDispatch_mismatch, accelDispatch_typed, accelDispatch_completion,
    accelDispatch_budget⟩

end Gabbro.Core.Ast.LowLevel.AccelDispatch
