module

public import Core.Ast.LowLevel.Accel.Space.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelSpace

/-- The complete proved statement of the L19.10 form. Every statement is proved;
    none of them is a premise of acceptance. No space interaction halts. -/
theorem accelSpaceForm_aussage : AccelSpaceFormAussage :=
  ⟨accelSpace_print, accelSpace_elaborate, accelSpace_satisfiable⟩

theorem accelSpace_aussage : AccelSpaceAussage :=
  ⟨accelSpaceForm_aussage, newSpace_admissible, map_admissible, unmap_admissible,
    flush_admissible, accelSpace_else, accelSpace_map_right, accelSpace_unmap,
    accelSpace_flush, accelSpace_take_back⟩

end Gabbro.Core.Ast.LowLevel.AccelSpace
