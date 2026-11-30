module

public import Core.Ast.LowLevel.Exec.SharedSlot.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SharedSlot

/-- The complete proved packet of each L2.6 form. Every statement is proved; none
    of them is a premise of acceptance. No copy halts: the result type has no halt
    constructor. -/
theorem copyFromShared_aussage : CopyFromSharedAussage :=
  ⟨sharedSlot_print, sharedSlot_elaborate, copyFromShared_satisfiable⟩

theorem copyToShared_aussage : CopyToSharedAussage :=
  ⟨sharedSlot_print, sharedSlot_elaborate, copyToShared_satisfiable⟩

theorem sharedSlot_aussage : SharedSlotAussage :=
  ⟨copyFromShared_aussage, copyToShared_aussage, sharedSlot_admissible, sharedSlot_else,
    sharedSlot_copied, sharedSlot_frame⟩

end Gabbro.Core.Ast.LowLevel.SharedSlot
