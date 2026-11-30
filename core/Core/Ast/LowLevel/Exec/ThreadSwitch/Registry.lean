module

public import Core.Ast.LowLevel.Exec.ThreadSwitch.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ThreadSwitch

/-- The complete proved packet of L5.7. The held authority stays with its thread;
    the outcome type has no halt constructor, so no switch halts by definition. -/
theorem switchToThread_aussage : SwitchToThreadAussage :=
  ⟨thread_print, thread_elaborate, thread_domain, switch_admissible, switch_else,
    switch_context, switch_authority, switch_satisfiable⟩

theorem threadSwitch_aussage : ThreadSwitchAussage := switchToThread_aussage

end Gabbro.Core.Ast.LowLevel.ThreadSwitch
