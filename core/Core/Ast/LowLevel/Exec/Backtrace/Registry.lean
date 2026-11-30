module

public import Core.Ast.LowLevel.Exec.Backtrace.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Backtrace

/-- The complete proved packet of L5.8. The walk terminates on the current stack,
    stays within the stack bound and returns only named code items. -/
theorem backtrace_aussage : BacktraceAussage :=
  ⟨backtrace_print, backtrace_elaborate, backtrace_depth, backtrace_no_address,
    backtrace_else, backtrace_frames, backtrace_frame, backtrace_never_halt,
    backtrace_satisfiable⟩

end Gabbro.Core.Ast.LowLevel.Backtrace
