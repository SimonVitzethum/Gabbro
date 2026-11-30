module

public import Core.Ast.LowLevel.Exec.Timing.ProofsIsolation
public import Core.Ast.LowLevel.Exec.Timing.ProofsWait

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

/-- The complete proved packet of each of the three L18 forms. Every statement is
    proved; none of them is a premise of acceptance. No timing outcome halts: the
    result type has no halt constructor. -/
theorem waitAtLeast_aussage : WaitAtLeastAussage :=
  ⟨timing_print, waitAtLeast_meaning, waitAtLeast_erfuellbar⟩

theorem waitUntil_aussage : WaitUntilAussage :=
  ⟨timing_print, waitUntil_meaning, waitUntil_erfuellbar⟩

theorem timedCore_aussage : TimedCoreAussage :=
  ⟨timing_print, timed_admissible, timed_refusal, timed_cost_append, timed_on_time,
    timed_late, timed_bounds, timed_late_bounds,
    timed_core_erfuellbar, timed_late_erfuellbar, timed_refusal_erfuellbar,
    timed_isolation, timed_isolation_erfuellbar, timed_b41_joint⟩

theorem timing_aussage : TimingAussage :=
  ⟨waitAtLeast_aussage, waitUntil_aussage, timedCore_aussage, timing_elaborate⟩

end Gabbro.Core.Ast.LowLevel.Timing
