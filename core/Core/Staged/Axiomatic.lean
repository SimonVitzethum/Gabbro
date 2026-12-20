module

/-
  The root of the core of machine B, the axiomatic base machine: the events, the run and happens-before, the
  memory guarantees, the control guarantees, the flows, the consistency of an execution and executions read off
  events, in dependency order. The further modules of B (secrets,
  time, bounds, threads, behaviour, liveness, probabilities, sites, reach and masking, composition, flows over
  the code, the ideal run) are imported where the
  goal uses them.
  Staged: reader aggregate only — it imports the tier-1 B submodules and defines nothing, and no goal leg
  imports an aggregate instead of its submodules, so it stays staged (for proofs and readers); the
  submodules enter the goal closure through the legs that read them directly, never through this module.
-/

public import Core.Trusted.Event
public import Core.Trusted.Axiomatic.Vocabulary
public import Core.Trusted.Axiomatic.Execution
public import Core.Trusted.Axiomatic.Memory
public import Core.Trusted.Axiomatic.Control
public import Core.Trusted.Axiomatic.Flow
public import Core.Trusted.Axiomatic.Consistent
public import Core.Trusted.Axiomatic.OfEvents
