module

public import Core.Trusted.Goal.StatementNonVacuous2
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2A

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A lone coalescing drain of an empty queue: no device write stands before it. -/
def loneDrainDevEx : Execution := Execution.ofList [Ev.drainDev 0] (fun _ => 0)

/-- A lone landed drain naming a device write that was never posted. -/
def loneDrainToEx : Execution :=
  Execution.ofList [Ev.drainDevTo ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0, {}, none, none⟩ 0] (fun _ => 0)

/-- The drainDev existence clause of `Temporal` holds with an occurrence: `xDrainBoth` drains
    the second identical device write as newest. -/
theorem temporal_drainDev_exists_erfuellbar :
    ∃ x : Execution, (∀ i l, x.event i = some (.drainDev l) →
      ∃ w h e, newestDevWriteAt x.event l w i h e) ∧
      ∃ i l, x.event i = some (.drainDev l) := by
  refine ⟨xDrainBoth, fun i l hi => ?_, ⟨4, 0, rfl⟩⟩
  rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · injection heq with hl'
    subst hl'
    exact ⟨3, ⟨0, 0, true⟩, ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0, {}, none, none⟩, rfl, rfl, rfl, by omega,
      fun w' h' e' hw1 hw2 => absurd hw2 (by omega), fun k hk1 hk2 => absurd hk2 (by omega),
      fun k hk1 hk2 => absurd hk2 (by omega), fun k hk1 hk2 d => absurd hk2 (by omega), rfl⟩

/-- The drainDev existence clause of `Temporal` can fail: a lone drain of an empty queue. -/
theorem temporal_drainDev_exists_refutable :
    ∃ x : Execution, ¬ ∀ i l, x.event i = some (.drainDev l) →
      ∃ w h e, newestDevWriteAt x.event l w i h e := by
  refine ⟨loneDrainDevEx, fun h => ?_⟩
  obtain ⟨w, h', e', hnew⟩ := h 0 0 rfl
  have hlt := hnew.2.2.2.1
  omega

/-- The drainDevTo existence clause of `Temporal` holds with an occurrence: `xDrainBoth`'s
    landed drain names the first of its two identical device writes. -/
theorem temporal_drainTo_exists_erfuellbar :
    ∃ x : Execution, (∀ i h e v, x.event i = some (.drainDevTo h e v) →
      ∃ w, pendingDevWriteAt x.event e.loc w i h e) ∧
      ∃ i h e v, x.event i = some (.drainDevTo h e v) := by
  refine ⟨xDrainBoth, fun i h e v hi => ?_,
    ⟨2, ⟨0, 0, true⟩, ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0, {}, none, none⟩, 0, rfl⟩⟩
  rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, hpair⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
  · cases heq
  · cases heq
  · injection hpair with hh he hv
    subst hh
    subst he
    subst hv
    exact ⟨1, rfl, rfl, rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), rfl⟩
  · cases heq
  · cases heq

/-- The drainDevTo existence clause of `Temporal` can fail: a lone landed drain naming a
    device write that was never posted. -/
theorem temporal_drainTo_exists_refutable :
    ∃ x : Execution, ¬ ∀ i h e v, x.event i = some (.drainDevTo h e v) →
      ∃ w, pendingDevWriteAt x.event e.loc w i h e := by
  refine ⟨loneDrainToEx, fun h => ?_⟩
  obtain ⟨w, hnew⟩ := h 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0, {}, none, none⟩ 0 rfl
  have hlt := hnew.2.2.2.1
  omega

end Gabbro.Core.Goal
