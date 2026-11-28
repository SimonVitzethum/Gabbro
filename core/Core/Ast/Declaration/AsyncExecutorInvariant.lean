module
public import Core.Ast.Declaration.AsyncExecutorSteps

@[expose] public section
namespace Gabbro.Core.Ast.Semantik

/-- The occupied ring cells and queued tasks agree, each queued task has
    one position, and a polling task is assigned to a worker. -/
structure AsyncExecutorCoherent (s : AsyncExecutorState capacity) : Prop where
  queued : ∀ {offset task}, s.queue.At offset task → s.phase task = .queued
  offset : ∀ {task}, s.phase task = .queued → ∃ offset, s.queue.At offset task
  unique : ∀ {a b task}, s.queue.At a task → s.queue.At b task → a = b
  worker : ∀ {task woke}, s.phase task = .polling woke → ∃ worker, s.worker worker = some task

namespace AsyncExecutorCoherent

variable {s : AsyncExecutorState capacity}

theorem start (capacity : Nat) : AsyncExecutorCoherent (AsyncExecutorState.start capacity) := by
  constructor
  · rintro _ _ ⟨bound, _⟩
    exact False.elim (Nat.not_lt_zero _ bound)
  · intro _ phase
    cases phase
  · rintro _ _ _ ⟨bound, _⟩ _
    exact False.elim (Nat.not_lt_zero _ bound)
  · intro _ _ phase
    cases phase

private theorem setPhase (consistent : AsyncExecutorCoherent s) {task : Nat}
    {phase : AsyncTaskPhase} (before : s.phase task ≠ .queued) (after : phase ≠ .queued)
    (assigned : ∀ woke, phase = .polling woke → ∃ worker, s.worker worker = some task) :
    AsyncExecutorCoherent { s with phase := Function.update s.phase task phase } := by
  constructor
  · intro offset other atCell
    have prior := consistent.queued atCell
    have different : other ≠ task := by
      rintro rfl
      exact before prior
    exact (Function.update_of_ne different _ _).trans prior
  · intro other queued
    by_cases same : other = task
    · subst other
      exact False.elim (after ((Function.update_self _ _ _).symm.trans queued))
    · exact consistent.offset ((Function.update_of_ne same _ _).symm.trans queued)
  · exact consistent.unique
  · intro other woke polling
    by_cases same : other = task
    · subst other
      exact assigned woke ((Function.update_self _ _ _).symm.trans polling)
    · exact consistent.worker ((Function.update_of_ne same _ _).symm.trans polling)

private theorem enqueue (consistent : AsyncExecutorCoherent s) {task : Nat}
    {queue : AsyncReadyQueue capacity} (before : s.phase task ≠ .queued)
    (pushed : s.queue.push task = some queue) :
    AsyncExecutorCoherent { s with queue := queue, phase := Function.update s.phase task .queued } := by
  have oldDifferent {offset other} (atCell : s.queue.At offset other) : other ≠ task := by
    rintro rfl
    exact before (consistent.queued atCell)
  constructor
  · intro offset other atCell
    rcases (s.queue.push_at queue pushed).mp atCell with ⟨_, rfl⟩ | prior
    · exact Function.update_self _ _ _
    · exact (Function.update_of_ne (oldDifferent prior) _ _).trans (consistent.queued prior)
  · intro other queued
    by_cases same : other = task
    · subst other
      exact ⟨s.queue.count, (s.queue.push_at queue pushed).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨offset, prior⟩ :=
        consistent.offset ((Function.update_of_ne same _ _).symm.trans queued)
      exact ⟨offset, (s.queue.push_at queue pushed).mpr (Or.inr prior)⟩
  · intro a b other aAt bAt
    rcases (s.queue.push_at queue pushed).mp aAt with ⟨aNew, rfl⟩ | aOld
    · rcases (s.queue.push_at queue pushed).mp bAt with ⟨bNew, _⟩ | bOld
      · exact aNew.trans bNew.symm
      · exact False.elim (oldDifferent bOld rfl)
    · rcases (s.queue.push_at queue pushed).mp bAt with ⟨_, rfl⟩ | bOld
      · exact False.elim (oldDifferent aOld rfl)
      · exact consistent.unique aOld bOld
  · intro other woke polling
    by_cases same : other = task
    · subst other
      have impossible : AsyncTaskPhase.queued = .polling woke :=
        (Function.update_self _ _ _).symm.trans polling
      cases impossible
    · exact consistent.worker ((Function.update_of_ne same _ _).symm.trans polling)

private theorem take (consistent : AsyncExecutorCoherent s) {worker task : Nat}
    {queue : AsyncReadyQueue capacity} (idle : s.worker worker = none)
    (popped : s.queue.pop = some (task, queue)) :
    AsyncExecutorCoherent {
      queue := queue, phase := Function.update s.phase task (.polling false),
      worker := Function.update s.worker worker (some task) } := by
  have atHead := s.queue.pop_head queue popped
  have differentAt {offset other} (atCell : s.queue.At (offset + 1) other) : other ≠ task := by
    rintro rfl
    exact Nat.succ_ne_zero _ (consistent.unique atCell atHead)
  constructor
  · intro offset other atCell
    have prior := (s.queue.pop_at queue popped).mp atCell
    exact (Function.update_of_ne (differentAt prior) _ _).trans (consistent.queued prior)
  · intro other queued
    by_cases same : other = task
    · subst other
      have impossible : AsyncTaskPhase.polling false = .queued :=
        (Function.update_self _ _ _).symm.trans queued
      cases impossible
    · obtain ⟨offset, prior⟩ :=
        consistent.offset ((Function.update_of_ne same _ _).symm.trans queued)
      cases offset with
      | zero => exact False.elim (same (prior.2.symm.trans atHead.2))
      | succ offset => exact ⟨offset, (s.queue.pop_at queue popped).mpr prior⟩
  · intro a b _ aAt bAt
    exact Nat.succ.inj (consistent.unique ((s.queue.pop_at queue popped).mp aAt)
      ((s.queue.pop_at queue popped).mp bAt))
  · intro other woke polling
    by_cases same : other = task
    · subst other
      exact ⟨worker, Function.update_self _ _ _⟩
    · obtain ⟨assigned, running⟩ :=
        consistent.worker ((Function.update_of_ne same _ _).symm.trans polling)
      have different : assigned ≠ worker := by
        rintro rfl
        rw [idle] at running
        cases running
      exact ⟨assigned, (Function.update_of_ne different _ _).trans running⟩

private theorem returnPoll (consistent : AsyncExecutorCoherent s) {worker task : Nat}
    {phase : AsyncTaskPhase} {woke : Bool} (running : s.worker worker = some task)
    (polling : s.phase task = .polling woke) (notQueued : phase ≠ .queued)
    (notPolling : ∀ b, phase ≠ .polling b) :
    AsyncExecutorCoherent { s with
      phase := Function.update s.phase task phase
      worker := Function.update s.worker worker none } := by
  have set := consistent.setPhase (task := task) (phase := phase)
    (by rw [polling]; intro impossible; cases impossible)
    notQueued (fun b h => False.elim (notPolling b h))
  refine ⟨set.queued, set.offset, set.unique, ?_⟩
  intro other b nextPolling
  obtain ⟨assigned, active⟩ := set.worker nextPolling
  have different : assigned ≠ worker := by
    rintro rfl
    have same : task = other := Option.some.inj (running.symm.trans active)
    subst other
    exact notPolling b ((Function.update_self _ _ _).symm.trans nextPolling)
  exact ⟨assigned, (Function.update_of_ne different _ _).trans active⟩

theorem step (consistent : AsyncExecutorCoherent s)
    (transition : AsyncExecutorStep s op reply next) : AsyncExecutorCoherent next := by
  cases transition with
  | refused | coalesce => exact consistent
  | enqueue _ _ _ kind pushed =>
    apply consistent.enqueue _ pushed
    rcases kind with ⟨_, before⟩ | ⟨_, before⟩ <;> rw [before] <;>
      intro impossible <;> cases impossible
  | notifyWaiting task phase =>
    apply consistent.setPhase
    · rw [phase]
      intro impossible
      cases impossible
    · intro impossible
      cases impossible
    · intro _ impossible
      cases impossible
  | notifyPolling task woke phase =>
    apply consistent.setPhase
    · rw [phase]
      intro impossible
      cases impossible
    · intro impossible
      cases impossible
    · intro _ _
      exact consistent.worker phase
  | take _ _ _ idle popped _ => exact consistent.take idle popped
  | returnPoll _ _ result woke running phase =>
    cases result <;> cases woke <;>
      exact consistent.returnPoll running phase (fun impossible => by cases impossible)
        (fun _ impossible => by cases impossible)

end AsyncExecutorCoherent
end Gabbro.Core.Ast.Semantik
