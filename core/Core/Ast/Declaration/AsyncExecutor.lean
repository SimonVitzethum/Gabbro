module
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic

@[expose] public section
namespace Gabbro.Core.Ast.Semantik

/-- The bounded ready ring has `capacity + 1` physical cells. Only the
    `count` cells starting at `head` are live. Each live cell names a task
    whose future is held in the task table. -/
structure AsyncReadyQueue (capacity : Nat) where
  head : Fin (capacity + 1)
  count : Nat
  bounded : count ≤ capacity + 1
  cells : Fin (capacity + 1) → Nat

def AsyncReadyQueue.empty (capacity : Nat) : AsyncReadyQueue capacity :=
  ⟨0, 0, Nat.zero_le _, fun _cell => 0⟩

def AsyncReadyQueue.slot (q : AsyncReadyQueue capacity) (offset : Nat) : Fin (capacity + 1) :=
  ⟨(q.head.val + offset) % (capacity + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def AsyncReadyQueue.push (q : AsyncReadyQueue capacity) (task : Nat) :
    Option (AsyncReadyQueue capacity) :=
  if room : q.count < capacity + 1 then
    some { q with
      count := q.count + 1
      bounded := room
      cells := Function.update q.cells (q.slot q.count) task }
  else none

def AsyncReadyQueue.pop (q : AsyncReadyQueue capacity) :
    Option (Nat × AsyncReadyQueue capacity) :=
  if occupied : 0 < q.count then
    some (q.cells q.head, { q with
      head := q.slot 1
      count := q.count - 1
      bounded := Nat.le_trans (Nat.sub_le _ _) q.bounded })
  else none

theorem AsyncReadyQueue.push_preserves (q next : AsyncReadyQueue capacity) {task offset : Nat}
    (older : offset < q.count) (pushed : q.push task = some next) :
    next.cells (next.slot offset) = q.cells (q.slot offset) := by
  unfold AsyncReadyQueue.push at pushed
  split at pushed
  · rename_i room
    have unshift (i : Nat) (inRing : i < capacity + 1) :
        (capacity + 1 - q.head.val + (q.slot i).val) % (capacity + 1) = i := by
      change (capacity + 1 - q.head.val + (q.head.val + i) % (capacity + 1)) %
        (capacity + 1) = i
      simp only [Nat.add_mod_mod, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt q.head.isLt),
        Nat.add_mod_left, Nat.mod_eq_of_lt inRing]
    have distinct : q.slot offset ≠ q.slot q.count := by
      intro same
      have eq := congrArg (fun i : Fin (capacity + 1) =>
        (capacity + 1 - q.head.val + i.val) % (capacity + 1)) same
      rw [unshift offset (Nat.lt_trans older room), unshift q.count room] at eq
      exact Nat.ne_of_lt older eq
    cases pushed
    exact Function.update_of_ne distinct _ _
  · cases pushed

theorem AsyncReadyQueue.pop_removes_head (q next : AsyncReadyQueue capacity) {task : Nat}
    (popped : q.pop = some (task, next)) :
    task = q.cells q.head ∧ next.count = q.count - 1 ∧
      ∀ offset, next.cells (next.slot offset) = q.cells (q.slot (1 + offset)) := by
  unfold AsyncReadyQueue.pop at popped
  split at popped
  · cases popped
    refine ⟨rfl, rfl, ?_⟩
    intro offset
    apply congrArg q.cells
    apply Fin.ext
    change ((q.head.val + 1) % (capacity + 1) + offset) % (capacity + 1) =
      (q.head.val + (1 + offset)) % (capacity + 1)
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · cases popped

/-- Notifications coalesce. While polling, a wake records that another poll
    is needed if the current one returns Pending. Finished identities are
    retained so that a late notification cannot revive or rename a task. -/
inductive AsyncTaskPhase where
  | absent
  | waiting
  | notified
  | queued
  | polling (notified : Bool)
  | finished

structure AsyncExecutorState (capacity : Nat) where
  queue : AsyncReadyQueue capacity
  phase : Nat → AsyncTaskPhase
  worker : Nat → Option Nat

def AsyncExecutorState.start (capacity : Nat) : AsyncExecutorState capacity :=
  ⟨AsyncReadyQueue.empty capacity, fun _task => .absent, fun _worker => none⟩

inductive AsyncPollResult where
  | pending
  | ready

inductive AsyncExecutorOp where
  | spawn (task : Nat)
  | wake (task : Nat)
  | schedule (task : Nat)
  | take (worker : Nat)
  | returnPoll (worker : Nat) (result : AsyncPollResult)

inductive AsyncExecutorReply where
  | accepted
  | refused
  | task (task : Nat)

def AsyncExecutorState.enqueue (s : AsyncExecutorState capacity) (task : Nat) :
    AsyncExecutorReply × AsyncExecutorState capacity :=
  match s.queue.push task with
  | none => (.refused, s)
  | some next => (.accepted, { s with
      queue := next
      phase := Function.update s.phase task .queued })

/-- Sequential effects at the executor's linearisation points. Spawn is
    accepted only when the task can be published in the queue. Admission
    keeps the notification on a full queue. A take reserves an idle worker
    and clears the notification satisfied by that poll. Pending restores
    a notification posted during the poll. A poll returning Ready releases
    its worker and makes the task terminal. -/
def AsyncExecutorState.step (s : AsyncExecutorState capacity) :
    AsyncExecutorOp → AsyncExecutorReply × AsyncExecutorState capacity
  | .spawn task =>
    match s.phase task with
    | .absent => s.enqueue task
    | .waiting | .notified | .queued | .polling _ | .finished => (.refused, s)
  | .wake task =>
    match s.phase task with
    | .absent | .finished => (.refused, s)
    | .waiting => (.accepted, { s with phase := Function.update s.phase task .notified })
    | .notified | .queued => (.accepted, s)
    | .polling _ => (.accepted, { s with phase := Function.update s.phase task (.polling true) })
  | .schedule task =>
    match s.phase task with
    | .notified => s.enqueue task
    | .absent | .waiting | .queued | .polling _ | .finished => (.refused, s)
  | .take worker =>
    match s.worker worker with
    | some _task => (.refused, s)
    | none =>
      match s.queue.pop with
      | none => (.refused, s)
      | some (task, next) =>
        match s.phase task with
        | .queued => (.task task, {
            queue := next
            phase := Function.update s.phase task (.polling false)
            worker := Function.update s.worker worker (some task) })
        | .absent | .waiting | .notified | .polling _ | .finished => (.refused, s)
  | .returnPoll worker result =>
    match s.worker worker with
    | none => (.refused, s)
    | some task =>
      match s.phase task with
      | .polling woke =>
        let phase := match result with
          | .pending => if woke then .notified else .waiting
          | .ready => .finished
        (.task task, { s with
          phase := Function.update s.phase task phase
          worker := Function.update s.worker worker none })
      | .absent | .waiting | .notified | .queued | .finished => (.refused, s)

/-- Reachability includes only states cut from the concrete sequential
    transition relation, starting with an empty queue and idle workers. -/
inductive AsyncExecutorReachable (capacity : Nat) : AsyncExecutorState capacity → Prop where
  | start : AsyncExecutorReachable capacity (AsyncExecutorState.start capacity)
  | step {before : AsyncExecutorState capacity} (reached : AsyncExecutorReachable capacity before)
      (op : AsyncExecutorOp) : AsyncExecutorReachable capacity (before.step op).2

/-- An accepted wake during the worker's poll is kept when the poll
    returns Pending. A full ready queue leaves that notification intact. -/
def AsyncExecutorWakeAussage : Prop :=
  ∀ (capacity : Nat) (s : AsyncExecutorState capacity) (worker task : Nat) (woke : Bool),
    s.worker worker = some task → s.phase task = .polling woke →
    let notified := (s.step (.wake task)).2
    let pending := notified.step (.returnPoll worker .pending)
    (s.step (.wake task)).1 = .accepted ∧ notified.phase task = .polling true ∧
      pending.1 = .task task ∧ pending.2.phase task = .notified ∧
      pending.2.worker worker = none ∧ pending.2.queue = s.queue ∧
      (s.queue.count = capacity + 1 → pending.2.step (.schedule task) = (.refused, pending.2))

theorem asyncExecutorWake : AsyncExecutorWakeAussage := by
  intro capacity s worker task woke assigned polling
  dsimp only
  let notified : AsyncExecutorState capacity :=
    { s with phase := Function.update s.phase task (.polling true) }
  let pending : AsyncExecutorState capacity := { notified with
    phase := Function.update notified.phase task .notified
    worker := Function.update notified.worker worker none }
  have wakeStep : s.step (.wake task) = (.accepted, notified) := by
    simp only [AsyncExecutorState.step, polling, notified]
  have pendingStep : notified.step (.returnPoll worker .pending) = (.task task, pending) := by
    simp only [notified, pending, AsyncExecutorState.step, assigned, Function.update_self, if_true]
  rw [wakeStep]
  change _ ∧ notified.phase task = .polling true ∧
    (notified.step (.returnPoll worker .pending)).1 = .task task ∧
    (notified.step (.returnPoll worker .pending)).2.phase task = .notified ∧
    (notified.step (.returnPoll worker .pending)).2.worker worker = none ∧
    (notified.step (.returnPoll worker .pending)).2.queue = s.queue ∧
    (s.queue.count = capacity + 1 →
      (notified.step (.returnPoll worker .pending)).2.step (.schedule task) =
        (.refused, (notified.step (.returnPoll worker .pending)).2))
  rw [pendingStep]
  refine ⟨rfl, Function.update_self _ _ _, rfl,
    Function.update_self _ _ _, Function.update_self _ _ _, rfl, ?_⟩
  intro full
  simp only [pending, AsyncExecutorState.step, Function.update_self, AsyncExecutorState.enqueue,
    AsyncReadyQueue.push, notified, full, Nat.lt_irrefl, dite_false]

/-- With a one-cell ring, a second task fills the slot during the first
    poll. The first task is woken, returns Pending, and survives a refused
    admission. -/
def AsyncExecutorWakeErfuellbarAussage : Prop :=
  ∃ s : AsyncExecutorState 0, AsyncExecutorReachable 0 s ∧
    s.worker 0 = some 0 ∧ s.phase 0 = .polling false ∧ s.queue.count = 1 ∧
    let woke := (s.step (.wake 0)).2
    let pending := (woke.step (.returnPoll 0 .pending)).2
    pending.phase 0 = .notified ∧ pending.step (.schedule 0) = (.refused, pending)

theorem asyncExecutorWake_erfuellbar : AsyncExecutorWakeErfuellbarAussage := by
  let spawned := ((AsyncExecutorState.start 0).step (.spawn 0)).2
  let polling := (spawned.step (.take 0)).2
  let full := (polling.step (.spawn 1)).2
  have assigned : full.worker 0 = some 0 := rfl
  have phase : full.phase 0 = .polling false := rfl
  have count : full.queue.count = 1 := rfl
  obtain ⟨_, _, _, retained, _, _, refused⟩ := asyncExecutorWake 0 full 0 0 false assigned phase
  exact ⟨full, .step (.step (.step .start (.spawn 0)) (.take 0)) (.spawn 1),
    assigned, phase, count, retained, refused count⟩

end Gabbro.Core.Ast.Semantik
