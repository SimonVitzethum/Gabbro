module
public import Core.Ast.Declaration.AsyncExecutor
import Init.Omega

@[expose] public section
namespace Gabbro.Core.Ast.Semantik

/-- Invert a sequential cut without re-evaluating the ring operations.
    A refused operation is a stutter; an accepted wake can coalesce. -/
inductive AsyncExecutorStep (s : AsyncExecutorState capacity) :
    AsyncExecutorOp → AsyncExecutorReply → AsyncExecutorState capacity → Prop where
  | refused (op) : AsyncExecutorStep s op .refused s
  | enqueue (op task) (queue : AsyncReadyQueue capacity)
      (kind : (op = .spawn task ∧ s.phase task = .absent) ∨
        (op = .schedule task ∧ s.phase task = .notified))
      (pushed : s.queue.push task = some queue) :
      AsyncExecutorStep s op .accepted
        { s with queue := queue, phase := Function.update s.phase task .queued }
  | coalesce (task) (phase : s.phase task = .notified ∨ s.phase task = .queued) :
      AsyncExecutorStep s (.wake task) .accepted s
  | notifyWaiting (task) (phase : s.phase task = .waiting) :
      AsyncExecutorStep s (.wake task) .accepted
        { s with phase := Function.update s.phase task .notified }
  | notifyPolling (task woke) (phase : s.phase task = .polling woke) :
      AsyncExecutorStep s (.wake task) .accepted
        { s with phase := Function.update s.phase task (.polling true) }
  | take (worker task) (queue : AsyncReadyQueue capacity) (idle : s.worker worker = none)
      (popped : s.queue.pop = some (task, queue)) (phase : s.phase task = .queued) :
      AsyncExecutorStep s (.take worker) (.task task)
        { queue := queue, phase := Function.update s.phase task (.polling false),
          worker := Function.update s.worker worker (some task) }
  | returnPoll (worker task result woke) (running : s.worker worker = some task)
      (phase : s.phase task = .polling woke) :
      AsyncExecutorStep s (.returnPoll worker result) (.task task)
        { s with
          worker := Function.update s.worker worker none
          phase := Function.update s.phase task (match result with
            | .pending => if woke then .notified else .waiting
            | .ready => .finished) }

private theorem asyncExecutorEnqueueStep (s : AsyncExecutorState capacity) (op : AsyncExecutorOp)
    (task : Nat) (kind : (op = .spawn task ∧ s.phase task = .absent) ∨
      (op = .schedule task ∧ s.phase task = .notified)) :
    AsyncExecutorStep s op (s.enqueue task).1 (s.enqueue task).2 := by
  cases pushed : s.queue.push task with
  | none =>
    simp only [AsyncExecutorState.enqueue, pushed]
    exact .refused op
  | some queue =>
    simp only [AsyncExecutorState.enqueue, pushed]
    exact .enqueue op task queue kind pushed

theorem asyncExecutorStep (s : AsyncExecutorState capacity) (op : AsyncExecutorOp) :
    AsyncExecutorStep s op (s.step op).1 (s.step op).2 := by
  cases op with
  | spawn task =>
    cases phase : s.phase task <;> simp only [AsyncExecutorState.step, phase]
    · exact asyncExecutorEnqueueStep s _ task (Or.inl ⟨rfl, phase⟩)
    all_goals exact .refused _
  | wake task =>
    cases phase : s.phase task <;> simp only [AsyncExecutorState.step, phase]
    · exact .refused _
    · exact .notifyWaiting task phase
    · exact .coalesce task (Or.inl phase)
    · exact .coalesce task (Or.inr phase)
    · exact .notifyPolling task _ phase
    · exact .refused _
  | schedule task =>
    cases phase : s.phase task <;> simp only [AsyncExecutorState.step, phase]
    case notified => exact asyncExecutorEnqueueStep s _ task (Or.inr ⟨rfl, phase⟩)
    all_goals exact .refused _
  | take worker =>
    cases idle : s.worker worker with
    | some task =>
      simp only [AsyncExecutorState.step, idle]
      exact .refused _
    | none =>
      cases popped : s.queue.pop with
      | none =>
        simp only [AsyncExecutorState.step, idle, popped]
        exact .refused _
      | some head =>
        rcases head with ⟨task, queue⟩
        cases phase : s.phase task <;> simp only [AsyncExecutorState.step, idle, popped, phase]
        case queued => exact .take worker task queue idle popped phase
        all_goals exact .refused _
  | returnPoll worker result =>
    cases running : s.worker worker with
    | none =>
      simp only [AsyncExecutorState.step, running]
      exact .refused _
    | some task =>
      cases phase : s.phase task <;> simp only [AsyncExecutorState.step, running, phase]
      case polling woke => exact .returnPoll worker task result woke running phase
      all_goals exact .refused _

def AsyncReadyQueue.At (q : AsyncReadyQueue capacity) (offset task : Nat) : Prop :=
  offset < q.count ∧ q.cells (q.slot offset) = task

theorem AsyncReadyQueue.push_count (q next : AsyncReadyQueue capacity) {task : Nat}
    (pushed : q.push task = some next) : next.count = q.count + 1 := by
  unfold AsyncReadyQueue.push at pushed
  split at pushed
  · cases pushed
    rfl
  · cases pushed

theorem AsyncReadyQueue.push_at (q next : AsyncReadyQueue capacity) {added task offset : Nat}
    (pushed : q.push added = some next) :
    next.At offset task ↔ (offset = q.count ∧ added = task) ∨ q.At offset task := by
  rw [AsyncReadyQueue.At, q.push_count next pushed]
  by_cases old : offset < q.count
  · rw [q.push_preserves next old pushed]
    have different : offset ≠ q.count := Nat.ne_of_lt old
    have inNext : offset < q.count + 1 := Nat.lt_succ_of_lt old
    simp only [AsyncReadyQueue.At, old, inNext, different, false_and, false_or, true_and]
  · unfold AsyncReadyQueue.push at pushed
    split at pushed
    · cases pushed
      constructor
      · rintro ⟨bound, cell⟩
        have same : offset = q.count := by omega
        subst offset
        change Function.update q.cells (q.slot q.count) added (q.slot q.count) = task at cell
        exact Or.inl ⟨rfl, (Function.update_self _ _ _).symm.trans cell⟩
      rintro (⟨rfl, rfl⟩ | ⟨prior, _⟩)
      · exact ⟨Nat.lt_succ_self _, Function.update_self _ _ _⟩
      · exact False.elim (old prior)
    · cases pushed

theorem AsyncReadyQueue.push_old (q next : AsyncReadyQueue capacity) {added task offset : Nat}
    (pushed : q.push added = some next) (prior : q.At offset task) : next.At offset task := by
  exact ⟨by rw [q.push_count next pushed]; exact Nat.lt_succ_of_lt prior.1,
    (q.push_preserves next prior.1 pushed).trans prior.2⟩

theorem AsyncReadyQueue.pop_at (q next : AsyncReadyQueue capacity) {head task offset : Nat}
    (popped : q.pop = some (head, next)) : next.At offset task ↔ q.At (offset + 1) task := by
  obtain ⟨_, count, cells⟩ := q.pop_removes_head next popped
  simp only [AsyncReadyQueue.At, count, cells, Nat.add_comm 1 offset]
  constructor <;> rintro ⟨bound, same⟩ <;> exact ⟨by omega, same⟩

theorem AsyncReadyQueue.pop_head (q next : AsyncReadyQueue capacity) {task : Nat}
    (popped : q.pop = some (task, next)) : q.At 0 task := by
  unfold AsyncReadyQueue.pop at popped
  split at popped
  · rename_i occupied
    cases popped
    refine ⟨occupied, congrArg q.cells ?_⟩
    apply Fin.ext
    exact Nat.mod_eq_of_lt q.head.isLt
  · cases popped

end Gabbro.Core.Ast.Semantik
