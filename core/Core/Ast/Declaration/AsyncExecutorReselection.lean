module
public import Core.Ast.Declaration.AsyncExecutorInvariant
public import Core.Ast.Declaration.AsyncExecutorProgress
import Init.Omega
import Mathlib.Data.Nat.Find

@[expose] public section
namespace Gabbro.Core.Ast.Semantik

private def served (entry : Option (AsyncExecutorOp × AsyncExecutorReply)) (task : Nat) : Prop :=
  ∃ worker, entry = some (.take worker, .task task) ∨
    entry = some (.returnPoll worker .ready, .task task)

private def taking (entry : Option (AsyncExecutorOp × AsyncExecutorReply)) : Prop :=
  ∃ worker task, entry = some (.take worker, .task task)

private theorem AsyncExecutorRun.cut {state : Nat → AsyncExecutorState capacity}
    {trace : AsyncExecutorTrace} (run : AsyncExecutorRun state trace)
    (entry : trace tick = some (op, reply)) :
    AsyncExecutorStep (state tick) op reply (state (tick + 1)) := by
  have step := run.2 tick
  rw [entry] at step
  change (state tick).step op = _ at step
  have transition := asyncExecutorStep (state tick) op
  rw [step] at transition
  exact transition

private theorem AsyncExecutorRun.silent {state : Nat → AsyncExecutorState capacity}
    {trace : AsyncExecutorTrace} (run : AsyncExecutorRun state trace) (entry : trace tick = none) :
    state (tick + 1) = state tick := by
  have step := run.2 tick
  rw [entry] at step
  exact step

private theorem AsyncExecutorRun.coherent {state : Nat → AsyncExecutorState capacity}
    {trace : AsyncExecutorTrace} (run : AsyncExecutorRun state trace) (tick : Nat) :
    AsyncExecutorCoherent (state tick) := by
  induction tick with
  | zero => rw [run.1]; exact AsyncExecutorCoherent.start capacity
  | succ tick ih =>
    cases entry : trace tick with
    | none => rw [run.silent entry]; exact ih
    | some event =>
      rcases event with ⟨op, reply⟩
      exact ih.step (run.cut entry)

private theorem position_after {s next : AsyncExecutorState capacity}
    (step : AsyncExecutorStep s op reply next)
    (atCell : s.queue.At offset task) (unserved : ¬ served (some (op, reply)) task) :
    ∃ after, after ≤ offset ∧ next.queue.At after task ∧
      (taking (some (op, reply)) → after < offset) := by
  cases step with
  | take worker head queue _ popped _ =>
    cases offset with
    | zero =>
      have equal : head = task := (s.queue.pop_head queue popped).2.symm.trans atCell.2
      subst head
      exact False.elim (unserved ⟨worker, Or.inl rfl⟩)
    | succ offset =>
      exact ⟨offset, Nat.le_succ _, (s.queue.pop_at queue popped).mpr atCell,
        fun _ => Nat.lt_succ_self _⟩
  | enqueue _ _ queue _ pushed =>
    exact ⟨offset, Nat.le_refl _, (s.queue.push_at queue pushed).mpr (Or.inr atCell),
      fun ⟨_, _, wrong⟩ => by cases wrong⟩
  | refused | coalesce | notifyWaiting | notifyPolling | returnPoll =>
    exact ⟨offset, Nat.le_refl _, atCell, fun ⟨_, _, wrong⟩ => by cases wrong⟩

private theorem room_after_take {s next : AsyncExecutorState capacity}
    (step : AsyncExecutorStep s (.take worker) (.task task) next) :
    next.queue.count < capacity + 1 := by
  cases step with
  | take _ _ queue _ popped _ =>
    have count := (s.queue.pop_removes_head queue popped).2.1
    have nonempty := (s.queue.pop_head queue popped).1
    have bound := s.queue.bounded
    change queue.count < _
    omega

private theorem notified_after {s next : AsyncExecutorState capacity}
    (step : AsyncExecutorStep s op reply next) (notified : s.phase task = .notified) :
    next.phase task = .notified ∨ next.phase task = .queued := by
  cases step with
  | refused | coalesce => exact Or.inl notified
  | enqueue _ other _ _ _ =>
    by_cases same : task = other
    · subst other
      exact Or.inr (Function.update_self _ _ _)
    · exact Or.inl ((Function.update_of_ne same _ _).trans notified)
  | notifyWaiting other phase | notifyPolling other _ phase
  | take _ other _ _ _ phase | returnPoll _ other _ _ _ phase =>
    have different : task ≠ other := by
      rintro rfl
      rw [notified] at phase
      cases phase
    exact Or.inl ((Function.update_of_ne different _ _).trans notified)

private theorem polling_after {s next : AsyncExecutorState capacity}
    (step : AsyncExecutorStep s op reply next) (polling : s.phase task = .polling true)
    (unserved : ¬ served (some (op, reply)) task) :
    next.phase task = .polling true ∨ next.phase task = .notified := by
  cases step with
  | refused | coalesce => exact Or.inl polling
  | enqueue _ other _ kind _ =>
    have different : task ≠ other := by
      rintro rfl
      rcases kind with ⟨_, phase⟩ | ⟨_, phase⟩ <;> rw [polling] at phase <;> cases phase
    exact Or.inl ((Function.update_of_ne different _ _).trans polling)
  | notifyWaiting other phase | take _ other _ _ _ phase =>
    have different : task ≠ other := by
      rintro rfl
      rw [polling] at phase
      cases phase
    exact Or.inl ((Function.update_of_ne different _ _).trans polling)
  | notifyPolling other _ _ =>
    by_cases same : task = other
    · subst other
      exact Or.inl (Function.update_self _ _ _)
    · exact Or.inl ((Function.update_of_ne same _ _).trans polling)
  | returnPoll worker other result woke _ phase =>
    by_cases same : task = other
    · subst other
      rw [polling] at phase
      cases phase
      cases result with
      | pending => exact Or.inr (Function.update_self _ _ _)
      | ready => exact False.elim (unserved ⟨worker, Or.inr rfl⟩)
    · exact Or.inl ((Function.update_of_ne same _ _).trans polling)

private theorem returned_notified {s next : AsyncExecutorState capacity}
    (step : AsyncExecutorStep s (.returnPoll worker result) (.task task) next)
    (polling : s.phase task = .polling true)
    (unserved : ¬ served (some (.returnPoll worker result, .task task)) task) :
    next.phase task = .notified := by
  cases step with
  | returnPoll _ _ _ woke _ phase =>
    rw [polling] at phase
    cases phase
    cases result with
    | pending => exact Function.update_self _ _ _
    | ready => exact False.elim (unserved ⟨worker, Or.inr rfl⟩)

private theorem after_wake {s next : AsyncExecutorState capacity}
    (step : AsyncExecutorStep s (.wake task) .accepted next) :
    next.phase task = .queued ∨ next.phase task = .notified ∨ next.phase task = .polling true := by
  cases step with
  | enqueue other queue pushed kind =>
    rcases kind with ⟨different, _⟩ | ⟨different, _⟩ <;> cases different
  | coalesce _ phase => exact phase.elim (fun h => Or.inr (Or.inl h)) Or.inl
  | notifyWaiting => exact Or.inr (Or.inl (Function.update_self _ _ _))
  | notifyPolling => exact Or.inr (Or.inr (Function.update_self _ _ _))

private theorem scheduled_queued {s next : AsyncExecutorState capacity}
    (step : AsyncExecutorStep s (.schedule task) .accepted next) :
    next.phase task = .queued := by
  cases step with
  | enqueue other queue pushed kind =>
    rcases kind with ⟨different, _⟩ | ⟨same, _⟩
    · cases different
    · cases same
      exact Function.update_self _ _ _

private theorem on_suffix {P : Nat → Prop} {first : Nat} (atFirst : P first)
    (advance : ∀ cut, first ≤ cut → P cut → P (cut + 1)) :
    ∀ cut, first ≤ cut → P cut := by
  intro cut bound
  induction bound with
  | refl => exact atFirst
  | @step prior bound ih => exact advance prior bound ih

private theorem queue_service {state : Nat → AsyncExecutorState capacity}
    {trace : AsyncExecutorTrace} (run : AsyncExecutorRun state trace)
    (fair : AsyncExecutorFair state trace)
    (unserved : ∀ cut, start ≤ cut → ¬ served (trace cut) task)
    (afterStart : start ≤ first) (queued : (state first).phase task = .queued) : False := by
  classical
  obtain ⟨offset, atCell⟩ := (run.coherent first).offset queued
  let seen (position : Nat) := ∃ cut, first ≤ cut ∧ (state cut).queue.At position task
  have existsPosition : ∃ position, seen position := ⟨offset, first, Nat.le_refl _, atCell⟩
  let least := Nat.find existsPosition
  obtain ⟨cut, afterFirst, atLeast⟩ := Nat.find_spec existsPosition
  have keep : ∀ later, cut ≤ later →
      ∃ position, position ≤ least ∧ (state later).queue.At position task := by
    refine on_suffix (P := fun later => ∃ position,
      position ≤ least ∧ (state later).queue.At position task)
      ⟨least, Nat.le_refl _, atLeast⟩ ?_
    intro later afterCut ⟨position, bounded, location⟩
    cases entry : trace later with
    | none => exact ⟨position, bounded, (run.silent entry).symm ▸ location⟩
    | some event =>
      rcases event with ⟨op, reply⟩
      have noService := unserved later (by omega)
      rw [entry] at noService
      obtain ⟨after, smaller, present, _⟩ := position_after (run.cut entry) location noService
      exact ⟨after, Nat.le_trans smaller bounded, present⟩
  have occupied : 0 < (state cut).queue.count := Nat.zero_lt_of_lt atLeast.1
  obtain ⟨later, worker, taken, afterCut, entry⟩ := fair.queueService cut occupied
  obtain ⟨position, bounded, location⟩ := keep later afterCut
  have noService := unserved later (by omega)
  rw [entry] at noService
  obtain ⟨after, _, present, decreases⟩ :=
    position_after (run.cut entry) location noService
  have smaller : after < least :=
    Nat.lt_of_lt_of_le (decreases ⟨worker, taken, rfl⟩) bounded
  exact (Nat.not_lt_of_ge (Nat.find_min' existsPosition ⟨later + 1, by omega, present⟩)) smaller

private theorem room_later {state : Nat → AsyncExecutorState capacity} {trace : AsyncExecutorTrace}
    (run : AsyncExecutorRun state trace) (fair : AsyncExecutorFair state trace) (cut : Nat) :
    ∃ later, cut ≤ later ∧ (state later).queue.count < capacity + 1 := by
  by_cases room : (state cut).queue.count < capacity + 1
  · exact ⟨cut, Nat.le_refl _, room⟩
  · have occupied : 0 < (state cut).queue.count := by omega
    obtain ⟨later, _, _, afterCut, entry⟩ := fair.queueService cut occupied
    exact ⟨later + 1, by omega, room_after_take (run.cut entry)⟩

private theorem notification_service {state : Nat → AsyncExecutorState capacity}
    {trace : AsyncExecutorTrace} (run : AsyncExecutorRun state trace)
    (fair : AsyncExecutorFair state trace)
    (noQueue : ∀ cut, start ≤ cut → (state cut).phase task ≠ .queued)
    (afterStart : start ≤ first) (notified : (state first).phase task = .notified) : False := by
  have keep : ∀ cut, first ≤ cut → (state cut).phase task = .notified := by
    refine on_suffix (P := fun cut => (state cut).phase task = .notified) notified ?_
    intro cut afterFirst h
    cases entry : trace cut with
    | none => rw [run.silent entry]; exact h
    | some event =>
      rcases event with ⟨op, reply⟩
      exact (notified_after (run.cut entry) h).resolve_right (noQueue (cut + 1) (by omega))
  obtain ⟨later, afterFirst, entry⟩ := fair.schedule first task keep
    (fun cut _ => room_later run fair cut)
  exact noQueue (later + 1) (by omega) (scheduled_queued (run.cut entry))

private theorem poll_service {state : Nat → AsyncExecutorState capacity}
    {trace : AsyncExecutorTrace} (run : AsyncExecutorRun state trace)
    (fair : AsyncExecutorFair state trace)
    (unserved : ∀ cut, start ≤ cut → ¬ served (trace cut) task)
    (noNotification : ∀ cut, start ≤ cut → (state cut).phase task ≠ .notified)
    (afterStart : start ≤ first)
    (polling : (state first).phase task = .polling true) : False := by
  have keep : ∀ cut, first ≤ cut → (state cut).phase task = .polling true := by
    refine on_suffix (P := fun cut => (state cut).phase task = .polling true) polling ?_
    intro cut afterFirst h
    cases entry : trace cut with
    | none => rw [run.silent entry]; exact h
    | some event =>
      rcases event with ⟨op, reply⟩
      have noService := unserved cut (by omega)
      rw [entry] at noService
      exact (polling_after (run.cut entry) h noService).resolve_right
        (noNotification (cut + 1) (by omega))
  obtain ⟨worker, assigned⟩ := (run.coherent first).worker polling
  obtain ⟨later, result, afterFirst, entry⟩ := fair.pollsReturn first worker task assigned
  have noService := unserved later (by omega)
  rw [entry] at noService
  exact noNotification (later + 1) (by omega)
    (returned_notified (run.cut entry) (keep later afterFirst) noService)

/-- At every accepted wake, the task is queued, notified, or being polled
    with a recorded wake. The fairness premises discharge those three cases
    by FIFO descent, admission when space opens, and return from a poll. -/
theorem asyncExecutorProgress : AsyncExecutorProgressAussage := by
  intro capacity state trace run fair tick task wake
  by_contra unserved
  have noService (cut : Nat) (later : tick + 1 ≤ cut) : ¬ served (trace cut) task := by
    rintro ⟨worker, event⟩
    exact unserved ⟨cut, worker, later, event⟩
  have noQueue (cut : Nat) (later : tick + 1 ≤ cut) : (state cut).phase task ≠ .queued :=
    queue_service run fair noService later
  have noNotification (cut : Nat) (later : tick + 1 ≤ cut) :
      (state cut).phase task ≠ .notified := notification_service run fair noQueue later
  rcases after_wake (run.cut wake) with queued | notified | polling
  · exact noQueue (tick + 1) (Nat.le_refl _) queued
  · exact noNotification (tick + 1) (Nat.le_refl _) notified
  · exact poll_service run fair noService noNotification (Nat.le_refl _) polling

end Gabbro.Core.Ast.Semantik
