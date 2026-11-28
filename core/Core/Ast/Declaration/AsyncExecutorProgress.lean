module
public import Core.Ast.Declaration.AsyncExecutor

@[expose] public section
namespace Gabbro.Core.Ast.Semantik

abbrev AsyncExecutorTrace := Nat → Option (AsyncExecutorOp × AsyncExecutorReply)

/-- Each labelled cut is exactly one of the sequential commit points.
    Silent cuts leave the executor state alone. -/
def AsyncExecutorRun (state : Nat → AsyncExecutorState capacity) (trace : AsyncExecutorTrace) : Prop :=
  state 0 = AsyncExecutorState.start capacity ∧
    ∀ tick, match trace tick with
      | none => state (tick + 1) = state tick
      | some (op, reply) => (state tick).step op = (reply, state (tick + 1))

/-- Conditional scheduling premises for M8. Worker polling returns, a
    nonempty queue is serviced, and a task continuously awaiting admission
    cannot always lose if space is available at arbitrarily late cuts. -/
structure AsyncExecutorFair (state : Nat → AsyncExecutorState capacity)
    (trace : AsyncExecutorTrace) : Prop where
  pollsReturn : ∀ tick worker task, (state tick).worker worker = some task →
    ∃ later result, tick ≤ later ∧ trace later = some (.returnPoll worker result, .task task)
  queueService : ∀ tick, 0 < (state tick).queue.count →
    ∃ later worker task, tick ≤ later ∧ trace later = some (.take worker, .task task)
  schedule : ∀ tick task, (∀ later, tick ≤ later → (state later).phase task = .notified) →
    (∀ later, tick ≤ later → ∃ cut, later ≤ cut ∧ (state cut).queue.count < capacity + 1) →
    ∃ later, tick ≤ later ∧ trace later = some (.schedule task, .accepted)

/-- M8 obligation. A wake posted during a poll is served by a subsequent
    take unless the task finishes. To prove it, track the notification
    until admission or completion. Once queued, its FIFO offset decreases
    at each successful take until it reaches the head. Queue service opens
    another admission opportunity whenever the ring fills. -/
def AsyncExecutorProgressAussage : Prop :=
  ∀ (capacity : Nat) (state : Nat → AsyncExecutorState capacity) (trace : AsyncExecutorTrace),
    AsyncExecutorRun state trace → AsyncExecutorFair state trace →
    ∀ tick task, trace tick = some (.wake task, .accepted) →
      ∃ later worker, tick < later ∧
        (trace later = some (.take worker, .task task) ∨
          trace later = some (.returnPoll worker .ready, .task task))

def AsyncExecutorProgressErfuellbarAussage : Prop :=
  ∃ (state : Nat → AsyncExecutorState 0) (trace : AsyncExecutorTrace),
    AsyncExecutorRun state trace ∧ AsyncExecutorFair state trace ∧
    trace 1 = some (.wake 0, .accepted) ∧ trace 2 = some (.take 0, .task 0)

/-- A task is woken while already queued, is subsequently taken and
    finishes. The trace is silent thereafter and meets all fairness
    premises, with a successful wake and take on distinct cuts. -/
theorem asyncExecutorProgress_erfuellbar : AsyncExecutorProgressErfuellbarAussage := by
  let s₀ := AsyncExecutorState.start 0
  let s₁ := (s₀.step (.spawn 0)).2
  let s₂ := (s₁.step (.wake 0)).2
  let s₃ := (s₂.step (.take 0)).2
  let s₄ := (s₃.step (.returnPoll 0 .ready)).2
  let state : Nat → AsyncExecutorState 0
    | 0 => s₀
    | 1 => s₁
    | 2 => s₂
    | 3 => s₃
    | _ => s₄
  let trace : AsyncExecutorTrace
    | 0 => some (.spawn 0, .accepted)
    | 1 => some (.wake 0, .accepted)
    | 2 => some (.take 0, .task 0)
    | 3 => some (.returnPoll 0 .ready, .task 0)
    | _ => none
  have idleAfter (worker : Nat) : s₄.worker worker = none := by
    change Function.update (Function.update (fun _worker => none) 0 (some 0)) 0 none worker = none
    by_cases same : worker = 0
    · subst worker
      exact Function.update_self _ _ _
    · simp only [Function.update_of_ne same]
  refine ⟨state, trace, ⟨rfl, ?_⟩, ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro tick
    rcases tick with _ | _ | _ | _ | tick <;> rfl
  · intro tick worker task running
    rcases tick with _ | _ | _ | _ | tick
    · cases running
    · cases running
    · cases running
    · by_cases same : worker = 0
      · subst worker
        have eq : 0 = task := Option.some.inj running
        subst task
        exact ⟨3, .ready, Nat.le_refl _, rfl⟩
      · change Function.update (fun _worker => none) 0 (some 0) worker = some task at running
        rw [Function.update_of_ne same] at running
        cases running
    · change s₄.worker worker = some task at running
      rw [idleAfter worker] at running
      cases running
  · intro tick occupied
    rcases tick with _ | _ | _ | _ | tick
    · exact False.elim ((Nat.lt_irrefl 0) occupied)
    · exact ⟨2, 0, 0, by decide, rfl⟩
    · exact ⟨2, 0, 0, Nat.le_refl _, rfl⟩
    · exact False.elim ((Nat.lt_irrefl 0) occupied)
    · exact False.elim ((Nat.lt_irrefl 0) occupied)
  · intro tick task remains _room
    have terminal := remains (tick + 4) (Nat.le_add_right tick 4)
    change s₄.phase task = .notified at terminal
    by_cases same : task = 0
    · subst task
      change AsyncTaskPhase.finished = .notified at terminal
      cases terminal
    · change Function.update
        (Function.update (Function.update (fun _task => AsyncTaskPhase.absent) 0
          AsyncTaskPhase.queued) 0 (AsyncTaskPhase.polling false))
        0 AsyncTaskPhase.finished task = AsyncTaskPhase.notified at terminal
      simp only [Function.update_of_ne same] at terminal
      cases terminal

end Gabbro.Core.Ast.Semantik
