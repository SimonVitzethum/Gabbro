module
public import Core.Ast.Declaration.AsyncExecutorLibrary
public import Core.Ast.Declaration.AsyncExecutorSteps
public import Core.Verfeinerung.Erfuellbar

@[expose] public section
namespace Gabbro.Core.Ast.Semantik

open Maschine.I

/-- A one-cell ring admits the B20 cut pattern: a spawn fills the cell, a take
    reserves the worker, a wake during the poll is kept by a Pending return,
    the notified task is admitted again and a second worker takes it. -/
theorem asyncExecutorLibrarySequenz :
    ∃ (state : Nat → AsyncExecutorState 0) (trace : AsyncExecutorTrace),
      AsyncExecutorRun state trace ∧
      ∃ first wake parked admitted again task worker nextWorker,
        first < wake ∧ wake < parked ∧ parked < admitted ∧ admitted < again ∧
        trace first = some (.take worker, .task task) ∧
        trace wake = some (.wake task, .accepted) ∧
        trace parked = some (.returnPoll worker .pending, .task task) ∧
        trace admitted = some (.schedule task, .accepted) ∧
        trace again = some (.take nextWorker, .task task) := by
  let s₀ := AsyncExecutorState.start 0
  let s₁ := (s₀.step (.spawn 0)).2
  let s₂ := (s₁.step (.take 0)).2
  let s₃ := (s₂.step (.wake 0)).2
  let s₄ := (s₃.step (.returnPoll 0 .pending)).2
  let s₅ := (s₄.step (.schedule 0)).2
  let s₆ := (s₅.step (.take 1)).2
  let state : Nat → AsyncExecutorState 0
    | 0 => s₀
    | 1 => s₁
    | 2 => s₂
    | 3 => s₃
    | 4 => s₄
    | 5 => s₅
    | _ => s₆
  let trace : AsyncExecutorTrace
    | 0 => some (.spawn 0, .accepted)
    | 1 => some (.take 0, .task 0)
    | 2 => some (.wake 0, .accepted)
    | 3 => some (.returnPoll 0 .pending, .task 0)
    | 4 => some (.schedule 0, .accepted)
    | 5 => some (.take 1, .task 0)
    | _ => none
  refine ⟨state, trace, ⟨rfl, ?_⟩, 1, 2, 3, 4, 5, 0, 0, 1, ?_⟩
  · intro tick
    rcases tick with _ | _ | _ | _ | _ | _ | tick
    · change s₀.step (.spawn 0) = (.accepted, s₁)
      exact Prod.ext rfl rfl
    · change s₁.step (.take 0) = (.task 0, s₂)
      exact Prod.ext rfl rfl
    · change s₂.step (.wake 0) = (.accepted, s₃)
      exact Prod.ext rfl rfl
    · change s₃.step (.returnPoll 0 .pending) = (.task 0, s₄)
      exact Prod.ext rfl rfl
    · change s₄.step (.schedule 0) = (.accepted, s₅)
      exact Prod.ext rfl rfl
    · change s₅.step (.take 1) = (.task 0, s₆)
      have pushed : s₄.queue.push 0 = some s₅.queue := by rfl
      have at0 : s₅.queue.At 0 0 := by
        rw [AsyncReadyQueue.push_at s₄.queue s₅.queue pushed]
        exact Or.inl ⟨rfl, rfl⟩
      have headSlot : s₅.queue.slot 0 = s₅.queue.head := by
        apply Fin.ext
        simp only [AsyncReadyQueue.slot, Nat.add_zero, Nat.mod_eq_of_lt s₅.queue.head.isLt]
      have cell : s₅.queue.cells s₅.queue.head = 0 := by
        rw [← headSlot]
        exact at0.2
      have idle : s₅.worker 1 = none := by rfl
      have count : s₅.queue.count = 1 := by rfl
      have occupied : 0 < s₅.queue.count := by
        rw [count]
        decide
      have phase : s₅.phase 0 = .queued := by rfl
      simp only [s₆, AsyncExecutorState.step, idle, occupied, AsyncReadyQueue.pop,
        cell, phase, dite_true, dite_false]
    · rfl
  · repeat' constructor <;> try decide <;> rfl

/-- Six distinct linearisation points form a legal lock-free history at the
    trace level. Each commit names its invocation, point and reply at the same
    cut, so the history bookkeeping and the B20 cut pattern hold together. -/
theorem asyncExecutorLibraryTakteErfuellbar :
    ∃ (spur : Nat → Option (LockFreeTakt Nat AsyncExecutorOp AsyncExecutorReply)),
      LockFreeTakte spur ∧
      ∃ first wake parked admitted again task worker nextWorker,
        first < wake ∧ wake < parked ∧ parked < admitted ∧ admitted < again ∧
        (((spur first).bind LockFreeTakt.punkt).map
            fun (_, argument, result) => (argument, result)) = some (.take worker, .task task) ∧
        (((spur wake).bind LockFreeTakt.punkt).map
            fun (_, argument, result) => (argument, result)) = some (.wake task, .accepted) ∧
        (((spur parked).bind LockFreeTakt.punkt).map
            fun (_, argument, result) => (argument, result)) = some (.returnPoll worker .pending, .task task) ∧
        (((spur admitted).bind LockFreeTakt.punkt).map
            fun (_, argument, result) => (argument, result)) = some (.schedule task, .accepted) ∧
        (((spur again).bind LockFreeTakt.punkt).map
            fun (_, argument, result) => (argument, result)) = some (.take nextWorker, .task task) := by
  let spur : Nat → Option (LockFreeTakt Nat AsyncExecutorOp AsyncExecutorReply)
    | 0 => some ⟨some (0, .spawn 0), some (0, .spawn 0, .accepted), some (0, .accepted)⟩
    | 1 => some ⟨some (1, .take 0), some (1, .take 0, .task 0), some (1, .task 0)⟩
    | 2 => some ⟨some (2, .wake 0), some (2, .wake 0, .accepted), some (2, .accepted)⟩
    | 3 => some ⟨some (3, .returnPoll 0 .pending),
        some (3, .returnPoll 0 .pending, .task 0), some (3, .task 0)⟩
    | 4 => some ⟨some (4, .schedule 0), some (4, .schedule 0, .accepted), some (4, .accepted)⟩
    | 5 => some ⟨some (5, .take 1), some (5, .take 1, .task 0), some (5, .task 0)⟩
    | _ => none
  have punktId : ∀ {t id x r}, (spur t).bind LockFreeTakt.punkt = some (id, x, r) → t = id := by
    intro t id x r h
    rcases t with _ | _ | _ | _ | _ | _ | t <;>
      simp only [spur, Option.bind_none, Option.bind_some] at h ⊢ <;> cases h <;> rfl
  have aufrufId : ∀ {t id x}, (spur t).bind LockFreeTakt.aufruf = some (id, x) → t = id := by
    intro t id x h
    rcases t with _ | _ | _ | _ | _ | _ | t <;>
      simp only [spur, Option.bind_none, Option.bind_some] at h ⊢ <;> cases h <;> rfl
  have antwortId : ∀ {t id r}, (spur t).bind LockFreeTakt.antwort = some (id, r) → t = id := by
    intro t id r h
    rcases t with _ | _ | _ | _ | _ | _ | t <;>
      simp only [spur, Option.bind_none, Option.bind_some] at h ⊢ <;> cases h <;> rfl
  have aufrufGleich : ∀ {t id x r}, (spur t).bind LockFreeTakt.punkt = some (id, x, r) →
      (spur t).bind LockFreeTakt.aufruf = some (id, x) := by
    intro t id x r h
    rcases t with _ | _ | _ | _ | _ | _ | t <;>
      simp only [spur, Option.bind_none, Option.bind_some] at h ⊢ <;> cases h <;> rfl
  have antwortZuPunkt : ∀ {t id r}, (spur t).bind LockFreeTakt.antwort = some (id, r) →
      ∃ x, (spur t).bind LockFreeTakt.punkt = some (id, x, r) := by
    intro t id r h
    rcases t with _ | _ | _ | _ | _ | _ | t
    · simp only [spur, Option.bind_some] at h ⊢
      cases h
      exact ⟨.spawn 0, rfl⟩
    · simp only [spur, Option.bind_some] at h ⊢
      cases h
      exact ⟨.take 0, rfl⟩
    · simp only [spur, Option.bind_some] at h ⊢
      cases h
      exact ⟨.wake 0, rfl⟩
    · simp only [spur, Option.bind_some] at h ⊢
      cases h
      exact ⟨.returnPoll 0 .pending, rfl⟩
    · simp only [spur, Option.bind_some] at h ⊢
      cases h
      exact ⟨.schedule 0, rfl⟩
    · simp only [spur, Option.bind_some] at h ⊢
      cases h
      exact ⟨.take 1, rfl⟩
    · simp only [spur, Option.bind_none] at h
      cases h
  refine ⟨spur, ?_, 1, 2, 3, 4, 5, 0, 0, 1, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro id x y t u ht hu
      exact (aufrufId ht).trans (aufrufId hu).symm
    · intro id x y r s t u ht hu
      exact (punktId ht).trans (punktId hu).symm
    · intro id r s t u ht hu
      exact (antwortId ht).trans (antwortId hu).symm
    · intro id x r t ht
      exact ⟨t, Nat.le_refl _, aufrufGleich ht⟩
    · intro id r t ht
      obtain ⟨x, point⟩ := antwortZuPunkt ht
      exact ⟨x, t, Nat.le_refl _, point⟩
  · repeat' constructor <;> try decide <;> rfl

/-- Five of the six library duties are satisfiable together: the identity view
    and decoders, a silent effect sight, a false member set, and a unit with
    simulation duties. The only duty left open here is the concrete matched run
    with five decoded commits. -/
theorem asyncExecutorLibraryTeil :
    ∃ (U : LockFreeEinheit Unit Unit Unit Unit Bool Unit Unit Unit Unit)
      (view : U.S → AsyncExecutorState 0) (op : U.Arg → AsyncExecutorOp)
      (reply : U.Ergebnis → AsyncExecutorReply),
      view U.start = AsyncExecutorState.start 0 ∧
      (∀ before argument result after, U.spezifikation before argument result after →
        (view before).step (op argument) = (reply result, view after)) ∧
      SimPflichten U.einheit ∧ LockFreeFamilienAussage U ∧
      (∀ (run : Lauf U.einheit), Laeufe U.einheit run → ∀ tick entry,
        (U.sicht.lesen (run.zeit.spur tick)).bind LockFreeTakt.punkt = some entry →
        ∃ context choice spur form, run.zeit.spur tick = some (.kontext context choice, spur) ∧
          U.einheit.system.kopf (run.zeit.zustand tick) context = some form ∧ U.mitglied form) := by
  obtain ⟨E, pflicht, _⟩ := fortschritt_erfuellbar
  let U : LockFreeEinheit Unit Unit Unit Unit Bool Unit Unit Unit Unit :=
    ⟨E, PUnit, AsyncExecutorOp, AsyncExecutorReply, AsyncExecutorState 0,
      fun _ => False,
      ⟨fun _ => none, rfl, fun _ _ => rfl⟩,
      fun _ => AsyncExecutorState.start 0, AsyncExecutorState.start 0,
      fun before argument result after => before.step argument = (result, after)⟩
  refine ⟨U, id, id, id, rfl, ?_, pflicht, ?_, ?_⟩
  · intro before argument result after specific
    exact specific
  · constructor
    · intro f member
      cases member
    · intro η valid
      constructor
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro id x y t u ht
          change none = some (id, x) at ht
          cases ht
        · intro id x y r s t u ht
          change none = some (id, x, r) at ht
          cases ht
        · intro id r s t u ht
          change none = some (id, r) at ht
          cases ht
        · intro id x r t ht
          change none = some (id, x, r) at ht
          cases ht
        · intro id r t ht
          change none = some (id, r) at ht
          cases ht
      · dsimp only [LockFreeAbsTreue, U]
        exact ⟨rfl, fun _ => rfl⟩
  · intro run valid tick entry commit
    change none = some entry at commit
    cases commit

end Gabbro.Core.Ast.Semantik
