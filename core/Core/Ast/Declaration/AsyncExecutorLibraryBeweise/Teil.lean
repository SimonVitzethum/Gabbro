module
public import Core.Ast.Declaration.AsyncExecutorLibrary
public import Core.Verfeinerung.Erfuellbar

set_option maxHeartbeats 500000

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
      have idle : s₅.worker 1 = none := by rfl
      have count : s₅.queue.count = 1 := by rfl
      have phase : s₅.phase 0 = .queued := by rfl
      have popped : s₅.queue.pop = some (0, (s₅.queue.pop).getD s₅.queue) := by rfl
      simp only [AsyncExecutorState.step, idle, popped, phase]
    · rfl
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
