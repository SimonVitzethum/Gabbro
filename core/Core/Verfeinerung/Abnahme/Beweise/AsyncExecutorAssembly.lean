module

public import Core.Ast.Semantik.Runtime.Faden.Async.ExecutorUnit

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine.I

/-- The executable scheduler installs the empty ring at the canonical start.
    A tick preserves the selected local object and serial, or commits exactly
    the operation its atomic update reports and increments the serial. -/
def AsyncExecutorCommitStepsAussage (u : AsyncExecutorUnit capacity) : Prop :=
  ∀ (run : Lauf u.machine), Laeufe u.machine run →
    (u.localState (run.zeit.zustand 0)).scheduler = AsyncExecutorState.start capacity ∧
    (u.localState (run.zeit.zustand 0)).nextCommit = 0 ∧
    ∀ t,
      let before := u.localState (run.zeit.zustand t)
      let after := u.localState (run.zeit.zustand (t + 1))
      match u.readCommit (run.zeit.spur t) with
      | none => after = before
      | some (id, op, reply) => id = before.nextCommit ∧
          after.nextCommit = before.nextCommit + 1 ∧
          before.scheduler.step op = (reply, after.scheduler)

/-- The declared commit instructions are actual code, obey the refinement
    duties and account for every decoded commit in every ideal run. -/
def AsyncExecutorCommitRulesAussage (u : AsyncExecutorUnit capacity) : Prop :=
  SimPflichten u.machine ∧
    (∀ b ∈ u.commitInstructions, b ∈ u.program.code ∧ RegelSimulation u.machine b) ∧
    ∀ (run : Lauf u.machine), Laeufe u.machine run → ∀ tick entry,
      u.readCommit (run.zeit.spur tick) = some entry →
      ∃ context choice spur form, run.zeit.spur tick = some (.kontext context choice, spur) ∧
        u.machine.system.kopf (run.zeit.zustand tick) context = some form ∧
        form ∈ u.commitInstructions

/-- The same task is claimed, woken while polling, parked, admitted again
    and taken by a worker for another poll. -/
def AsyncExecutorReplay (trace : AsyncExecutorTrace) : Prop :=
  ∃ first wake parked admitted again task worker nextWorker,
    first < wake ∧ wake < parked ∧ parked < admitted ∧ admitted < again ∧
    trace first = some (.take worker, .task task) ∧
    trace wake = some (.wake task, .accepted) ∧
    trace parked = some (.returnPoll worker .pending, .task task) ∧
    trace admitted = some (.schedule task, .accepted) ∧
    trace again = some (.take nextWorker, .task task)

/-- Exhibit the wake race in the actual implementation, starting from a
    catalogue-admissible load. Simulation will transfer this trace to I. -/
def AsyncExecutorConcreteReplayAussage (u : AsyncExecutorUnit capacity) : Prop :=
  ∃ (environment : Katalog.Umgebung) (run : Maschine.Lauf u.machine),
    Maschine.Laeufe u.machine environment run ∧ AsyncExecutorReplay (u.commits run.zeit.spur)

/-- A single executable unit must meet the universal rule and state duties
    and actually execute the race that tests them. -/
def AsyncExecutorLibraryErfuellbarAussage : Prop :=
  ∃ u : AsyncExecutorUnit 0,
    AsyncExecutorCommitRulesAussage u ∧ AsyncExecutorCommitStepsAussage u ∧
      AsyncExecutorConcreteReplayAussage u

theorem AsyncExecutorUnit.decodedPoint (u : AsyncExecutorUnit capacity) (event) :
    ((u.sight.lesen event).bind LockFreeTakt.punkt) = u.readCommit event := by
  cases cut : u.readCommit event with
  | none => simp only [sight, cut, Option.map_none, Option.bind_none]
  | some commit =>
    obtain ⟨id, op, reply⟩ := commit
    simp only [sight, cut, Option.map_some, Option.bind_some]

private theorem commitHistory (u : AsyncExecutorUnit capacity) (steps : AsyncExecutorCommitStepsAussage u)
    (run : Lauf u.machine) (valid : Laeufe u.machine run) :
    LockFreeTakte (fun t => u.sight.lesen (run.zeit.spur t)) ∧ LockFreeAbsTreue u.library run := by
  obtain ⟨initial, _, step⟩ := steps run valid
  let serial := fun t => (u.localState (run.zeit.zustand t)).nextCommit
  let commit := fun t => u.readCommit (run.zeit.spur t)
  have advances (t id op reply) (seen : commit t = some (id, op, reply)) :
      id = serial t ∧ serial (t + 1) = serial t + 1 ∧
      (u.localState (run.zeit.zustand t)).scheduler.step op =
        (reply, (u.localState (run.zeit.zustand (t + 1))).scheduler) := by
    have law := step t
    change (match commit t with
      | none => _
      | some (id, op, reply) => id = serial t ∧ serial (t + 1) = serial t + 1 ∧ _) at law
    rw [seen] at law
    exact law
  have silent (t) (seen : commit t = none) :
      u.localState (run.zeit.zustand (t + 1)) = u.localState (run.zeit.zustand t) := by
    have law := step t
    dsimp only at law
    change u.readCommit (run.zeit.spur t) = none at seen
    rw [seen] at law
    exact law
  have increasing (t) : serial t ≤ serial (t + 1) := by
    cases cut : commit t with
    | none => exact Nat.le_of_eq (congrArg AsyncExecutorLocal.nextCommit (silent t cut)).symm
    | some point =>
      obtain ⟨id, op, reply⟩ := point
      rw [(advances t id op reply cut).2.1]
      exact Nat.le_succ _
  have order {a b : Nat} (before : a ≤ b) : serial a ≤ serial b := by
    induction before with
    | refl => exact Nat.le_refl _
    | step _ ih => exact ih.trans (increasing _)
  have unique (id x y r s t v) (first : commit t = some (id, x, r))
      (second : commit v = some (id, y, s)) : t = v := by
    have strict (a b x y r s) (ha : commit a = some (id, x, r))
        (hb : commit b = some (id, y, s)) (earlier : a < b) : False := by
      obtain ⟨firstSerial, grows, _⟩ := advances a id x r ha
      have secondSerial := (advances b id y s hb).1
      have larger : serial a < serial b := by
        change serial a + 1 ≤ serial b
        rw [← grows]
        exact order earlier
      exact (Nat.ne_of_lt larger) (firstSerial.symm.trans secondSerial)
    rcases Nat.lt_trichotomy t v with earlier | equal | later
    · exact (strict t v x y r s first second earlier).elim
    · exact equal
    · exact (strict v t y x s r second first later).elim
  have invoked {t id x} (seen : (u.sight.lesen (run.zeit.spur t)).bind LockFreeTakt.aufruf =
      some (id, x)) : ∃ r, commit t = some (id, x, r) := by
    change ((commit t).map _).bind LockFreeTakt.aufruf = some (id, x) at seen
    cases cut : commit t with
    | none => rw [cut] at seen; cases seen
    | some point =>
      obtain ⟨key, op, r⟩ := point
      rw [cut] at seen
      cases seen
      exact ⟨r, rfl⟩
  have returned {t id r} (seen : (u.sight.lesen (run.zeit.spur t)).bind LockFreeTakt.antwort =
      some (id, r)) : ∃ x, commit t = some (id, x, r) := by
    change ((commit t).map _).bind LockFreeTakt.antwort = some (id, r) at seen
    cases cut : commit t with
    | none => rw [cut] at seen; cases seen
    | some point =>
      obtain ⟨key, op, reply⟩ := point
      rw [cut] at seen
      cases seen
      exact ⟨op, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, initial, ?_⟩
  · intro id x y t v a b
    obtain ⟨r, first⟩ := invoked a
    obtain ⟨s, second⟩ := invoked b
    exact unique id x y r s t v first second
  · intro id x y r s t v a b
    rw [u.decodedPoint] at a b
    exact unique id x y r s t v a b
  · intro id r s t v a b
    obtain ⟨x, first⟩ := returned a
    obtain ⟨y, second⟩ := returned b
    exact unique id x y r s t v first second
  · intro id x r t seen
    rw [u.decodedPoint] at seen
    refine ⟨t, Nat.le_refl _, ?_⟩
    simp only [AsyncExecutorUnit.sight, seen, Option.map_some, Option.bind_some]
  · intro id r t seen
    obtain ⟨x, commitAt⟩ := returned seen
    exact ⟨x, t, Nat.le_refl _, (u.decodedPoint _).trans commitAt⟩
  · intro t
    dsimp only [AsyncExecutorUnit.library]
    rw [u.decodedPoint]
    cases cut : u.readCommit (run.zeit.spur t) with
    | none => exact congrArg AsyncExecutorLocal.scheduler (silent t cut)
    | some point =>
      obtain ⟨id, op, reply⟩ := point
      exact (advances t id op reply cut).2.2

theorem asyncExecutorLibrary (u : AsyncExecutorUnit capacity)
    (rules : AsyncExecutorCommitRulesAussage u) (steps : AsyncExecutorCommitStepsAussage u)
    (replay : AsyncExecutorConcreteReplayAussage u) :
    AsyncExecutorLibraryAussage u.library id id id := by
  refine ⟨rfl, fun _ _ _ _ spec => spec, rules.1,
    ⟨fun b member => (rules.2.1 b member).2, commitHistory u steps⟩, ?_, ?_⟩
  · intro run valid tick entry point
    change (u.sight.lesen (run.zeit.spur tick)).bind LockFreeTakt.punkt = some entry at point
    exact rules.2.2 run valid tick entry ((u.decodedPoint _).symm.trans point)
  · obtain ⟨environment, concrete, valid, pattern⟩ := replay
    obtain ⟨ideal, idealValid, matched, _, env⟩ := laufabgleich rules.1.abgleich valid valid.start_erlaubt
    refine ⟨ideal, concrete, idealValid, env.symm ▸ valid, matched, ?_⟩
    have same : asyncExecutorCommitTrace u.library id id ideal = u.commits concrete.zeit.spur := by
      funext tick
      change (((u.sight.lesen (ideal.zeit.spur tick)).bind LockFreeTakt.punkt).map
        fun (_, op, reply) => (op, reply)) = _
      rw [← matched.effekte u.sight tick, u.decodedPoint]
      rfl
    change AsyncExecutorReplay (asyncExecutorCommitTrace u.library id id ideal)
    rw [same]
    exact pattern

end Gabbro.Core.Ast.Semantik
