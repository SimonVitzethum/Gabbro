module

public import Core.Ast.Semantik.Runtime.Faden.Async.ExecutorSourceUnit

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I

/-- The declared commit instructions belong to the elaborated code, and
    every decoded commit in the canonical unit actually executes one of them. -/
def AsyncExecutorCommitRulesAussage (u : AsyncExecutorUnit capacity) : Prop :=
  SimPflichten u.sourceMachine ∧
    (∀ b ∈ u.commitInstructions, b ∈ u.program.code ∧ RegelSimulation u.sourceMachine b) ∧
    ∀ (run : I.Lauf u.sourceMachine), I.Laeufe u.sourceMachine run → ∀ tick entry,
      u.readCommit (run.zeit.spur tick) = some entry →
      ∃ context choice spur form, run.zeit.spur tick = some (.kontext context choice, spur) ∧
        u.sourceMachine.system.kopf (run.zeit.zustand tick) context = some form ∧
        form ∈ u.commitInstructions

/-- A finite prefix starts at load or immediately after a crash. Its final
    state still belongs to its initial epoch. The enclosing run is unrestricted. -/
def AsyncExecutorEpochPrefix (u : AsyncExecutorUnit capacity) (run : I.Lauf u.sourceMachine)
    (start length : Nat) : Prop :=
  (start = 0 ∨ ∃ tick, start = tick + 1 ∧ AbsturzAngeboten u.sourceMachine.katalog run.hw tick) ∧
    (run.zeit.zustand start).epoche = (run.zeit.zustand (start + length)).epoche

/-- Restrict an effect history to a finite prefix starting at an epoch boundary. -/
def AsyncExecutorUnit.prefixHistory (u : AsyncExecutorUnit capacity)
    (trace : Nat → Option (SchrittWahl PUnit × SchrittSpur Zelle Int))
    (start length : Nat) : Nat → Option (LockFreeTakt Nat AsyncExecutorOp AsyncExecutorReply) :=
  fun offset => if offset < length then u.sight.lesen (trace (start + offset)) else none

/-- The same task is claimed, woken, parked, admitted and claimed again within
    one epoch. Epoch observations may be absent for a partial concrete run. -/
def AsyncExecutorReplay (trace : AsyncExecutorTrace) (epochAt : Nat → Option Nat) : Prop :=
  ∃ first wake parked admitted again task worker nextWorker epoch,
    first < wake ∧ wake < parked ∧ parked < admitted ∧ admitted < again ∧
    epochAt first = some epoch ∧ epochAt (again + 1) = some epoch ∧
    trace first = some (.take worker, .task task) ∧
    trace wake = some (.wake task, .accepted) ∧
    trace parked = some (.returnPoll worker .pending, .task task) ∧
    trace admitted = some (.schedule task, .accepted) ∧
    trace again = some (.take nextWorker, .task task)

/-- Exhibit the wake race in a valid execution of the same canonical unit. -/
def AsyncExecutorConcreteReplayAussage (u : AsyncExecutorUnit capacity) : Prop :=
  ∃ (environment : Katalog.Umgebung) (run : Maschine.Lauf u.sourceMachine),
    Maschine.Laeufe u.sourceMachine environment run ∧
    AsyncExecutorReplay (u.commits run.zeit.spur) (fun tick => (run.zeit.zustand tick).map Zustand.epoche)

/-- The deployed unit supplies actual commit rules and the executor transition
    equation at load, ordinary ticks and restart. Every epoch prefix of a
    matched concrete run linearises from an empty executor. The same unit
    executes the wake-during-poll replay at real concrete cuts. -/
def AsyncExecutorLibraryAussage (u : AsyncExecutorUnit capacity) : Prop :=
  Annahme.Quelle.Lokal u.sourceMachine ∧
    AsyncExecutorCommitRulesAussage u ∧ AsyncExecutorEpochStepsAussage u ∧
    (∀ (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine),
      I.Laeufe u.sourceMachine ideal → Laufabgleich concrete ideal → ∀ start length,
      AsyncExecutorEpochPrefix u ideal start length →
      LockFreeLinearisiert (u.prefixHistory concrete.zeit.spur start length)
        (AsyncExecutorState.start capacity) (fun before op reply after => before.step op = (reply, after))) ∧
    ∃ (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine),
      I.Laeufe u.sourceMachine ideal ∧ Maschine.Laeufe u.sourceMachine ideal.umgebung concrete ∧
      Laufabgleich concrete ideal ∧
      AsyncExecutorReplay (u.commits ideal.zeit.spur) (fun tick => some (ideal.zeit.zustand tick).epoche)

/-- The universal commit duties and the concrete replay concern one
    executable unit. -/
def AsyncExecutorLibraryErfuellbarAussage : Prop :=
  ∃ u : AsyncExecutorUnit 0,
    Annahme.Quelle.Lokal u.sourceMachine ∧
      AsyncExecutorCommitRulesAussage u ∧ AsyncExecutorEpochStepsAussage u ∧
      AsyncExecutorConcreteReplayAussage u

end Gabbro.Core.Ast.Semantik
