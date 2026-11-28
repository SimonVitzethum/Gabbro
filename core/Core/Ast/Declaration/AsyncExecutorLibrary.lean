module
public import Core.Ast.Declaration.AsyncExecutorProgress
public import Core.Verfeinerung.Abnahme.LockFree

@[expose] public section
namespace Gabbro.Core.Ast.Semantik

open Maschine.I

variable {L Loc Value Space Local Stop Condition Choice Form : Type} [DecidableEq L]
variable {capacity : Nat}

/-- Decode only the abstract operation committed at a B20 linearisation
    point. Invocations and replies without a commit do not advance the
    sequential executor. -/
def asyncExecutorCommitTrace (U : LockFreeEinheit L Loc Value Space Local Stop Condition Choice Form)
    (op : U.Arg → AsyncExecutorOp) (reply : U.Ergebnis → AsyncExecutorReply)
    (run : Lauf U.einheit) : AsyncExecutorTrace := fun tick =>
  ((U.sicht.lesen (run.zeit.spur tick)).bind LockFreeTakt.punkt).map
    fun (_, argument, result) => (op argument, reply result)

/-- Open S8/B20 library duty. The binding must name the actual Gabbro
    executor unit, its atomics, decoded commit points and abstraction of
    the concrete ring, notifications and worker slots. A slot publication
    commits a spawn or admission only after its payload is visible. A
    successful worker claim consumes the published head. Wake and poll return
    must commit against the same notification state so a racing wake cannot
    be overwritten. Timer and readiness bindings must generate the wake for
    the same task identity. Full and empty responses leave the state
    unchanged. Connect these commits to the B20 simulation and history
    duties. Each decoded commit must come from a certified member rule.
    In a matched concrete execution, a wake during a poll must occur
    together with a subsequent second poll of that task.
    The scheduling trace then follows by composing B20's per-cut
    abstraction with the executor transition equation.
    Future ownership, the Ready result handoff and `blockOn` need their
    source-level transfers in addition to these scheduling events. -/
def AsyncExecutorLibraryAussage (U : LockFreeEinheit L Loc Value Space Local Stop Condition Choice Form)
    (view : U.S → AsyncExecutorState capacity) (op : U.Arg → AsyncExecutorOp)
    (reply : U.Ergebnis → AsyncExecutorReply) : Prop :=
  view U.start = AsyncExecutorState.start capacity ∧
    (∀ before argument result after, U.spezifikation before argument result after →
      (view before).step (op argument) = (reply result, view after)) ∧
    SimPflichten U.einheit ∧ LockFreeFamilienAussage U ∧
    (∀ (run : Lauf U.einheit), Laeufe U.einheit run → ∀ tick entry,
      (U.sicht.lesen (run.zeit.spur tick)).bind LockFreeTakt.punkt = some entry →
      ∃ context choice spur form, run.zeit.spur tick = some (.kontext context choice, spur) ∧
        U.einheit.system.kopf (run.zeit.zustand tick) context = some form ∧ U.mitglied form) ∧
    ∃ (run : Lauf U.einheit) (concrete : Maschine.Lauf U.einheit),
      Laeufe U.einheit run ∧ Maschine.Laeufe U.einheit run.umgebung concrete ∧
      Laufabgleich concrete run ∧
      let trace := asyncExecutorCommitTrace U op reply run
      ∃ first wake parked admitted again task worker nextWorker,
        first < wake ∧ wake < parked ∧ parked < admitted ∧ admitted < again ∧
        trace first = some (.take worker, .task task) ∧
        trace wake = some (.wake task, .accepted) ∧
        trace parked = some (.returnPoll worker .pending, .task task) ∧
        trace admitted = some (.schedule task, .accepted) ∧
        trace again = some (.take nextWorker, .task task)

end Gabbro.Core.Ast.Semantik
