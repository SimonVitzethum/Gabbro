module

public import Core.Annahme.Quellbindung
public import Core.Ast.Semantik.Runtime.Faden.Async.Publication
public import Core.Verfeinerung.Formen.Abdeckung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

/-- Executor guarantees for source programs use the whole elaborated unit.
    The catalogue, load, restart, and ordinary instruction rules come from
    the same fragment as the source acceptance proof. -/
def AsyncExecutorUnit.sourceMachine (u : AsyncExecutorUnit capacity) : Einheit :=
  u.program.einheit u.platform

theorem AsyncExecutorUnit.sourceBinding (u : AsyncExecutorUnit capacity) :
    Annahme.Quelle.Implementierungsbindung u.sourceMachine u.program u.platform :=
  rfl

theorem AsyncExecutorUnit.sourceAccepted_iff (u : AsyncExecutorUnit capacity)
    (origin : Annahme.Quelle.FragmentHerkunft u.platform u.program) :
    Annahme.Quelle.Akzeptiert u.sourceMachine ↔ Annahme.Akzeptiert u.sourceMachine :=
  Annahme.Quelle.akzeptiert_fragment_iff u.platform origin

private theorem platformPersistence (platform : Plattform) :
    platform.katalog.enthaelt .persistence := by
  change Zeile.persistence ∈ platform.zeilen
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem AsyncExecutorUnit.sourcePersistence (u : AsyncExecutorUnit capacity) :
    u.sourceMachine.katalog.enthaelt .persistence :=
  platformPersistence u.platform

/-- The filtered machine cannot be the implementation bound to this source
    fragment on any of the three standard platforms. -/
theorem AsyncExecutorUnit.filtered_ne_sourceMachine (u : AsyncExecutorUnit capacity) :
    u.machine ≠ u.sourceMachine := by
  intro same
  exact u.catalogue.2 (same.symm ▸ u.sourcePersistence)

/-- Source acceptance cannot recover the missing row by choosing a different
    fragment or standard platform. -/
theorem AsyncExecutorUnit.filtered_not_lokal (u : AsyncExecutorUnit capacity) :
    ¬ Annahme.Quelle.Lokal u.machine := by
  rintro ⟨_, platform, program, _, _, binding⟩
  change u.machine = program.einheit platform at binding
  have persistence : (program.einheit platform).katalog.enthaelt .persistence := platformPersistence platform
  exact u.catalogue.2 (binding.symm ▸ persistence)

theorem AsyncExecutorUnit.sourceSimulation (u : AsyncExecutorUnit capacity) :
    I.SimPflichten u.sourceMachine :=
  (u.program.simBasis u.platform).mit_formen (sim_formen u.program u.platform)

/-- Volatile executor state is interpreted from the source unit's specified
    restart frame. The canonical restart constructs that frame independently
    of the retained durable bytes. -/
def AsyncExecutorUnit.sourceRestartLocal (u : AsyncExecutorUnit capacity) : AsyncExecutorLocal capacity :=
  let w := u.sourceMachine.einrichtung.wiederanlauf
  u.readLocal (w.verwerfen ((w.daten (fun _ => 0)).lokal u.executor))

/-- A crash is visible on the real trace, advances the epoch and never
    decodes as a scheduler commit. -/
theorem AsyncExecutorUnit.sourceCrash (u : AsyncExecutorUnit capacity)
    (run : I.Lauf u.sourceMachine) (tick : Nat)
    (offered : AbsturzAngeboten u.sourceMachine.katalog run.hw tick) :
    run.zeit.spur tick = some (.absturz, absturzSpur) ∧
      (run.zeit.zustand (tick + 1)).epoche = tick + 1 ∧
      u.localState (run.zeit.zustand (tick + 1)) = u.sourceRestartLocal ∧
      u.readCommit (run.zeit.spur tick) = none := by
  obtain ⟨label, crash⟩ := I.absturz_am_schnitt u.sourceMachine run offered
  refine ⟨label, crash.neustart.2.2.2.2.2.2.1, ?_, (congrArg u.readCommit label).trans u.crash_not_commit⟩
  rw [crash.genau.2]
  rfl

/-- The source catalogue admits a crash at every requested cut. This uses
    the catalogue's fair reference histories and the whole-unit simulation. -/
theorem AsyncExecutorUnit.sourceCrash_erfuellbar (u : AsyncExecutorUnit capacity)
    (image : u.sourceMachine.bild.gueltig u.sourceMachine.katalog.plattform.ziel) (tick : Nat) :
    ∃ (ideal : I.Lauf u.sourceMachine) (concrete : Maschine.Lauf u.sourceMachine),
      I.Laeufe u.sourceMachine ideal ∧ Maschine.Laeufe u.sourceMachine ideal.umgebung concrete ∧
      I.Laufabgleich concrete ideal ∧ concrete.zeit.spur tick = some (.absturz, absturzSpur) ∧
      ideal.zeit.spur tick = some (.absturz, absturzSpur) ∧
      (ideal.zeit.zustand (tick + 1)).epoche = tick + 1 ∧
      u.localState (ideal.zeit.zustand (tick + 1)) = u.sourceRestartLocal ∧
      u.readCommit (ideal.zeit.spur tick) = none := by
  obtain ⟨environment, hw, hardware, fair⟩ :=
    katalog_nichtLeer u.sourceMachine.katalog u.platform.katalog_wohlgeformt
  obtain ⟨start, admitted, empty⟩ := zulStart_leer_erfuellbar hardware image
  obtain ⟨crashing, crashingFair, crash⟩ :=
    fairer_absturz_erfuellbar fair u.sourcePersistence tick
  obtain ⟨concrete, valid, _, sameHardware⟩ :=
    Maschine.fairer_lauf u.sourceMachine admitted crashingFair (startRegionVoll_leer _ empty)
  obtain ⟨ideal, idealValid, matched, _, environmentEq⟩ :=
    I.laufabgleich u.sourceSimulation.abgleich valid valid.start_erlaubt
  obtain ⟨_, atCut, _⟩ := matched.zustand tick
  obtain ⟨_, concreteCrash, _, _⟩ := Maschine.absturz_am_schnitt atCut (sameHardware.symm ▸ crash)
  have idealCrash := u.sourceCrash ideal tick ((matched.hardware.trans sameHardware).symm ▸ crash)
  exact ⟨ideal, concrete, idealValid, environmentEq.symm ▸ valid, matched, concreteCrash, idealCrash⟩

/-- Commit serials belong to one epoch. The epoch is read from the state at
    the actual cut, so reusing a serial after restart cannot alias a commit
    from the interrupted run. -/
def AsyncExecutorUnit.readCommitInEpoch (u : AsyncExecutorUnit capacity)
    (epoch : Nat) (event : Option (SchrittWahl PUnit × SchrittSpur Zelle Int)) :
    Option ((Nat × Nat) × AsyncExecutorOp × AsyncExecutorReply) :=
  (u.readCommit event).map fun (id, op, reply) => ((epoch, id), op, reply)

theorem AsyncExecutorUnit.sourceCommitMatches (u : AsyncExecutorUnit capacity)
    {ideal : I.Lauf u.sourceMachine} {concrete : Maschine.Lauf u.sourceMachine}
    (matched : I.Laufabgleich concrete ideal) (tick : Nat) :
    (concrete.zeit.zustand tick).bind
        (fun before => u.readCommitInEpoch before.epoche (concrete.zeit.spur tick)) =
      u.readCommitInEpoch (ideal.zeit.zustand tick).epoche (ideal.zeit.spur tick) := by
  obtain ⟨before, state, agrees, _⟩ := matched.zustand tick
  change { before with lokal := (ideal.zeit.zustand tick).lokal } = _ at agrees
  have epoch := congrArg (fun (s : Zustand) => s.epoche) agrees
  change before.epoche = (ideal.zeit.zustand tick).epoche at epoch
  have commit : u.readCommit (concrete.zeit.spur tick) = u.readCommit (ideal.zeit.spur tick) := by
    rw [← u.decodedPoint, ← u.decodedPoint, matched.effekte u.sight tick]
  simp only [state, Option.bind_some, readCommitInEpoch, epoch, commit]

/-- Serial and scheduler state obligations start with an empty executor at
    load and restart. Ordinary ticks must satisfy the same object transition
    in every epoch. A crash clears the volatile interpretation and cannot
    publish a commit. -/
def AsyncExecutorEpochStepsAussage (u : AsyncExecutorUnit capacity) : Prop :=
  let empty : AsyncExecutorLocal capacity := ⟨AsyncExecutorState.start capacity, 0⟩
  ∀ (run : I.Lauf u.sourceMachine), I.Laeufe u.sourceMachine run →
    u.localState (run.zeit.zustand 0) = empty ∧
    ∀ tick,
      let before := run.zeit.zustand tick
      let after := run.zeit.zustand (tick + 1)
      match u.readCommit (run.zeit.spur tick) with
      | none =>
        if (run.hw.angebot tick).crash then
          u.localState after = empty
        else u.localState after = u.localState before
      | some (id, op, reply) =>
        ¬ AbsturzAngeboten u.sourceMachine.katalog run.hw tick ∧
        id = (u.localState before).nextCommit ∧
        (u.localState after).nextCommit = (u.localState before).nextCommit + 1 ∧
        (u.localState before).scheduler.step op = (reply, (u.localState after).scheduler)

/-- If the source fragment implements the tick obligations, its actual crash
    step resets the volatile object and enters a fresh epoch. -/
theorem AsyncExecutorUnit.epochSteps_restart (u : AsyncExecutorUnit capacity)
    (steps : AsyncExecutorEpochStepsAussage u) (run : I.Lauf u.sourceMachine)
    (valid : I.Laeufe u.sourceMachine run) (tick : Nat)
    (offered : AbsturzAngeboten u.sourceMachine.katalog run.hw tick) :
    (run.zeit.zustand (tick + 1)).epoche = tick + 1 ∧
      u.localState (run.zeit.zustand (tick + 1)) = ⟨AsyncExecutorState.start capacity, 0⟩ := by
  obtain ⟨_, epoch, _, noCommit⟩ := u.sourceCrash run tick offered
  refine ⟨epoch, ?_⟩
  have changeAt := (steps run valid).2 tick
  simpa only [noCommit, if_pos offered.2] using changeAt

/-- An executor that discharges the epoch step obligations commits each
    serial at most once in an epoch. Combined with the epoch-qualified
    observation, this gives uniqueness across restarts as well. -/
theorem AsyncExecutorUnit.epochSerial_unique (u : AsyncExecutorUnit capacity)
    (steps : AsyncExecutorEpochStepsAussage u) {run : I.Lauf u.sourceMachine}
    (valid : I.Laeufe u.sourceMachine run) {a b id : Nat} (ordered : a ≤ b)
    (sameEpoch : (run.zeit.zustand a).epoche = (run.zeit.zustand b).epoche)
    {opA opB : AsyncExecutorOp} {replyA replyB : AsyncExecutorReply}
    (seenA : u.readCommit (run.zeit.spur a) = some (id, opA, replyA))
    (seenB : u.readCommit (run.zeit.spur b) = some (id, opB, replyB)) : a = b := by
  let serial (tick : Nat) := (u.localState (run.zeit.zustand tick)).nextCommit
  have moves (tick number op reply)
      (seen : u.readCommit (run.zeit.spur tick) = some (number, op, reply)) :
      number = serial tick ∧ serial (tick + 1) = serial tick + 1 := by
    have law := (steps run valid).2 tick
    simp only [seen] at law
    exact ⟨law.2.1, law.2.2.1⟩
  have grows (tick : Nat) (low : a ≤ tick) (high : tick < b) : serial tick ≤ serial (tick + 1) := by
    cases seen : u.readCommit (run.zeit.spur tick) with
    | none =>
      have intact : (run.hw.angebot tick).crash ≠ true :=
        fun occurred => I.absturzfrei_in_epoche valid sameEpoch low high ⟨u.sourcePersistence, occurred⟩
      have law := (steps run valid).2 tick
      have stable : u.localState (run.zeit.zustand (tick + 1)) = u.localState (run.zeit.zustand tick) := by
        simpa only [seen, if_neg intact] using law
      exact Nat.le_of_eq (congrArg AsyncExecutorLocal.nextCommit stable).symm
    | some point =>
      obtain ⟨number, op, reply⟩ := point
      rw [(moves tick number op reply seen).2]
      exact Nat.le_succ _
  by_contra different
  have earlier : a < b := Nat.lt_of_le_of_ne ordered different
  have between (cut : Nat) (lower : a + 1 ≤ cut) (upper : cut ≤ b) : serial (a + 1) ≤ serial cut := by
    induction cut, lower using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ cut lower ih =>
      exact (ih (Nat.le_of_succ_le upper)).trans (grows cut ((Nat.le_succ a).trans lower) upper)
  have strict : serial a < serial b := by
    change serial a + 1 ≤ serial b
    rw [← (moves a id opA replyA seenA).2]
    exact between b earlier (Nat.le_refl _)
  exact (Nat.ne_of_lt strict) ((moves a id opA replyA seenA).1.symm.trans (moves b id opB replyB seenB).1)

end Gabbro.Core.Ast.Semantik
