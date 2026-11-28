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

theorem AsyncExecutorUnit.sourcePersistence (u : AsyncExecutorUnit capacity) :
    u.sourceMachine.katalog.enthaelt .persistence := by
  change Zeile.persistence ∈ u.platform.zeilen
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- The filtered machine cannot be the implementation bound to this source
    fragment on any of the three standard platforms. -/
theorem AsyncExecutorUnit.filtered_ne_sourceMachine (u : AsyncExecutorUnit capacity) :
    u.machine ≠ u.sourceMachine := by
  intro same
  exact u.catalogue.2 (same.symm ▸ u.sourcePersistence)

theorem AsyncExecutorUnit.sourceSimulation (u : AsyncExecutorUnit capacity) :
    I.SimPflichten u.sourceMachine :=
  (u.program.simBasis u.platform).mit_formen (sim_formen u.program u.platform)

/-- A crash is visible on the real trace, advances the epoch and never
    decodes as a scheduler commit. -/
theorem AsyncExecutorUnit.sourceCrash (u : AsyncExecutorUnit capacity)
    (run : I.Lauf u.sourceMachine) (tick : Nat)
    (offered : AbsturzAngeboten u.sourceMachine.katalog run.hw tick) :
    run.zeit.spur tick = some (.absturz, absturzSpur) ∧
      (run.zeit.zustand (tick + 1)).epoche = tick + 1 ∧
      u.readCommit (run.zeit.spur tick) = none := by
  obtain ⟨label, crash⟩ := I.absturz_am_schnitt u.sourceMachine run offered
  exact ⟨label, crash.neustart.2.2.2.2.2.2.1,
    (congrArg u.readCommit label).trans u.crash_not_commit⟩

/-- The source catalogue admits a crash at every requested cut. This uses
    the catalogue's fair reference histories with the ordinary restart rule. -/
theorem AsyncExecutorUnit.sourceCrash_erfuellbar (u : AsyncExecutorUnit capacity)
    (image : u.sourceMachine.bild.gueltig u.sourceMachine.katalog.plattform.ziel) (tick : Nat) :
    ∃ run : I.Lauf u.sourceMachine, I.Laeufe u.sourceMachine run ∧
      run.zeit.spur tick = some (.absturz, absturzSpur) ∧
      (run.zeit.zustand (tick + 1)).epoche = tick + 1 ∧
      u.readCommit (run.zeit.spur tick) = none := by
  obtain ⟨environment, hw, hardware, fair⟩ :=
    katalog_nichtLeer u.sourceMachine.katalog u.platform.katalog_wohlgeformt
  obtain ⟨start, admitted, empty⟩ := zulStart_leer_erfuellbar hardware image
  obtain ⟨crashing, crashingFair, crash⟩ :=
    fairer_absturz_erfuellbar fair u.sourcePersistence tick
  obtain ⟨run, valid, _, sameHardware⟩ := I.lauf_mit_hw u.sourceMachine
    crashingFair.hardware admitted crashingFair.konform (startRegionVoll_leer _ empty)
  exact ⟨run, valid, u.sourceCrash run tick (sameHardware.symm ▸ crash)⟩

end Gabbro.Core.Ast.Semantik
