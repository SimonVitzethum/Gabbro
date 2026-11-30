module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesALockDiscipline
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesADevicePhase
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesACrashConsistent
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines

/-
  The trace consequences for the three provable agent-A guarantees: each step property now holds
  without any bundle premise, so `allRules_refines` suffices to turn a system run into a reference
<<<<<<< HEAD
  run with the corresponding pinned property. Answer provenance and being active have no such
  consequence: their step claims are refuted by the counterexample of `AllRulesAActiveOnly`.
=======
  run with the corresponding pinned property. Answer provenance has no such consequence: its step
  claim is refuted by the counterexample of `AllRulesAAskProvenance`. Being active follows from
  the scheduler gate instead of the rules; see `AllRulesAGate`.
>>>>>>> buildserver/agent/active-gate
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The generic run consequence for lock discipline. -/
def SystemRunLockDisciplineAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.lockDisciplineAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.LockDiscipline s.toRef steps

theorem systemRun_lockDiscipline : SystemRunLockDisciplineAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.lockDisciplineAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.LockDiscipline] using hs

/-- A run over the combined rules refines a lock-disciplined reference run. -/
def SystemRunLockDisciplineAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.LockDiscipline s.toRef steps

theorem systemRun_lockDiscipline_allRules : SystemRunLockDisciplineAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_lockDiscipline allRules allRules_refines allRules_guarantee_lockDiscipline huses

/-- A run over the combined rules refines a device-phase reference run. -/
def SystemRunDevicePhaseAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.DevicePhase s.toRef steps

/-- The generic run consequence for device-phase discipline. -/
def SystemRunDevicePhaseAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.devicePhaseAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.DevicePhase s.toRef steps

theorem systemRun_devicePhase : SystemRunDevicePhaseAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.devicePhaseAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.DevicePhase] using hs

theorem systemRun_devicePhase_allRules : SystemRunDevicePhaseAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_devicePhase allRules allRules_refines allRules_guarantee_devicePhase huses

/-- A run over the combined rules refines a crash-consistent reference run. -/
def SystemRunCrashConsistentAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.CrashConsistent s.toRef steps

/-- The generic run consequence for crash consistency. -/
def SystemRunCrashConsistentAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.crashConsistentAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.CrashConsistent s.toRef steps

theorem systemRun_crashConsistent : SystemRunCrashConsistentAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.crashConsistentAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.CrashConsistent] using hs

theorem systemRun_crashConsistent_allRules : SystemRunCrashConsistentAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_crashConsistent allRules allRules_refines allRules_guarantee_crashConsistent huses

end Gabbro.Core.Base.Impl
