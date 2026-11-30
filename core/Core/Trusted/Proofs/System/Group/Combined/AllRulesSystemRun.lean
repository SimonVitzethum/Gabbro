module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesGuarantee
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Discharge.Init

/-
  The trace consequences for `allRules`: the six step properties now hold without any bundle
  premise, so `impl_refines_ref_allRules` suffices to turn a system run into a reference run with
  the corresponding pinned property. The race and budget consequences of `RaceBudget` still need
  their own step premises and are not consequences of the six properties.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- A run over the combined rules refines a memory-safe reference run. -/
def SystemRunMemorySafeAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.MemorySafe s.toRef steps

theorem systemRun_memorySafe_allRules : SystemRunMemorySafeAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_memorySafe allRules allRules_refines allRules_guarantee_memorySafe huses

/-- A run over the combined rules refines a toctou-free reference run. -/
def SystemRunToctouFreeAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.ToctouFree s.toRef steps

theorem systemRun_toctouFree_allRules : SystemRunToctouFreeAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_toctouFree allRules allRules_refines allRules_guarantee_toctouFree huses

/-- A run over the combined rules refines a leak-free reference run. -/
def SystemRunLeakFreeAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.LeakFree s.toRef steps

theorem systemRun_leakFree_allRules : SystemRunLeakFreeAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_leakFree allRules allRules_refines allRules_guarantee_leakFree huses

/-- A run over the combined rules refines a no-down-flow reference run. -/
def SystemRunNoDownFlowAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.NoDownFlow s.toRef steps

theorem systemRun_noDownFlow_allRules : SystemRunNoDownFlowAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_noDownFlow allRules allRules_refines allRules_guarantee_noDownFlow huses

/-- A run over the combined rules refines a confinement reference run. -/
def SystemRunConfinementAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.Confinement s.toRef steps

theorem systemRun_confinement_allRules : SystemRunConfinementAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_confinement allRules allRules_refines allRules_guarantee_confinement huses

/-- A run over the combined rules refines an erasing reference run. -/
def SystemRunErasureAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.Erasure s.toRef steps

theorem systemRun_erasure_allRules : SystemRunErasureAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_erasure allRules allRules_refines allRules_guarantee_erasure huses

end Gabbro.Core.Base.Impl
