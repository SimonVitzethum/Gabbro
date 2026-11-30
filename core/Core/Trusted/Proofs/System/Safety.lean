module

public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Proofs.Ref.SimulationProofs
public import Core.Trusted.Proofs.System.Group.Aussagen
public import Core.Trusted.Properties

/-
  Consequences of the rule-level simulation for the guarantees of PERFECT-MODEL §2.2. Each trace
  guarantee is obtained from one premise over the group rules: only steps that fire carry the property,
  and invisible steps carry none. The run induction is the generic one of `Simulation`, so no second
  induction over system runs is needed here. Groups still at `noRule` contribute nothing, so an
  unproved group is a named premise and not a hidden assumption.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- A system run refines a reference run satisfying `MemorySafe`. -/
def SystemRunMemorySafeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.memorySafeAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.MemorySafe s.toRef steps

theorem systemRun_memorySafe : SystemRunMemorySafeAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.memorySafeAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.MemorySafe] using hs

/-- A system run refines a reference run satisfying `ToctouFree`. -/
def SystemRunToctouFreeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.toctouFreeAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.ToctouFree s.toRef steps

theorem systemRun_toctouFree : SystemRunToctouFreeAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.toctouFreeAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.ToctouFree] using hs

/-- A system run refines a reference run satisfying `LeakFree`. -/
def SystemRunLeakFreeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.leakFreeAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.LeakFree s.toRef steps

theorem systemRun_leakFree : SystemRunLeakFreeAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.leakFreeAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.LeakFree] using hs

/-- A system run refines a reference run satisfying `NoDownFlow`. -/
def SystemRunNoDownFlowAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.noDownFlowAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.NoDownFlow s.toRef steps

theorem systemRun_noDownFlow : SystemRunNoDownFlowAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.noDownFlowAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.NoDownFlow] using hs

/-- A system run refines a reference run satisfying `CryptoHygienic`. -/
def SystemRunCryptoHygienicAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.cryptoHygienicAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.CryptoHygienic s.toRef steps

theorem systemRun_cryptoHygienic : SystemRunCryptoHygienicAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.cryptoHygienicAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.CryptoHygienic] using hs

/-- A system run refines a reference run satisfying `Erasure`. -/
def SystemRunErasureAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.erasureAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.Erasure s.toRef steps

theorem systemRun_erasure : SystemRunErasureAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.erasureAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.Erasure] using hs

/-- A system run refines a reference run satisfying `Confinement`. -/
def SystemRunConfinementAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.confinementAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.Confinement s.toRef steps

theorem systemRun_confinement : SystemRunConfinementAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.confinementAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.Confinement] using hs

end Gabbro.Core.Base.Impl
