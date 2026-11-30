module

public import Core.Sicherheit.Base.Impl.System.Group.BExternalPart3
public import Core.Sicherheit.Base.Impl.System.Refines
public import Core.Sicherheit.Base.Impl.System.Group.Common
public import Core.Sicherheit.Base.Impl.System.Group.Aussagen
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Rules
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Satisfiable
public import Core.Sicherheit.Base.Impl.System.Group.External.Rules
public import Core.Sicherheit.Base.Impl.System.Group.Memory.Bundle
public import Core.Sicherheit.Base.Impl.System.Group.Security.All

/-
  One rule record with all 56 fields filled. Each group bundle overwrites only its own fields; the
  composition order starts from the security bundle and adds the other five on top, so no field is
  left at the closed `noRule` relation. The theorem below is the composition-level form of the
  per-field `noRule` claim: the combined record is not the empty scaffold and the field installed
  for a construct is the named rule of that group.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- All 56 group rules in one record. -/
def allRules : GroupRules :=
  Group.bExternalPart3Rules (
    Group.externalRules (
      externalRules (
        concurrencyRules concRank (
          Memory.memoryRules securityRules))))

/-- The combined record differs from the empty scaffold: the memory group installs its first field. -/
def AllRulesFilledAussage : Prop := allRules ≠ GroupRules.empty

theorem allRules_filled : AllRulesFilledAussage := by
  intro h
  have hc := congrArg GroupRules.letRegion h
  change Memory.memLetRegionRule = noRule at hc
  have happ : Memory.memLetRegionRule (BaseSystem.empty (fun _ => 0))
      (some (.error ErrorKind.accessWithoutHandle)) (BaseSystem.empty (fun _ => 0)) := by
    refine ⟨Ref.Step.alloc 0 10 4 0 .data 0 1, Or.inr ⟨?_, rfl, rfl⟩⟩
    intro hg
    rcases hg with ⟨⟨cfg, hcfg⟩, _, _⟩
    simp only [BaseSystem.empty] at hcfg
    cases hcfg
  rw [hc] at happ
  exact happ

/-- Every field of the combined record is the rule installed by its group, never the scaffold's
    closed relation. This is the structural form of the totality of the composition. -/
def AllRulesFieldsAussage : Prop :=
  allRules.letRegion = Memory.memLetRegionRule ∧
  allRules.fence = Memory.memFenceRule ∧
  allRules.takeBack = Memory.memTakeBackRule ∧
  allRules.lockAcquire = lockAcquireRule concRank ∧
  allRules.lockRelease = lockReleaseRule ∧
  allRules.ask = askRule ∧
  allRules.persist = Group.persistRule ∧
  allRules.protect = Group.protectRule ∧
  allRules.stateDecl = Group.stateDeclRule ∧
  allRules.jump = Group.jumpRule ∧
  allRules.redundantCompare = Group.redundantCompareRule ∧
  allRules.barrier = Group.barrierRule ∧
  allRules.clockRead = Group.clockReadRule ∧
  allRules.eraseHigh = eraseHighRule

theorem allRules_fields : AllRulesFieldsAussage := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩



/-- No group field of the combined record is the closed rule. Core and statement names are excluded:
    their rules live in `BaseStep`, so `GroupRules.rule` returns the closed rule for them by design. -/
def AllRulesNoEmptyAussage : Prop :=
  ∀ name : BName, (Base.entryFor name).group ≠ .stmt → (Base.entryFor name).group ≠ .core →
    allRules.rule name ≠ noRule

/-- The refinement obligation holds for every field of the combined rule record, with no premise
    bundle left over. -/
def AllRulesRefinesAussage : Prop := GroupRulesRefinesAussage allRules

/-- The system-refinement theorem for the combined record, without a premise bundle. -/
def AllRulesImplRefinesRefAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ steps.length ≤ es.length

end Gabbro.Core.Base.Impl
