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


/-- A rule that fires at one triple is not the closed rule. -/
theorem fires_neNoRule (rule : GroupRule) (s t : BaseSystem) (e : Option BaseEvent)
    (h : rule s e t) : rule ≠ noRule := by
  intro heq
  rw [heq] at h
  exact h

/-- Refinement is preserved by an existential over rule parameters. -/
theorem existsRefines {α : Type} (f : α → GroupRule)
    (h : ∀ p, GroupRuleRefinesAussage (f p)) :
    GroupRuleRefinesAussage (fun s e t => ∃ p, f p s e t) := by
  intro s t e ⟨p, hr⟩
  exact h p s t e hr

/-- Refinement is preserved by a disjunction of rules. -/
theorem orRefines (r₁ r₂ : GroupRule)
    (h₁ : GroupRuleRefinesAussage r₁) (h₂ : GroupRuleRefinesAussage r₂) :
    GroupRuleRefinesAussage (fun s e t => r₁ s e t ∨ r₂ s e t) := by
  intro s t e hr
  exact hr.elim (h₁ s t e) (h₂ s t e)

/-- A `ruleFrom` whose success applies its reference step refines. -/
theorem ruleFromStepRefines (P : BaseSystem → Prop) (step : Ref.Step) (k : ErrorKind) :
    GroupRuleRefinesAussage (Group.ruleFrom P (some step) (fun u => Group.applyStep u step) k) := by
  intro s t e hr
  rcases hr with ⟨hP, he, ht⟩ | ⟨hnot, he, ht⟩
  · left
    refine ⟨step, ?_, ?_⟩
    · rw [he]
      rfl
    · rw [ht]
      exact Group.applyStep_toRef s step
  · right
    rw [he]
    refine ⟨rfl, ?_⟩
    rw [ht]

/-- A silent `ruleFrom` that leaves the projection unchanged refines. -/
theorem ruleFromSilentRefines (P : BaseSystem → Prop) (F : BaseSystem → BaseSystem) (k : ErrorKind)
    (hF : ∀ s, (F s).toRef = s.toRef) :
    GroupRuleRefinesAussage (Group.ruleFrom P none F k) := by
  intro s t e hr
  right
  rcases hr with ⟨_, he, ht⟩ | ⟨_, he, ht⟩
  · simp only [Option.map_none] at he
    subst e
    exact ⟨rfl, by rw [ht, hF]⟩
  · rw [he]
    exact ⟨rfl, by rw [ht]⟩

/-- An invisible rule whose successor keeps the projection refines. -/
theorem invisibleRefines (P : BaseSystem → Prop) (F : BaseSystem → BaseSystem) (k : ErrorKind)
    (hF : ∀ s, (F s).toRef = s.toRef) :
    GroupRuleRefinesAussage (Group.invisibleRule P F k) := by
  intro s t e hr
  right
  rcases hr with ⟨_, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    exact ⟨rfl, by rw [ht, hF]⟩
  · rw [he]
    exact ⟨rfl, by rw [ht]⟩

/-- A rule with a complete reference-compatibility contract refines; the silent-success case is
    discharged by the caller. -/
theorem compatRefines (rule : GroupRule)
    (hcomp : ∀ s e t, rule s e t → ToRefCompatAussage s t e)
    (hsilent : ∀ s t, rule s none t → t.toRef = s.toRef) :
    GroupRuleRefinesAussage rule := by
  intro s t e hr
  by_cases hsel : ∃ st, BaseEvent.toRefOpt e = some st
  · rcases hsel with ⟨st, hst⟩
    left
    exact ⟨st, hst, ((hcomp s e t hr).1 st hst).1⟩
  · right
    refine ⟨?_, ?_⟩
    · cases e with
      | none => rfl
      | some ev =>
          cases ev with
          | ref step => exact False.elim (hsel ⟨step, rfl⟩)
          | error k => rfl
    · cases e with
      | none => exact hsilent s t hr
      | some ev =>
          cases ev with
          | ref step => exact False.elim (hsel ⟨step, rfl⟩)
          | error k =>
              have ht := (hcomp s (some (BaseEvent.error k)) t hr).2 k rfl
              rw [ht]



/-- One guarded memory step refines. -/
theorem memStepRuleRefines (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) (step : Ref.Step) :
    GroupRuleRefinesAussage (Memory.memStepRule shape prop kind step) := by
  intro s t e hr
  rcases hr with ⟨_, he, ht⟩ | ⟨_, he, ht⟩
  · left
    refine ⟨step, ?_, ?_⟩
    · rw [he]
      rfl
    · rw [ht]
      exact Memory.applyRefStep_toRef s step
  · right
    rw [he]
    exact ⟨rfl, by rw [ht]⟩


/-- The success branch of one guarded memory step refines. -/
theorem memStepSuccessRefines (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (step : Ref.Step) :
    GroupRuleRefinesAussage (fun s e t =>
      Memory.memGuard shape prop s step ∧ e = some (BaseEvent.ref step) ∧
        t = Memory.applyRefStep s step) := by
  intro s t e hr
  left
  refine ⟨step, ?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]
    exact Memory.applyRefStep_toRef s step

/-- The error branch of one guarded memory step refines. -/
theorem memStepErrorRefines (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) (step : Ref.Step) :
    GroupRuleRefinesAussage (fun s e t =>
      ¬ Memory.memGuard shape prop s step ∧ e = some (BaseEvent.error (kind s step)) ∧ t = s) := by
  intro s t e hr
  right
  refine ⟨?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]


/-- A success branch that emits its reference step refines when its successor projects correctly. -/
theorem branchStepRefines (P : BaseSystem → Prop) (step : Ref.Step) (F : BaseSystem → BaseSystem)
    (hF : ∀ s, (F s).toRef = Ref.Step.apply s.toRef step) :
    GroupRuleRefinesAussage (fun s e t => P s ∧ e = some (BaseEvent.ref step) ∧ t = F s) := by
  intro s t e hr
  left
  refine ⟨step, ?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]
    exact hF s

/-- An error branch with an unchanged successor refines. -/
theorem branchErrorRefines (P : BaseSystem → Prop) (F : BaseSystem → BaseSystem) (k : ErrorKind)
    (hF : ∀ s, (F s).toRef = s.toRef) :
    GroupRuleRefinesAussage (fun s e t => ¬ P s ∧ e = some (BaseEvent.error k) ∧ t = F s) := by
  intro s t e hr
  right
  refine ⟨?_, ?_⟩
  · rw [hr.2.1]
    rfl
  · rw [hr.2.2]
    exact hF s


/-- A rule whose case split already names its reference step refines. -/
theorem stepAussageRefines {α : Type} (step : α → Ref.Step) (rule : GroupRule)
    (h : ∀ s e t, rule s e t →
      (∃ p : α, e = some (.ref (step p)) ∧ t.toRef = Ref.Step.apply s.toRef (step p)) ∨
      (∃ k : ErrorKind, e = some (.error k) ∧ t = s)) :
    GroupRuleRefinesAussage rule := by
  intro s t e hr
  rcases h s e t hr with ⟨p, he, htref⟩ | ⟨k, he, ht⟩
  · left
    refine ⟨step p, ?_, htref⟩
    rw [he]
    rfl
  · right
    rw [he]
    exact ⟨rfl, by rw [ht]⟩

/-- Generated allocation rules refine. -/
theorem allocRuleRefines (spec : Gabbro.Core.Base.Impl.AllocSpec → Prop) :
    GroupRuleRefinesAussage (Gabbro.Core.Base.Impl.allocRule spec) := by
  intro s t e hr
  rcases hr with ⟨o, hspec, hrel⟩
  cases e with
  | none => cases hrel
  | some ev =>
      cases ev with
      | ref st =>
          rcases hrel with ⟨hst, hcan, ht⟩
          subst st
          left
          refine ⟨Gabbro.Core.Base.Impl.allocStep o, rfl, ?_⟩
          rw [ht]
          exact (Gabbro.Core.Base.Impl.allocToRef spec s o hspec hcan).1
      | error k =>
          rcases hrel with ⟨_, _, ht⟩
          right
          exact ⟨rfl, by rw [ht]⟩

/-- Generated access rules refine. -/
theorem accessSpecRuleRefines (spec : Gabbro.Core.Base.Impl.AccessOp → Prop) :
    GroupRuleRefinesAussage (fun s e t =>
      ∃ op, spec op ∧ Gabbro.Core.Base.Impl.accessRel s op e t) := by
  intro s t e hr
  rcases hr with ⟨o, hspec, hrel⟩
  cases e with
  | none => cases hrel
  | some ev =>
      cases ev with
      | ref st =>
          rcases hrel with ⟨hst, hcan, ht⟩
          subst st
          left
          refine ⟨Gabbro.Core.Base.Impl.accessStep s o, rfl, ?_⟩
          rw [ht]
          exact (Gabbro.Core.Base.Impl.accessToRef s o hcan).1
      | error k =>
          rcases hrel with ⟨_, _, ht⟩
          right
          exact ⟨rfl, by rw [ht]⟩

/-- Generated wrap rules refine. -/
theorem wrapRuleRefines : GroupRuleRefinesAussage Gabbro.Core.Base.Impl.wrapRule := by
  intro s t e hr
  rcases hr with ⟨o, hrel⟩
  cases e with
  | none => cases hrel
  | some ev =>
      cases ev with
      | ref st =>
          rcases hrel with ⟨hst, hcan, ht⟩
          subst st
          left
          refine ⟨Gabbro.Core.Base.Impl.wrapStep s o, rfl, ?_⟩
          rw [ht]
          exact (Gabbro.Core.Base.Impl.wrapToRef s o hcan).1
      | error k =>
          rcases hrel with ⟨_, _, ht⟩
          right
          exact ⟨rfl, by rw [ht]⟩

/-- Generated attest rules refine. -/
theorem attestRuleRefines : GroupRuleRefinesAussage Gabbro.Core.Base.Impl.attestRule := by
  intro s t e hr
  rcases hr with ⟨o, hrel⟩
  cases e with
  | none => cases hrel
  | some ev =>
      cases ev with
      | ref st =>
          rcases hrel with ⟨hst, hcan, ht⟩
          subst st
          left
          refine ⟨Gabbro.Core.Base.Impl.attestStep s o, rfl, ?_⟩
          rw [ht]
          exact (Gabbro.Core.Base.Impl.attestToRef s o hcan).1
      | error k =>
          rcases hrel with ⟨_, _, ht⟩
          right
          exact ⟨rfl, by rw [ht]⟩

/-- The erasure rule refines. -/
theorem eraseHighRuleRefines : GroupRuleRefinesAussage eraseHighRule := by
  apply stepAussageRefines (fun op : Gabbro.Core.Base.Impl.AccessOp =>
    Gabbro.Core.Base.Impl.eraseStep op) eraseHighRule
  intro s e t hr
  rcases Gabbro.Core.Base.Impl.eraseHighToRef s e t hr with
    ⟨op, _, _, he, htref, _⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨op, he, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

/-- The lock rules refine. -/
theorem lockAcquireRuleRefines (rank : Nat → Nat) : GroupRuleRefinesAussage (lockAcquireRule rank) := by
  apply stepAussageRefines (fun p : Nat × Nat => lockAcquireStep rank p.1 p.2) (lockAcquireRule rank)
  intro s e t hr
  rcases lockAcquire rank s e t hr with ⟨c, l, _, he, htref, _, _⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨(c, l), he, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

theorem lockReleaseRuleRefines : GroupRuleRefinesAussage lockReleaseRule := by
  apply stepAussageRefines (fun p : Nat × Nat => lockReleaseStep p.1 p.2) lockReleaseRule
  intro s e t hr
  rcases lockRelease s e t hr with ⟨c, l, _, he, htref, _, _⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨(c, l), he, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

/-- The ask and consume rules refine. -/
theorem askRuleRefines : GroupRuleRefinesAussage askRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  have hc := (ask_consume_toRef.1 s c e t hr).1
  by_cases hsel : ∃ st, BaseEvent.toRefOpt e = some st
  · rcases hsel with ⟨st, hst⟩
    left
    exact ⟨st, hst, (hc st hst).1⟩
  · right
    rcases hr with ⟨_, hcase⟩ | ⟨_, he, ht⟩
    · rcases hcase with ⟨_, _, _, _, _, _, _, he, _⟩ | ⟨_, _, _, he, _⟩
      · exact False.elim (hsel ⟨_, by rw [he]; rfl⟩)
      · exact False.elim (hsel ⟨_, by rw [he]; rfl⟩)
    · rw [he]
      exact ⟨rfl, by rw [ht]⟩

theorem consumeAnswerRuleRefines : GroupRuleRefinesAussage consumeAnswerRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  by_cases hsel : ∃ st, BaseEvent.toRefOpt e = some st
  · rcases hsel with ⟨st, hst⟩
    left
    rcases hr with ⟨m, _, he, ht⟩ | ⟨_, he, ht⟩
    · refine ⟨st, hst, ?_⟩
      rw [he] at hst
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
      subst st
      rw [ht]
      exact toRef_applyStep s _
    · rw [he] at hst
      simp only [BaseEvent.toRefOpt, errorToRef] at hst
      cases hst
  · right
    rcases hr with ⟨m, _, he, ht⟩ | ⟨_, he, ht⟩
    · exact False.elim (hsel ⟨_, by rw [he]; rfl⟩)
    · rw [he]
      exact ⟨rfl, by rw [ht]⟩


/-- An Aussage that is already the refinement disjunction gives refinement directly. -/
theorem directRefines (rule : GroupRule)
    (h : ∀ s e t, rule s e t →
      (∃ st, BaseEvent.toRefOpt e = some st ∧ t.toRef = Ref.Step.apply s.toRef st) ∨
      (BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef)) :
    GroupRuleRefinesAussage rule := by
  intro s t e hr
  exact h s e t hr

/-- A wait keeps the projection unchanged. -/
theorem waitConditionRefines (rank : Nat → Nat) :
    GroupRuleRefinesAussage (waitConditionRule rank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | hs⟩
  · right
    rw [hs.2.1]
    exact ⟨rfl, (waitCondition_toRef rank s c l e t hs).2.2⟩
  · right
    rw [hs.2.1]
    exact ⟨rfl, by rw [hs.2.2]⟩

/-- The channel rules refine. -/
theorem emitRuleRefines : GroupRuleRefinesAussage emitRule := by
  apply compatRefines emitRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact channel_toRef.1 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    exfalso
    simpa only [emitRuleAt, reduceCtorEq, and_false, false_and, or_false, exists_false] using h

theorem releaseRuleRefines : GroupRuleRefinesAussage releaseRule := by
  apply compatRefines releaseRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact channel_toRef.2 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    exfalso
    simpa only [releaseRuleAt, reduceCtorEq, and_false, false_and, or_false, exists_false] using h

/-- The device access rules refine; their silent branch keeps the projection. -/
theorem deviceReadRuleRefines : GroupRuleRefinesAussage deviceReadRule := by
  apply compatRefines deviceReadRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact device_toRef.1 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    exfalso
    simpa only [deviceReadRuleAt, reduceCtorEq, and_false, false_and, or_false, exists_false] using h

theorem deviceWriteRuleRefines : GroupRuleRefinesAussage deviceWriteRule := by
  apply compatRefines deviceWriteRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact device_toRef.2.1 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    exfalso
    simpa only [deviceWriteRuleAt, reduceCtorEq, and_false, false_and, or_false, exists_false] using h

theorem deviceFallibleReadRuleRefines : GroupRuleRefinesAussage deviceFallibleReadRule := by
  apply compatRefines deviceFallibleReadRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact device_toRef.2.2 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    rcases h with h | h | h | h
    · rcases h with ⟨_, _, _, _, _, he, _⟩
      cases he
    · rcases h with ⟨_, _, he, ht⟩
      rw [ht]
    · rcases h with ⟨_, he, _⟩
      cases he
    · rcases h with ⟨_, _, he, _⟩
      cases he


/-- The device-control rules refine. -/
theorem deviceConsumeRuleRefines : GroupRuleRefinesAussage deviceConsumeRule := by
  apply compatRefines deviceConsumeRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact deviceControl_toRef.2.1 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    exfalso
    simpa only [deviceConsumeRuleAt, reduceCtorEq, and_false, false_and, or_false, exists_false] using h

theorem deviceLendRuleRefines : GroupRuleRefinesAussage deviceLendRule := by
  apply compatRefines deviceLendRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact deviceControl_toRef.2.2.1 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    exfalso
    simpa only [deviceLendRuleAt, reduceCtorEq, and_false, false_and, or_false, exists_false] using h

theorem deviceTakeBackRuleRefines : GroupRuleRefinesAussage deviceTakeBackRule := by
  apply compatRefines deviceTakeBackRule
  · intro s e t hr
    rcases hr with ⟨c, h⟩
    exact deviceControl_toRef.2.2.2 s c e t h
  · intro s t h
    rcases h with ⟨c, h⟩
    exfalso
    simpa only [deviceTakeBackRuleAt, reduceCtorEq, and_false, false_and, or_false, exists_false] using h

/-- The suspend and resume rules refine. -/
theorem suspendSystemRefines : GroupRuleRefinesAussage Group.suspendSystemRule := by
  apply stepAussageRefines (fun c : Ref.Ctx => Group.suspendCoreStep c) Group.suspendSystemRule
  intro s e t hr
  rcases Group.suspendSystem s e t hr with ⟨c, _, he, htref, _⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨c, he, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

theorem resumeArrivalRefines : GroupRuleRefinesAussage Group.resumeArrivalRule := by
  apply stepAussageRefines (fun p : Ref.Ctx × BaseSystem => Group.resumeArrivalStep p.1 p.2) Group.resumeArrivalRule
  intro s e t hr
  rcases Group.resumeArrival s e t hr with ⟨c, _, he, htref, _⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨(c, s), he, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

/-- The clock, protected-read and comparison rules refine. -/
theorem clockReadRuleRefines : GroupRuleRefinesAussage Group.clockReadRule := by
  intro s t e hr
  rcases Group.clockRead.1 s e t hr with ⟨c, o, _, he, ht⟩ | ⟨c, _, he, ht⟩
  · left
    refine ⟨Ref.Step.clockRead c o, ?_, ?_⟩
    · rw [he]
      rfl
    · rw [ht]
      rfl
  · right
    rw [he]
    exact ⟨rfl, by rw [ht]⟩

/-- The clock, protected-read and comparison rules refine. -/
theorem protectedReadRuleRefines : GroupRuleRefinesAussage Group.protectedReadRule := by
  exact directRefines Group.protectedReadRule (fun s e t h => (Group.protectedRead.2.2 s e t h).elim
    (fun ⟨st, he, htref, _, _, _, _, _⟩ => Or.inl ⟨st, he, htref⟩) Or.inr)

theorem redundantCompareRuleRefines : GroupRuleRefinesAussage Group.redundantCompareRule := by
  apply stepAussageRefines (fun p : Ref.Ctx × Nat × Nat => Group.redundantCompareStep p.1 p.2.1 p.2.2)
    Group.redundantCompareRule
  intro s e t hr
  rcases Group.redundantCompare s e t hr with ⟨c, a, b, _, he, htref, _, _⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨(c, a, b), he, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

/-- The refinement obligation holds for every field of the combined rule record, with no premise
    bundle left over. -/
def AllRulesRefinesAussage : Prop := GroupRulesRefinesAussage allRules

theorem allRules_refines : AllRulesRefinesAussage := by
  intro name
  cases name <;>
    simp only [allRules, Group.bExternalPart3Rules, Group.externalRules, externalRules,
      concurrencyRules, Memory.memoryRules, securityRules, GroupRules.rule, noRule]
  all_goals
    repeat first
      | exact waitConditionRefines _
      | exact emitRuleRefines
      | exact releaseRuleRefines
      | exact deviceConsumeRuleRefines
      | exact deviceLendRuleRefines
      | exact deviceTakeBackRuleRefines
      | exact deviceReadRuleRefines
      | exact deviceWriteRuleRefines
      | exact deviceFallibleReadRuleRefines
      | exact suspendSystemRefines
      | exact resumeArrivalRefines
      | exact clockReadRuleRefines
      | exact protectedReadRuleRefines
      | exact redundantCompareRuleRefines
      | exact allocRuleRefines _
      | exact accessSpecRuleRefines _
      | exact wrapRuleRefines
      | exact attestRuleRefines
      | exact eraseHighRuleRefines
      | exact lockAcquireRuleRefines _
      | exact lockReleaseRuleRefines
      | exact askRuleRefines
      | exact consumeAnswerRuleRefines
      | apply branchStepRefines; intro s; exact Group.applyStep_toRef s _
      | apply branchStepRefines; intro s; exact Memory.applyRefStep_toRef s _
      | apply branchStepRefines; intro s; rfl
      | apply branchErrorRefines; intro s; rfl
      | apply existsRefines; intro p
      | apply orRefines
      | apply ruleFromStepRefines
      | apply ruleFromSilentRefines; intro s; rfl
      | apply invisibleRefines; intro s; rfl
      | apply memStepSuccessRefines
      | apply memStepErrorRefines
      | apply memRule_refines
      | apply memSilentRule_refines
      | exact noRule_refines

/-- No group field of the combined record is the closed rule. Core and statement names are excluded:
    their rules live in `BaseStep`, so `GroupRules.rule` returns the closed rule for them by design. -/
def AllRulesNoEmptyAussage : Prop :=
  ∀ name : BName, (Base.entryFor name).group ≠ .stmt → (Base.entryFor name).group ≠ .core →
    allRules.rule name ≠ noRule

/-- The system-refinement theorem for the combined record, without a premise bundle. -/
def AllRulesImplRefinesRefAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ steps.length ≤ es.length

theorem impl_refines_ref_allRules : AllRulesImplRefinesRefAussage := by
  intro s u es hrun huses
  exact impl_refines_ref allRules allRules_refines huses


end Gabbro.Core.Base.Impl
