module

public import Core.Sicherheit.Base.Impl.System.Discharge.Memory
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.SpawnJoin
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Satisfiable
public import Core.Sicherheit.Base.Impl.System.Group.ClockRead
public import Core.Sicherheit.Base.Impl.System.Group.Security.All

/-
  Discharge of the core/concurrency group's two premise bundles. The record installs spawn, join,
  the clock observation and the five security rules whose reference steps are `spawn`, `join`,
  `clockRead`, `crypto`, `wrap`, `access` and `send`; receive and domain switching belong to the
  external group and to local core steps, which are handled elsewhere. Every installed rule is
  proved to refine and to satisfy all seven `Ref` properties from its own success premise; the
  remaining fields stay at the closed rule and are discharged by `noRule_refines`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The core/concurrency rule record over a caller-supplied scaffold. -/
def coreConcRules (r : GroupRules) : GroupRules :=
  { r with
    spawn := spawnRule
    join := joinRule
    clockRead := Group.clockReadRule
    keyCreate := keyCreateRule
    nonceCreate := nonceCreateRule
    wrap := wrapRule
    measure := measureRule
    attest := attestRule }

/-- The core/concurrency group over the empty scaffold. -/
def coreConcGroupRules : GroupRules := coreConcRules GroupRules.empty

/-- The common proof of refinement and of all seven properties for a one-step relation. -/
theorem relRule_bundle {α : Type} (spec : α → Prop)
    (mkStep : BaseSystem → α → Ref.Step) (mkApply : BaseSystem → α → BaseSystem)
    (can : BaseSystem → α → Prop) (err : BaseSystem → α → ErrorKind)
    (Rel : BaseSystem → α → Option BaseEvent → BaseSystem → Prop)
    (rule : GroupRule)
    (hrule : ∀ s e t, rule s e t ↔ ∃ o, spec o ∧ Rel s o e t)
    (hsucc : ∀ s o st t, Rel s o (some (.ref st)) t → st = mkStep s o ∧ can s o ∧ t = mkApply s o)
    (herr : ∀ s o k t, Rel s o (some (.error k)) t → k = err s o ∧ ¬ can s o ∧ t = s)
    (hnone : ∀ s o t, Rel s o none t → False)
    (htoref : ∀ s o, spec o → can s o → (mkApply s o).toRef = Ref.Step.apply s.toRef (mkStep s o))
    (hgood : ∀ s o, spec o → can s o → refStepGood s.toRef (mkStep s o)) :
    GroupRuleRefinesAussage rule ∧ GroupRuleGuarantee refStepGood rule := by
  constructor
  · intro s t e hr
    rcases (hrule s e t).mp hr with ⟨o, hspec, hrel⟩
    cases e with
    | none => exact (hnone s o t hrel).elim
    | some ev =>
      cases ev with
      | ref st =>
          rcases hsucc s o st t hrel with ⟨hst, hcan, ht⟩
          left
          refine ⟨st, ?_, ?_⟩
          · rw [hst]
            rfl
          · rw [ht, hst]
            exact htoref s o hspec hcan
      | error k =>
          rcases herr s o k t hrel with ⟨hk, hnot, ht⟩
          right
          rw [ht]
          exact ⟨rfl, rfl⟩
  · intro s t e hr
    rcases (hrule s e t).mp hr with ⟨o, hspec, hrel⟩
    cases e with
    | none => exact (hnone s o t hrel).elim
    | some ev =>
      cases ev with
      | ref st =>
          rcases hsucc s o st t hrel with ⟨hst, hcan, ht⟩
          rw [hst]
          simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
          exact hgood s o hspec hcan
      | error k =>
          simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The spawn bundle. -/
theorem spawnRule_bundle : GroupRuleRefinesAussage spawnRule ∧ GroupRuleGuarantee refStepGood spawnRule := by
  constructor
  · intro s t e hr
    rcases hr with ⟨c, c', cfg', hs | he⟩
    · rcases hs with ⟨_, heq, ht⟩
      left
      refine ⟨.spawn c c' c', ?_, ?_⟩
      · rw [heq]
        rfl
      · rw [ht]
        exact spawnToRefLemma s c c' cfg'
    · rcases he with ⟨_, heq, ht⟩
      right
      rw [heq, ht]
      exact ⟨rfl, rfl⟩
  · intro s t e hr
    rcases hr with ⟨c, c', cfg', hs | he⟩
    · rcases hs with ⟨_, heq, ht⟩
      rw [heq]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
      exact spawnRefGood s.toRef c c' c'
    · rcases he with ⟨_, heq, ht⟩
      rw [heq]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The join bundle. -/
theorem joinRule_bundle : GroupRuleRefinesAussage joinRule ∧ GroupRuleGuarantee refStepGood joinRule := by
  constructor
  · intro s t e hr
    rcases hr with ⟨c, c', hs | he⟩
    · rcases hs with ⟨_, heq, ht⟩
      left
      refine ⟨.join c c', ?_, ?_⟩
      · rw [heq]
        rfl
      · rw [ht]
        simpa only [Ref.Step.apply] using joinToRefLemma s c'
    · rcases he with ⟨_, heq, ht⟩
      right
      rw [heq, ht]
      exact ⟨rfl, rfl⟩
  · intro s t e hr
    rcases hr with ⟨c, c', hs | he⟩
    · rcases hs with ⟨_, heq, ht⟩
      rw [heq]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
      exact joinRefGood s.toRef c c'
    · rcases he with ⟨_, heq, ht⟩
      rw [heq]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The clock-observation bundle. -/
theorem clockReadRule_bundle :
    GroupRuleRefinesAussage Group.clockReadRule ∧ GroupRuleGuarantee refStepGood Group.clockReadRule := by
  constructor
  · intro s t e hr
    rcases hr with ⟨c, o, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
    · left
      refine ⟨.clockRead c o, ?_, ?_⟩
      · rw [he]
        rfl
      · rw [ht]
        rfl
    · right
      rw [he, ht]
      exact ⟨rfl, rfl⟩
  · intro s t e hr
    rcases hr with ⟨c, o, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
    · rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt,
          Ref.cryptoHygienicAt, Ref.confinementAt, Ref.erasureAt]
    · rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An allocation rule of the security group carries all seven properties. -/
theorem allocRule_bundle (spec : AllocSpec → Prop) :
    GroupRuleRefinesAussage (allocRule spec) ∧ GroupRuleGuarantee refStepGood (allocRule spec) := by
  apply relRule_bundle spec (fun _ => allocStep) allocApply allocCan (fun _ _ => allocError) allocRel
  · intro s e t
    rfl
  · intro s o st t h
    simpa only [allocRel] using h
  · intro s o k t h
    simpa only [allocRel] using h
  · intro s o t h
    simpa only [allocRel] using h
  · intro s o hspec h
    exact (allocToRef spec s o hspec h).1
  · intro s o hspec h
    have ha := allocToRef spec s o hspec h
    refine ⟨ha.2.1, ?_, ?_, ?_, ha.2.2, ?_, ?_⟩ <;>
      simp only [allocStep, Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt,
        Ref.confinementAt, Ref.erasureAt]

/-- The wrap bundle, covering both the operation and the egress mode. -/
theorem wrapRule_bundle : GroupRuleRefinesAussage wrapRule ∧ GroupRuleGuarantee refStepGood wrapRule := by
  apply relRule_bundle (fun _ : WrapOp => True) wrapStep wrapApply wrapCan wrapError wrapRel wrapRule
  · intro s e t
    constructor
    · rintro ⟨op, h⟩
      exact ⟨op, trivial, h⟩
    · rintro ⟨op, _, h⟩
      exact ⟨op, h⟩
  · intro s o st t h
    simpa only [wrapRel] using h
  · intro s o k t h
    simpa only [wrapRel] using h
  · intro s o t h
    simpa only [wrapRel] using h
  · intro s o _ h
    exact (wrapToRef s o h).1
  · intro s o _ h
    have hw := wrapToRef s o h
    refine ⟨hw.2.2, ?_, ?_, ?_, hw.2.1, ?_, ?_⟩
    all_goals cases hm : o.mode <;> simp only [wrapStep, hm, Ref.toctouFreeAt, Ref.leakFreeAt,
      Ref.noDownFlowAt, Ref.confinementAt, Ref.erasureAt]

/-- The measurement bundle. -/
theorem measureRule_bundle : GroupRuleRefinesAussage measureRule ∧ GroupRuleGuarantee refStepGood measureRule := by
  apply relRule_bundle measureSpec (accessStep) accessApply accessCan
    (fun _ _ => accessError) accessRel measureRule
  · intro s e t
    rfl
  · intro s o st t h
    simpa only [accessRel] using h
  · intro s o k t h
    simpa only [accessRel] using h
  · intro s o t h
    simpa only [accessRel] using h
  · intro s o _ h
    exact (accessToRef s o h).1
  · intro s o _ h
    have ha := accessToRef s o h
    refine ⟨ha.2.2, ?_, ?_, ?_, ha.2.1, ?_, ?_⟩ <;>
      simp only [accessStep, Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt,
        Ref.confinementAt, Ref.erasureAt]

/-- The attestation bundle: an outside send on an allowed channel. -/
theorem attestRule_bundle : GroupRuleRefinesAussage attestRule ∧ GroupRuleGuarantee refStepGood attestRule := by
  apply relRule_bundle (fun _ : AttestOp => True) attestStep attestApply attestCan
    (fun _ _ => attestError) attestRel attestRule
  · intro s e t
    constructor
    · rintro ⟨op, h⟩
      exact ⟨op, trivial, h⟩
    · rintro ⟨op, _, h⟩
      exact ⟨op, h⟩
  · intro s o st t h
    simpa only [attestRel] using h
  · intro s o k t h
    simpa only [attestRel] using h
  · intro s o t h
    simpa only [attestRel] using h
  · intro s o _ h
    exact (attestToRef s o h).1
  · intro s o _ h
    refine ⟨?_, ?_, ?_, (attestToRef s o h).2, ?_, ?_, ?_⟩ <;>
      simp only [attestStep, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
        Ref.cryptoHygienicAt, Ref.confinementAt, Ref.erasureAt]

/-- Every field of the core/concurrency record refines. -/
theorem coreConcRefinesRules : GroupRulesRefinesAussage coreConcGroupRules := by
  intro name
  cases name <;>
    simp only [coreConcGroupRules, coreConcRules, GroupRules.empty, GroupRules.rule, noRule]
  all_goals first
    | exact spawnRule_bundle.1
    | exact joinRule_bundle.1
    | exact clockReadRule_bundle.1
    | exact (allocRule_bundle keyCreateSpec).1
    | exact (allocRule_bundle nonceCreateSpec).1
    | exact wrapRule_bundle.1
    | exact measureRule_bundle.1
    | exact attestRule_bundle.1
    | exact noRule_refines

/-- Every field of the core/concurrency record carries all seven properties. -/
theorem coreConcGuaranteeGood : GroupRulesGuarantee refStepGood coreConcGroupRules := by
  intro name
  cases name <;>
    simp only [coreConcGroupRules, coreConcRules, GroupRules.empty, GroupRules.rule, noRule]
  all_goals first
    | exact spawnRule_bundle.2
    | exact joinRule_bundle.2
    | exact clockReadRule_bundle.2
    | exact (allocRule_bundle keyCreateSpec).2
    | exact (allocRule_bundle nonceCreateSpec).2
    | exact wrapRule_bundle.2
    | exact measureRule_bundle.2
    | exact attestRule_bundle.2
    | exact noRule_guarantee refStepGood

/-- Project a guarantee of all seven properties onto one property. -/
theorem guarantee_of_good {P : Ref.State → Ref.Step → Prop}
    (hproj : ∀ (st : Ref.State) (step : Ref.Step), refStepGood st step → P st step)
    {rule : GroupRule} (hg : GroupRuleGuarantee refStepGood rule) : GroupRuleGuarantee P rule := by
  intro s t e hr
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      have hgood : refStepGood s.toRef step := by
        simpa only [GroupRuleGuarantee, he] using hg s t e hr
      simpa only [he] using hproj s.toRef step hgood

theorem coreConcGuarantee_memorySafe : GroupRulesGuarantee Ref.memorySafeAt coreConcGroupRules  := by
  intro name
  exact guarantee_of_good (fun _ _ h => h.1) (coreConcGuaranteeGood name)

theorem coreConcGuarantee_toctouFree : GroupRulesGuarantee Ref.toctouFreeAt coreConcGroupRules  := by
  intro name
  exact guarantee_of_good (fun _ _ h => h.2.1) (coreConcGuaranteeGood name)

theorem coreConcGuarantee_leakFree : GroupRulesGuarantee Ref.leakFreeAt coreConcGroupRules  := by
  intro name
  exact guarantee_of_good (fun _ _ h => h.2.2.1) (coreConcGuaranteeGood name)

theorem coreConcGuarantee_noDownFlow : GroupRulesGuarantee Ref.noDownFlowAt coreConcGroupRules  := by
  intro name
  exact guarantee_of_good (fun _ _ h => h.2.2.2.1) (coreConcGuaranteeGood name)

theorem coreConcGuarantee_cryptoHygienic : GroupRulesGuarantee Ref.cryptoHygienicAt coreConcGroupRules  := by
  intro name
  exact guarantee_of_good (fun _ _ h => h.2.2.2.2.1) (coreConcGuaranteeGood name)

theorem coreConcGuarantee_confinement : GroupRulesGuarantee Ref.confinementAt coreConcGroupRules  := by
  intro name
  exact guarantee_of_good (fun _ _ h => h.2.2.2.2.2.1) (coreConcGuaranteeGood name)

theorem coreConcGuarantee_erasure : GroupRulesGuarantee Ref.erasureAt coreConcGroupRules  := by
  intro name
  exact guarantee_of_good (fun _ _ h => h.2.2.2.2.2.2) (coreConcGuaranteeGood name)

/-- A real spawn step of the core/concurrency record over the two-context concurrency start. -/
theorem coreConcSpawnStep :
    SysStep concRel0 (some (.ref (.spawn 0 1 1))) concFinal := by
  apply SysStep.concStep coreConcGroupRules .spawn
  simp only [coreConcGroupRules, coreConcRules, GroupRules.rule, spawnRule]
  refine ⟨0, 1, c0, Or.inl ?_⟩
  unfold spawnSuccess spawnPre
  constructor
  · constructor
    · intro h
      rw [concRel0_contexts] at h
      simp only [concStart, if_pos] at h
      cases h
    · rw [concRel0_contexts]
      simp only [concStart, if_pos, if_neg (by omega : (1 : Nat) ≠ 0)]
  · constructor <;> rfl

/-- Joint satisfiability: the bundles hold together with a non-empty run using a real spawn. -/
def CoreConcDischargeErfuellbarAussage : Prop :=
  ∃ (rules : GroupRules) (s t : BaseSystem) (e : Option BaseEvent),
    GroupRulesRefinesAussage rules ∧ GroupRulesGuarantee refStepGood rules ∧
    s.contexts 0 ≠ none ∧ s.contexts 1 = none ∧
    SysStep s e t ∧ t.contexts 0 ≠ none ∧ t.contexts 1 ≠ none ∧ SysRun s [e] t

theorem coreConcDischarge_erfuellbar : CoreConcDischargeErfuellbarAussage := by
  refine ⟨coreConcGroupRules, concRel0, concFinal,
    some (.ref (.spawn 0 1 1)), coreConcRefinesRules, coreConcGuaranteeGood, ?_, ?_,
    coreConcSpawnStep, ?_, ?_, SysRun.cons coreConcSpawnStep (SysRun.nil _)⟩
  · intro h
    rw [concRel0_contexts] at h
    simp only [concStart, if_pos] at h
    cases h
  · rw [concRel0_contexts]
    simp only [concStart, if_pos, if_neg (by omega : (1 : Nat) ≠ 0)]
  · intro h
    simp only [concFinal, spawnSucc, Ref.upd, if_pos, if_neg] at h
    rw [concRel0_contexts] at h
    simp only [concStart, if_pos] at h
    cases h
  · simp only [concFinal, spawnSucc, Ref.upd, if_pos]
    exact Option.some_ne_none c0

/-- The pin root of the core/concurrency discharge. -/
def CoreConcDischargeAussage : Prop :=
  CoreConcDischargeErfuellbarAussage ∧ GroupRulesRefinesAussage coreConcGroupRules ∧
    GroupRulesGuarantee refStepGood coreConcGroupRules ∧
    GroupRulesGuarantee Ref.memorySafeAt coreConcGroupRules ∧
    GroupRulesGuarantee Ref.toctouFreeAt coreConcGroupRules ∧
    GroupRulesGuarantee Ref.leakFreeAt coreConcGroupRules ∧
    GroupRulesGuarantee Ref.noDownFlowAt coreConcGroupRules ∧
    GroupRulesGuarantee Ref.cryptoHygienicAt coreConcGroupRules ∧
    GroupRulesGuarantee Ref.confinementAt coreConcGroupRules ∧
    GroupRulesGuarantee Ref.erasureAt coreConcGroupRules

theorem coreConcDischarge : CoreConcDischargeAussage := by
  exact ⟨coreConcDischarge_erfuellbar, coreConcRefinesRules, coreConcGuaranteeGood,
    coreConcGuarantee_memorySafe, coreConcGuarantee_toctouFree, coreConcGuarantee_leakFree,
    coreConcGuarantee_noDownFlow, coreConcGuarantee_cryptoHygienic,
    coreConcGuarantee_confinement, coreConcGuarantee_erasure⟩

end Gabbro.Core.Base.Impl
