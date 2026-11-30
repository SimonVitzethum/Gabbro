module

public import Core.Sicherheit.Base.Impl.System.Group.AllRules
public import Core.Sicherheit.Base.Impl.System.Safety
public import Core.Sicherheit.Base.Impl.System.Discharge.Memory
public import Core.Sicherheit.Base.Impl.System.Discharge.CoreConc

/-
  Per-rule carriers of the six reference properties that the group Aussagen actually establish.
  Cryptographic hygiene is deliberately not part of `goodNoCrypto`: the four device-access rules
  emit `Ref.access` without requiring the cell at the device location to be non-key (see
  `DeviceCryptoGap`). All other rules carry the full bundle `refStepGood`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The six properties of `refStepGood` other than cryptographic hygiene. -/
def goodNoCrypto (st : Ref.State) (step : Ref.Step) : Prop :=
  Ref.memorySafeAt st step ∧ Ref.toctouFreeAt st step ∧ Ref.leakFreeAt st step ∧
    Ref.noDownFlowAt st step ∧ Ref.confinementAt st step ∧ Ref.erasureAt st step

theorem refGood_of_guarantees (st : Ref.State) (step : Ref.Step)
    (h : Group.RefGuarantees st step) : refStepGood st step := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩

theorem refGood_to_noCrypto {st : Ref.State} {step : Ref.Step}
    (h : refStepGood st step) : goodNoCrypto st step :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem guaranteesSplit_good {α : Type} {Q : BaseSystem → BaseSystem → α → Prop}
    {step : α → Ref.Step} {rule : GroupRule}
    (hc : ∀ s e t, rule s e t →
      (∃ p : α, e = some (.ref (step p)) ∧ Group.RefGuarantees s.toRef (step p) ∧ Q s t p) ∨
      (∃ k : ErrorKind, e = some (.error k) ∧ t = s)) :
    GroupRuleGuarantee refStepGood rule := by
  intro s t e hr
  rcases hc s e t hr with ⟨p, he, hg, _⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (step p) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem stepRuleCase_good {α : Type} {P : BaseSystem → α → Prop} {step : α → Ref.Step}
    {rule : GroupRule} (hc : Group.StepRuleCase P step rule) :
    GroupRuleGuarantee refStepGood rule := by
  apply guaranteesSplit_good (Q := fun s t p => P s p ∧ t.toRef = Ref.Step.apply s.toRef (step p))
  intro s e t hr
  rcases hc s t e hr with ⟨p, hP, htref, he, hg⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨p, he, hg, hP, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

/-- The first seven property lemmas of the memory group combine into the full bundle. -/
theorem memoryGood : GroupRulesGuarantee refStepGood Memory.memGroupRules := by
  intro name s t e hr
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      have h1 := memoryGuarantee_memorySafe name s t e hr
      have h2 := memoryGuarantee_toctouFree name s t e hr
      have h3 := memoryGuarantee_leakFree name s t e hr
      have h4 := memoryGuarantee_noDownFlow name s t e hr
      have h5 := memoryGuarantee_cryptoHygienic name s t e hr
      have h6 := memoryGuarantee_confinement name s t e hr
      have h7 := memoryGuarantee_erasure name s t e hr
      simp only [he] at h1 h2 h3 h4 h5 h6 h7 ⊢
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Locks and waits: a lock step is good by its Aussage, a wait emits no reference step. -/
theorem lockAcquireGood (rank : Nat → Nat) : GroupRuleGuarantee refStepGood (lockAcquireRule rank) := by
  apply guaranteesSplit_good (α := Nat × Nat) (step := fun p : Nat × Nat => lockAcquireStep rank p.1 p.2)
    (Q := fun s t p => lockAcquireOk rank s p.1 p.2 ∧ t.toRef = Ref.Step.apply s.toRef (lockAcquireStep rank p.1 p.2) ∧
      Ref.lockDisciplineAt s.toRef (lockAcquireStep rank p.1 p.2))
  intro s e t hr
  rcases lockAcquire rank s e t hr with
    ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨(c, l), he, hg, hok, htref, hdis⟩
  · exact Or.inr ⟨k, he, ht⟩

theorem lockReleaseGood : GroupRuleGuarantee refStepGood lockReleaseRule := by
  apply guaranteesSplit_good (α := Nat × Nat) (step := fun p : Nat × Nat => lockReleaseStep p.1 p.2)
    (Q := fun s t p => lockReleaseOk s p.1 p.2 ∧ t.toRef = Ref.Step.apply s.toRef (lockReleaseStep p.1 p.2) ∧
      Ref.lockDisciplineAt s.toRef (lockReleaseStep p.1 p.2))
  intro s e t hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨(c, l), he, hg, hok, htref, hdis⟩
  · exact Or.inr ⟨k, he, ht⟩

theorem waitConditionGood (rank : Nat → Nat) :
    GroupRuleGuarantee refStepGood (waitConditionRule rank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt]
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The outside-question rules emit only `recv` and `ask` steps, which carry all properties. -/
theorem askGood : GroupRuleGuarantee refStepGood askRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hgood | ⟨hnot, he, ht⟩
  · rcases hgood with ⟨_, hcase⟩
    rcases hcase with hA | hB
    · rcases hA with ⟨q, m, _, _, _, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
        Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt,
        Ref.erasureAt, Ref.confinementAt, reduceCtorEq, and_self, and_true, true_and, true_or]
    · rcases hB with ⟨q, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
        Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt,
        Ref.erasureAt, Ref.confinementAt, reduceCtorEq, and_self, and_true, true_and, true_or]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem consumeAnswerGood : GroupRuleGuarantee refStepGood consumeAnswerRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
      Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt,
      Ref.erasureAt, Ref.confinementAt, reduceCtorEq, and_self, and_true, true_and, true_or, consumeStep, deviceTransitionStep]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A send carries no memory, crypto, leak or erasure obligation; its flow and answer duties are
    exactly the emit precondition. -/
theorem emitGood : GroupRuleGuarantee refStepGood emitRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Ref.memorySafeAt]
    · cases authBy with
      | none => simp only [Ref.toctouFreeAt]
      | some a => simpa only [Ref.toctouFreeAt] using hpre.2 a rfl
    · simp only [Ref.leakFreeAt]
    · exact Or.inr hlabel
    · simp only [Ref.cryptoHygienicAt]
    · simp only [Ref.confinementAt]
    · simp only [Ref.erasureAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem releaseGood : GroupRuleGuarantee refStepGood releaseRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
      Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt,
      Ref.erasureAt, Ref.confinementAt, reduceCtorEq, and_self, and_true, true_and, true_or, consumeStep, deviceTransitionStep]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Device control: a phase is a plain step; a grant or take-back carries its authority premise. -/
theorem deviceTransitionGood : GroupRuleGuarantee refStepGood deviceTransitionRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
      Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt,
      Ref.erasureAt, Ref.confinementAt, reduceCtorEq, and_self, and_true, true_and, true_or, consumeStep, deviceTransitionStep]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem deviceLendGood : GroupRuleGuarantee refStepGood deviceLendRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
      Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt,
      Ref.erasureAt, Ref.confinementAt, reduceCtorEq, and_self, and_true, true_and, true_or, consumeStep, deviceTransitionStep]
    exact hok.2.2
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem deviceTakeBackGood : GroupRuleGuarantee refStepGood deviceTakeBackRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, deviceTakeBackStep,
      Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt,
      Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, reduceCtorEq,
      and_self, and_true, true_and, true_or]
    exact hok.2.2.1
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Device reads and writes carry every property except cryptographic hygiene. -/
theorem deviceReadGoodNoCrypto : GroupRuleGuarantee goodNoCrypto deviceReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, goodNoCrypto, Ref.leakFreeAt, Ref.erasureAt]
    refine ⟨devAccessSafe s c dev (s.shared.devices dev) .read cap (Or.inl hok.2) hloc husable ?_,
      ?_, trivial, ?_, ?_, trivial⟩
    · intro h
      cases h
    · simp only [Ref.toctouFreeAt]
    · simp only [Ref.noDownFlowAt]
    · simp only [Ref.confinementAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem deviceWriteGoodNoCrypto : GroupRuleGuarantee goodNoCrypto deviceWriteRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, goodNoCrypto, Ref.leakFreeAt, Ref.erasureAt]
    refine ⟨devAccessSafe s c dev value .write cap (Or.inr hok.2) hloc husable ?_,
      ?_, trivial, ?_, ?_, trivial⟩
    · intro _
      exact hwrite
    · simp only [Ref.toctouFreeAt]
    · simp only [Ref.noDownFlowAt]
    · simp only [Ref.confinementAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem deviceFallibleReadGoodNoCrypto : GroupRuleGuarantee goodNoCrypto deviceFallibleReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, goodNoCrypto, Ref.leakFreeAt, Ref.erasureAt]
    refine ⟨devAccessSafe s c dev (s.shared.devices dev) .read cap (Or.inl hok.2) hloc husable ?_,
      ?_, trivial, ?_, ?_, trivial⟩
    · intro h
      cases h
    · simp only [Ref.toctouFreeAt]
    · simp only [Ref.noDownFlowAt]
    · simp only [Ref.confinementAt]
  · rcases hr with ⟨dev, hok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem deviceConsumeGoodNoCrypto : GroupRuleGuarantee goodNoCrypto deviceConsumeRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, goodNoCrypto, Ref.leakFreeAt, Ref.erasureAt]
    refine ⟨devAccessSafe s c dev m.payload .read cap (Or.inl hok.1) hloc husable ?_,
      ?_, trivial, ?_, ?_, trivial⟩
    · intro h
      cases h
    · simpa only [Ref.toctouFreeAt] using hok.2.2.2.2
    · simp only [Ref.noDownFlowAt]
    · simp only [Ref.confinementAt]
  · rcases hr with ⟨hhandle, hnotok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hnohandle, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The ten part-two rules are the proven `StepRuleCase` bundles over the empty scaffold. -/
theorem partTwoGood : GroupRulesGuarantee refStepGood Group.externalGroupRules := by
  intro name
  cases name <;>
    simp only [Group.externalGroupRules, Group.externalRules, GroupRules.rule, noRule]
  all_goals first
    | exact stepRuleCase_good Group.map_case
    | exact stepRuleCase_good Group.unmap_case
    | exact stepRuleCase_good Group.protect_case
    | exact stepRuleCase_good Group.flush_case
    | exact stepRuleCase_good Group.stateDecl_case
    | exact stepRuleCase_good Group.jump_case
    | exact stepRuleCase_good Group.jumpLong_case
    | exact stepRuleCase_good Group.entryDecl_case
    | exact stepRuleCase_good Group.waitInterrupt_case
    | exact stepRuleCase_good Group.stopCore_case
    | exact noRule_guarantee refStepGood

end Gabbro.Core.Base.Impl
