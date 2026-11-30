module

public import Core.Trusted.Proofs.System.Refines
public import Core.Trusted.Proofs.System.Safety
public import Core.Trusted.Proofs.Ref.SimulationProofs
public import Core.Trusted.Proofs.System.Group.Memory.Bundle
public import Core.Trusted.Proofs.System.Group.Memory.Satisfiable

/-
  The memory group's two premise bundles are discharged against its real rules. The access premise
  now requires the newest answer and refuses a key cell, so every installed rule carries the `Ref`
  properties it emits and no second rule record is needed. The witness run exercises both an
  answer-supported access and an access resting on a replaced answer, which is refused.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The memory scaffold fills fourteen fields; every other field stays closed. -/
theorem memoryRefinesRules : GroupRulesRefinesAussage Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule]
  all_goals first
    | exact memSilentRule_refines
    | exact memRule_refines _ _ _
    | exact noRule_refines

/-- A memory rule whose guard implies `P` carries `P` at the pre-state; errors carry none. -/
theorem memGuard_guarantee {P : Ref.State → Ref.Step → Prop} {shape : Ref.Step → Prop}
    {prop : BaseSystem → Ref.Step → Prop} {kind : BaseSystem → Ref.Step → ErrorKind}
    (hP : ∀ (s : BaseSystem) (step : Ref.Step), Memory.memGuard shape prop s step → P s.toRef step) :
    GroupRuleGuarantee P (Memory.memRule shape prop kind) := by
  intro s t e hr
  rcases hr with ⟨step, hr⟩
  rcases hr with ⟨hg, he, ht⟩ | ⟨hng, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s step hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A silent rule carries no property because it emits no event. -/
theorem silentRule_guarantee (P : Ref.State → Ref.Step → Prop) :
    GroupRuleGuarantee P Memory.silentRule := by
  intro s t e hr
  rcases hr with ⟨he, ht⟩
  rw [he]
  simp only [BaseEvent.toRefOpt]

/-- A closed rule never fires. -/
theorem noRule_guarantee (P : Ref.State → Ref.Step → Prop) : GroupRuleGuarantee P noRule := by
  intro s t e hr
  cases hr

/-- Every field of the real memory record carries memory safety. -/
theorem memoryGuarantee_memorySafe : GroupRulesGuarantee Ref.memorySafeAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, hprop⟩
    cases step <;>
      simp only [Ref.memorySafeAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
        Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
        Memory.takeBackProp, Memory.stepMemorySafe, Memory.stepRaceFree, Memory.stepToctouFree,
        Memory.stepCryptoHygienic, Memory.stepConfinement, Ref.toctouFreeAt, Ref.cryptoHygienicAt,
        Ref.confinementAt] at hshape hprop ⊢
    all_goals first
      | exact hprop.1
      | exact hprop.1.1
      | trivial

/-- Every field of the real memory record carries toctou freedom. -/
theorem memoryGuarantee_toctouFree : GroupRulesGuarantee Ref.toctouFreeAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, hprop⟩
    cases step <;>
      simp only [Ref.toctouFreeAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
        Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
        Memory.takeBackProp, Memory.stepMemorySafe, Memory.stepRaceFree, Memory.stepToctouFree,
        Memory.stepCryptoHygienic, Memory.stepConfinement, Ref.memorySafeAt, Ref.cryptoHygienicAt,
        Ref.confinementAt] at hshape hprop ⊢
    all_goals first
      | exact hprop.2.2.1
      | exact hprop.2.1
      | trivial

/-- Every field of the real memory record carries leak freedom. -/
theorem memoryGuarantee_leakFree : GroupRulesGuarantee Ref.leakFreeAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, _⟩
    cases step <;>
      simp only [Ref.leakFreeAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape] at hshape ⊢

/-- Every field of the real memory record carries the no-down-flow property. -/
theorem memoryGuarantee_noDownFlow : GroupRulesGuarantee Ref.noDownFlowAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, _⟩
    cases step <;>
      simp only [Ref.noDownFlowAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape] at hshape ⊢

/-- Every field of the real memory record carries cryptographic hygiene. -/
theorem memoryGuarantee_cryptoHygienic : GroupRulesGuarantee Ref.cryptoHygienicAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, hprop⟩
    cases step <;>
      simp only [Ref.cryptoHygienicAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
        Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
        Memory.takeBackProp, Memory.stepMemorySafe, Memory.stepRaceFree, Memory.stepToctouFree,
        Memory.stepCryptoHygienic, Memory.stepConfinement, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.confinementAt] at hshape hprop ⊢
    all_goals first
      | exact hprop.2.2.2
      | trivial

/-- Every field of the real memory record carries confinement. -/
theorem memoryGuarantee_confinement : GroupRulesGuarantee Ref.confinementAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, hprop⟩
    cases step <;>
      simp only [Ref.confinementAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
        Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
        Memory.takeBackProp, Memory.stepMemorySafe, Memory.stepRaceFree, Memory.stepToctouFree,
        Memory.stepCryptoHygienic, Memory.stepConfinement, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.cryptoHygienicAt] at hshape hprop ⊢
    all_goals first
      | exact hprop.2.2
      | trivial

/-- Every field of the real memory record carries erasure. -/
theorem memoryGuarantee_erasure : GroupRulesGuarantee Ref.erasureAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, _⟩
    cases step <;>
      simp only [Ref.erasureAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape] at hshape ⊢

/-- The answer that first authorises an access, and the newer answer to the same question. -/
def memAnsOld : Ref.Msg := { qid := 7, label := 0, payload := 1 }
def memAnsNew : Ref.Msg := { qid := 7, label := 0, payload := 2 }

/-- A writable handle to a live data region, and the read event through it. -/
def memCap : Ref.Cap := { loc := 10, gen := 0, write := true }
def memDataCell : Ref.Cell :=
  { size := 8, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }
def memEvent : Ref.Event := { ctx := 0, kind := .read, loc := 10, order := .rlx, value := 0, rf := none }

/-- One live data region, a usable handle and two answers to one question; the newer answer is last. -/
def ansStart : BaseSystem :=
  { contexts := fun c => match c with | 0 => some c0 | _ => none
    domain := fun c => c
    status := fun _ => .running
    shared := { Shared.empty (fun c => c) with
      cells := fun b => if b = 10 then some memDataCell else none
      held := fun c => if c = 0 then [memCap] else []
      answered := [memAnsOld, memAnsNew] } }

/-- The access authorised by the newest answer. -/
def ansGoodStep : Ref.Step := .access 0 memCap memEvent (some memAnsNew) 1

/-- The access resting on the answer that the newer one replaced. -/
def ansStaleStep : Ref.Step := .access 0 memCap memEvent (some memAnsOld) 1

def ansMid : BaseSystem := Memory.applyRefStep ansStart ansGoodStep

theorem ansGuardGood : Memory.memGuard Memory.readShape Memory.accessProp ansStart ansGoodStep := by
  unfold Memory.memGuard Memory.contextAlive Memory.accessProp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ansGoodStep, Ref.Step.ctx, ansStart]
    exact ⟨c0, rfl⟩
  · simp only [Memory.readShape, ansGoodStep, memEvent]
  · unfold Memory.stepMemorySafe Ref.memorySafeAt Ref.Usable
    simp only [ansGoodStep, ansStart, BaseSystem.toRef, memCap, memEvent, memDataCell,
      if_pos, List.mem_singleton, Ref.AccessKind.writes]
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · exact ⟨memDataCell, rfl, rfl, rfl⟩
    · refine ⟨memDataCell, rfl, by decide, by decide, ?_⟩
      intro h
      cases h
  · unfold Memory.stepRaceFree Ref.Race
    intro i j hr
    simp only [ansStart, Shared.empty, List.getElem?_nil] at hr
    rcases hr with ⟨a, b, hnone, _⟩
    cases hnone
  · unfold Memory.stepToctouFree
    simp only [ansGoodStep, Ref.toctouFreeAt, Ref.NewestAnswer, ansStart, BaseSystem.toRef,
      memAnsOld, memAnsNew, List.filter_cons, List.filter_nil, List.getLast?_cons, List.getLast?_nil,
      Option.getD_none, Option.getD_some, decide_eq_true_eq, if_pos]
  · unfold Memory.stepCryptoHygienic Ref.cryptoHygienicAt
    simp only [ansGoodStep, ansStart, BaseSystem.toRef, memCap, if_pos]
    intro cell hcell
    cases hcell
    decide

theorem ansGuardStale : ¬ Memory.memGuard Memory.readShape Memory.accessProp ansMid ansStaleStep := by
  intro h
  have ht : Memory.stepToctouFree ansMid ansStaleStep := h.2.2.2.2.1
  have hn : Ref.NewestAnswer ansMid.toRef memAnsOld := by
    simpa only [Memory.stepToctouFree, Ref.toctouFreeAt, ansStaleStep] using ht
  have hne : ¬ Ref.NewestAnswer ansMid.toRef memAnsOld := by
    rw [ansMid, Memory.applyRefStep_toRef]
    simp only [ansGoodStep, Ref.Step.apply, Ref.State.charge, Ref.upd, ansStart, BaseSystem.toRef,
      Ref.NewestAnswer, memAnsOld, memAnsNew]
    intro h
    cases h
  exact hne hn

theorem ansStepGood : SysStep ansStart (some (.ref ansGoodStep)) ansMid := by
  apply SysStep.memStep Memory.memGroupRules .load
  simp only [GroupRules.rule, Memory.memGroupRules, Memory.memoryRules, Memory.memLoadRule, Memory.memRule]
  exact ⟨ansGoodStep, Or.inl ⟨ansGuardGood, rfl, rfl⟩⟩

theorem ansStepStale :
    SysStep ansMid (some (.error (Memory.accessErrorKind ansMid ansStaleStep))) ansMid := by
  apply SysStep.memStep Memory.memGroupRules .load
  simp only [GroupRules.rule, Memory.memGroupRules, Memory.memoryRules, Memory.memLoadRule, Memory.memRule]
  exact ⟨ansStaleStep, Memory.memStepRule_error _ _ _ _ _ ansGuardStale⟩

/-- A run with an answer-supported access that fires and a stale-answer access that is refused. -/
def MemoryAnswerErfuellbarAussage : Prop :=
  ∃ (s t : BaseSystem) (e1 e2 : Option BaseEvent),
    s.contexts 0 = some c0 ∧
    SysStep s e1 t ∧ SysStep t e2 t ∧ SysRun s [e1, e2] t ∧
    e1 = some (.ref ansGoodStep) ∧ e2 = some (.error (Memory.accessErrorKind t ansStaleStep))

theorem memoryAnswer_erfuellbar : MemoryAnswerErfuellbarAussage := by
  refine ⟨ansStart, ansMid, some (.ref ansGoodStep),
    some (.error (Memory.accessErrorKind ansMid ansStaleStep)), ?_, ansStepGood, ansStepStale, ?_, rfl, rfl⟩
  · simp only [ansStart]
  · exact SysRun.cons ansStepGood (SysRun.cons ansStepStale (SysRun.nil _))

/-- A system run over the real rules refines a reference run that is toctou free and cryptographically
    hygienic, with no extra premise on the run. -/
def MemoryRunGuaranteeAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules Memory.memGroupRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
      Ref.ToctouFree s.toRef steps ∧ Ref.CryptoHygienic s.toRef steps

theorem memoryRun_toctou_crypto : MemoryRunGuaranteeAussage := by
  intro s u es hrun huses
  have hgood : GroupRulesGuarantee
      (fun st step => Ref.toctouFreeAt st step ∧ Ref.cryptoHygienicAt st step)
      Memory.memGroupRules := by
    intro name s t e hr
    cases he : BaseEvent.toRefOpt e with
    | none => simp only [he]
    | some step =>
        have h1 := memoryGuarantee_toctouFree name s t e hr
        have h2 := memoryGuarantee_cryptoHygienic name s t e hr
        simp only [he] at h1 h2 ⊢
        exact ⟨h1, h2⟩
  rcases simulates_allSteps (rulesStep_simulates Memory.memGroupRules memoryRefinesRules)
      (rulesStep_visible (P := fun st step => Ref.toctouFreeAt st step ∧ Ref.cryptoHygienicAt st step)
        hgood memoryRefinesRules) (sysRun_reaches Memory.memGroupRules huses) with
    ⟨steps, hfinal, hall⟩
  refine ⟨steps, hfinal, ?_, ?_⟩
  · exact fun k st hk => (hall k st hk).1
  · exact fun k st hk => (hall k st hk).2

/-- The pin root of the memory discharge against the real rules. -/
def MemoryDischargeAussage : Prop :=
  MemoryAnswerErfuellbarAussage ∧ MemoryRunGuaranteeAussage ∧
    GroupRulesRefinesAussage Memory.memGroupRules ∧
    GroupRulesGuarantee Ref.memorySafeAt Memory.memGroupRules ∧
    GroupRulesGuarantee Ref.toctouFreeAt Memory.memGroupRules ∧
    GroupRulesGuarantee Ref.leakFreeAt Memory.memGroupRules ∧
    GroupRulesGuarantee Ref.noDownFlowAt Memory.memGroupRules ∧
    GroupRulesGuarantee Ref.cryptoHygienicAt Memory.memGroupRules ∧
    GroupRulesGuarantee Ref.confinementAt Memory.memGroupRules ∧
    GroupRulesGuarantee Ref.erasureAt Memory.memGroupRules

theorem memoryDischarge : MemoryDischargeAussage := by
  exact ⟨memoryAnswer_erfuellbar, memoryRun_toctou_crypto, memoryRefinesRules,
    memoryGuarantee_memorySafe, memoryGuarantee_toctouFree, memoryGuarantee_leakFree,
    memoryGuarantee_noDownFlow, memoryGuarantee_cryptoHygienic, memoryGuarantee_confinement,
    memoryGuarantee_erasure⟩

end Gabbro.Core.Base.Impl
