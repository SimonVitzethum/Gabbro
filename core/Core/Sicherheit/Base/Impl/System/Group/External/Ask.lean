module

public import Core.Sicherheit.Base.Impl.System.Group.External.CommonExt1

/-
  Outside questions and answer consumption. `ask` is modelled as the arrival of one answer
  (`Ref.Step.recv`) plus an else channel that removes the question without an effect. The question
  itself has no reference step: `Ref` knows messages and question ids but not question registration,
  which stays a gap field of `Shared` (reported to the lead). `consumeAnswer` is a pure check that an
  answer belongs to the asking context and is still the newest one; it emits no reference step and
  changes no state, so it can hide no effect.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A question is registered for a context. -/
def askPre (s : BaseSystem) (c : Ref.Ctx) : Prop :=
  hasContext s c ∧ ∃ q, q ∈ s.shared.questions ∧ q.ctx = c

/-- The rule of an outside question: an answer arrives, the else channel removes the question, or a
    question with no registered owner is an effect from an answer that has no valid provenance. -/
def askRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (askPre s c ∧
    ((∃ (q : BQuestion) (m : Ref.Msg),
        q ∈ s.shared.questions ∧ q.ctx = c ∧ q.qid = m.qid ∧ q.label = m.label ∧
        m ∉ s.shared.answered ∧
        e = some (BaseEvent.ref (Ref.Step.recv c m)) ∧
        t = { s.applyStep (Ref.Step.recv c m) with
              shared := { (s.applyStep (Ref.Step.recv c m)).shared with
                questions := dropQuestion s.shared.questions q } })
      ∨ (∃ q : BQuestion,
          q ∈ s.shared.questions ∧ q.ctx = c ∧ e = none ∧
          t = { s with shared := { s.shared with questions := dropQuestion s.shared.questions q } })))
  ∨ (¬ askPre s c ∧ e = some (BaseEvent.error ErrorKind.effectFromOlderAnswer) ∧ t = s)

/-- The ask rule lifted to act in any context. -/
def askRule : GroupRule := inAnyContext askRuleAt

/-- Fill only the ask field of a group rule record. -/
def askRules (r : GroupRules) : GroupRules := { r with ask := askRule }

/-- The success precondition of consuming an answer: it belongs to a question of the context, it has
    arrived, and no newer answer to that question has replaced it. -/
def consumePre (s : BaseSystem) (c : Ref.Ctx) (m : Ref.Msg) : Prop :=
  hasContext s c ∧ ∃ q : BQuestion,
    q ∈ s.shared.questions ∧ q.ctx = c ∧ q.qid = m.qid ∧
    m ∈ s.shared.answered ∧ Ref.NewestAnswer s.toRef m

/-- Consuming a newest answer is a pure check; an answer with no such owner or a replaced answer is
    an effect from an older answer. -/
def consumeAnswerRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ m : Ref.Msg, consumePre s c m ∧ e = none ∧ t = s)
  ∨ (¬ (∃ m : Ref.Msg, consumePre s c m) ∧
      e = some (BaseEvent.error ErrorKind.effectFromOlderAnswer) ∧ t = s)

/-- The consume rule lifted to act in any context. -/
def consumeAnswerRule : GroupRule := inAnyContext consumeAnswerRuleAt

/-- Fill only the consumeAnswer field of a group rule record. -/
def consumeAnswerRules (r : GroupRules) : GroupRules := { r with consumeAnswer := consumeAnswerRule }

/-- Every non-error step of ask and consume satisfies the common reference compatibility contract. -/
def AskToRefAussage : Prop :=
  (∀ s c e t, askRuleAt c s e t → ToRefCompatAussage s t e) ∧
  (∀ s c e t, consumeAnswerRuleAt c s e t → ToRefCompatAussage s t e)

theorem ask_consume_toRef : AskToRefAussage := by
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hgood | ⟨hnot, herr, ht⟩
      · rcases hgood with ⟨hpre, hcase⟩
        rcases hcase with hA | hB
        · rcases hA with ⟨q, m, hq, hqc, hqid, hlabel, hfresh, heq, ht⟩
          rw [heq] at hst
          simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
          subst st
          subst t
          constructor
          · simp only [BaseSystem.toRef, BaseSystem.applyStep, Shared.copyFrom, Ref.Step.apply, Ref.State.charge, Ref.State.mk.injEq, true_and]
          · simp only [Ref.memorySafeAt, Ref.toctouFreeAt, Ref.noDownFlowAt, Ref.confinementAt, true_and]
        · rcases hB with ⟨q, hq, hqc, heq, ht⟩
          rw [heq] at hst
          cases hst
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with hgood | ⟨hnot, herr, ht⟩
      · rcases hgood with ⟨hpre, hcase⟩
        rcases hcase with hA | hB
        · rcases hA with ⟨q, m, hq, hqc, hqid, hlabel, hfresh, heq, ht⟩
          rw [heq] at hk
          cases hk
        · rcases hB with ⟨q, hq, hqc, heq, ht⟩
          rw [heq] at hk
          cases hk
      · rw [herr] at hk
        cases hk
        exact ht
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with ⟨m, hpre, heq, ht⟩ | ⟨hnot, herr, ht⟩
      · rw [heq] at hst
        cases hst
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with ⟨m, hpre, heq, ht⟩ | ⟨hnot, herr, ht⟩
      · rw [heq] at hk
        cases hk
      · rw [herr] at hk
        cases hk
        exact ht

/-- An error step occurs exactly when the success precondition of the rule fails. -/
def AskErrorIffAussage : Prop :=
  (∀ s c, (∃ e t, askRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔ ¬ askPre s c) ∧
  (∀ s c, (∃ e t, consumeAnswerRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ m : Ref.Msg, consumePre s c m))

theorem ask_error_iff : AskErrorIffAussage := by
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hgood | ⟨hnot, herr, ht⟩
      · rcases hgood with ⟨hpre, hcase⟩
        rcases hcase with hA | hB
        · rcases hA with ⟨q, m, hq, hqc, hqid, hlabel, hfresh, heq, ht⟩
          rw [heq] at hk
          cases hk
        · rcases hB with ⟨q, hq, hqc, heq, ht⟩
          rw [heq] at hk
          cases hk
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.effectFromOlderAnswer), s, ?_, ?_⟩
      · exact Or.inr ⟨hnot, rfl, rfl⟩
      · exact ⟨ErrorKind.effectFromOlderAnswer, rfl⟩
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with ⟨m, hpre, heq, ht⟩ | ⟨hnot, herr, ht⟩
      · rw [heq] at hk
        cases hk
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.effectFromOlderAnswer), s, ?_, ?_⟩
      · exact Or.inr ⟨hnot, rfl, rfl⟩
      · exact ⟨ErrorKind.effectFromOlderAnswer, rfl⟩

/-- An answer may authorise an effect only while it is the newest answer to its question. -/
def ConsumeToctouAussage : Prop := ∀ s c m, consumePre s c m →
  Ref.toctouFreeAt s.toRef (Ref.Step.access c (⟨m.qid, 0, false, 0⟩ : Ref.Cap)
    (⟨c, .read, m.qid, .sc, m.payload, none⟩ : Ref.Event) (some m) 0) ∧
  Ref.toctouFreeAt s.toRef (Ref.Step.send c m 0 false (some m)) ∧
  Ref.toctouFreeAt s.toRef (Ref.Step.grant c 1 (⟨m.qid, 0, false, 0⟩ : Ref.Cap) (some m))

theorem consumeAnswer_toctou : ConsumeToctouAussage := by
  intro s c m hpre
  rcases hpre with ⟨hctx, q, hq, hqc, hqid, hmem, hnewest⟩
  simp only [Ref.toctouFreeAt, hnewest, and_self]

/-- A successful ask changes only the question list and the answered list; a consume changes nothing. -/
def AskFrameAussage : Prop :=
  (∀ s c e t, askRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧
    t.shared.cells = s.shared.cells ∧ t.shared.word = s.shared.word ∧
    t.shared.held = s.shared.held ∧ t.shared.events = s.shared.events ∧
    t.shared.elapsed = s.shared.elapsed ∧ t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.ended = s.shared.ended ∧ t.shared.lockOwner = s.shared.lockOwner ∧
    t.shared.lockQueue = s.shared.lockQueue ∧ t.shared.devices = s.shared.devices ∧
    t.shared.coreOf = s.shared.coreOf) ∧
  (∀ s c e t, consumeAnswerRuleAt c s e t → t = s)

theorem ask_frame : AskFrameAussage := by
  constructor
  · intro s c e t hrule
    rcases hrule with hgood | ⟨hnot, herr, ht⟩
    · rcases hgood with ⟨hpre, hcase⟩
      rcases hcase with hA | hB
      · rcases hA with ⟨q, m, hq, hqc, hqid, hlabel, hfresh, heq, ht⟩
        subst t
        simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, Ref.State.mk.injEq, true_and]
      · rcases hB with ⟨q, hq, hqc, heq, ht⟩
        subst t
        simp only [Shared.copyFrom, BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
    · rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
  · intro s c e t hrule
    rcases hrule with ⟨m, hpre, heq, ht⟩ | ⟨hnot, herr, ht⟩
    · exact ht
    · exact ht

end Gabbro.Core.Base.Impl
