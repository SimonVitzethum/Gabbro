module

public import Core.Trusted.Proofs.System.Group.External.CommonExt1
public import Core.Trusted.Proofs.System.Group.CommonRef
public import Core.Trusted.Properties2
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  Outside questions and answer consumption. An answer arrival is a `Ref.Step.recv`; the else channel
  that removes an unanswered question is a real `Ref.Step.ask`, so question registration reaches the
  projection. Consuming the newest answer is a `Ref.Step.recv` whose question id was registered, which
  is exactly `Ref.askProvenanceAt`. Every error leaves the state unchanged.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Base.Impl.Group

/-- A question is registered for a context. -/
def askPre (s : BaseSystem) (c : Ref.Ctx) : Prop :=
  hasContext s c ∧ ∃ q, q ∈ s.shared.questions ∧ q.ctx = c

/-- The rule of an outside question: an answer arrives, the else channel removes the question, or a
    question with no registered owner is an effect from an answer that has no valid provenance. -/
def askRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (askPre s c ∧
    ((∃ (q : BQuestion) (m : Ref.Msg),
        q ∈ s.shared.questions ∧ q.ctx = c ∧ q.qid = m.qid ∧ q.label = m.label ∧
        m ∉ s.shared.answered ∧ m.qid ∈ s.shared.asked ∧
        e = some (BaseEvent.ref (Ref.Step.recv c m)) ∧
        t = { s.applyStep (Ref.Step.recv c m) with
              shared := { (s.applyStep (Ref.Step.recv c m)).shared with
                questions := dropQuestion s.shared.questions q } })
      ∨ (∃ q : BQuestion,
          q ∈ s.shared.questions ∧ q.ctx = c ∧
          e = some (.ref (Ref.Step.ask c q.qid)) ∧
          t = let u := s.applyStep (Ref.Step.ask c q.qid)
              { u with shared := { u.shared with questions := dropQuestion s.shared.questions q } })))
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

/-- The reference step of a consumed answer; its provenance is the registered question id. -/
def consumeStep (c : Ref.Ctx) (m : Ref.Msg) : Ref.Step := Ref.Step.recv c m

/-- An answer may be consumed only when its owner asked the question and the id was registered. -/
def consumeAnswerOk (s : BaseSystem) (c : Ref.Ctx) (m : Ref.Msg) : Prop :=
  consumePre s c m ∧ m.qid ∈ s.shared.asked

/-- A registered newest answer is consumed by a real `Ref.Step.recv`; an unregistered or replaced
    answer is an effect from an older answer. -/
def consumeAnswerRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ m : Ref.Msg, consumeAnswerOk s c m ∧
    e = some (.ref (consumeStep c m)) ∧ t = s.applyStep (consumeStep c m))
  ∨ (¬ (∃ m : Ref.Msg, consumeAnswerOk s c m) ∧
      e = some (BaseEvent.error ErrorKind.effectFromOlderAnswer) ∧ t = s)

/-- The consume rule lifted to act in any context. -/
def consumeAnswerRule : GroupRule := inAnyContext consumeAnswerRuleAt

/-- Fill only the consumeAnswer field of a group rule record. -/
def consumeAnswerRules (r : GroupRules) : GroupRules := { r with consumeAnswer := consumeAnswerRule }

/-- The ask premise of the else channel registers a question with a fresh id. -/
def askElseOk (s : BaseSystem) (c : Ref.Ctx) (q : BQuestion) : Prop :=
  q ∈ s.shared.questions ∧ q.ctx = c ∧ q.qid ∉ s.shared.asked

/-- A successful answer arrival or question registration projects onto its `Ref` application and
    satisfies the common guarantees; consuming a registered answer satisfies `askProvenanceAt`. -/
def AskStepAussage : Prop :=
  (∀ s c e t, askRuleAt c s e t →
    (∀ st, BaseEvent.toRefOpt e = some st →
      t.toRef = Ref.Step.apply s.toRef st ∧
      RefGuarantees s.toRef st) ∧
    (∀ k, e = some (BaseEvent.error k) → t = s)) ∧
  (∀ s c e t, consumeAnswerRuleAt c s e t →
    (∃ m, consumeAnswerOk s c m ∧ e = some (.ref (consumeStep c m)) ∧
      t.toRef = Ref.Step.apply s.toRef (consumeStep c m) ∧
      Ref.askProvenanceAt s.toRef (consumeStep c m) ∧
      RefGuarantees s.toRef (consumeStep c m)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s))

theorem ask_step : AskStepAussage := by
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hgood | ⟨hnot, herr, ht⟩
      · rcases hgood with ⟨_, hcase⟩
        rcases hcase with hA | hB
        · rcases hA with ⟨q, m, _, _, _, _, _, _, heq, ht⟩
          rw [heq] at hst
          simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
          subst st
          constructor
          · rw [ht]
            simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
              Ref.State.charge, Ref.State.mk.injEq, true_and]
          · simp only [RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
              Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self]
        · rcases hB with ⟨q, _, _, heq, ht⟩
          rw [heq] at hst
          simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
          subst st
          constructor
          · rw [ht]
            simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
              Ref.State.charge, Ref.State.mk.injEq, true_and]
          · simp only [RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
              Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self]
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with hgood | ⟨hnot, herr, ht⟩
      · rcases hgood with ⟨_, hcase⟩
        rcases hcase with hA | hB
        · rcases hA with ⟨q, m, _, _, _, _, _, _, heq, _⟩
          rw [heq] at hk
          cases hk
        · rcases hB with ⟨q, _, _, heq, _⟩
          rw [heq] at hk
          cases hk
      · rw [herr] at hk
        cases hk
        exact ht
  · intro s c e t hrule
    rcases hrule with ⟨m, hok, he, ht⟩ | ⟨_, he, ht⟩
    · left
      refine ⟨m, hok, he, ?_, ?_, ?_⟩
      · rw [ht]
        exact toRef_applyStep s _
      · rcases hok with ⟨_, hqid⟩
        simpa only [consumeStep, Ref.askProvenanceAt, BaseSystem.toRef] using hqid
      · simp only [consumeStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
          Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt,
          Ref.confinementAt, and_self]
    · exact Or.inr ⟨ErrorKind.effectFromOlderAnswer, he, ht⟩

/-- A question is answered by a registered id and consumed from a live context. -/
theorem ask_consume_erfuellbar :
    (∃ (s : BaseSystem) (c : Ref.Ctx), askPre s c) ∧
    (∃ (s : BaseSystem) (c : Ref.Ctx) (m : Ref.Msg), consumeAnswerOk s c m) := by
  let q : BQuestion := ⟨0, 7, 0⟩
  let m : Ref.Msg := ⟨7, 0, 42⟩
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        questions := [q]
        asked := [7]
        answered := [m] } }
  constructor
  · refine ⟨s, 0, ?_⟩
    refine ⟨⟨c0, by simp only [s, if_pos]⟩, q, ?_, ?_⟩
    · simp only [s, q, List.mem_singleton]
    · simp only [q]
  · refine ⟨s, 0, m, ?_⟩
    refine ⟨?_, ?_⟩
    · refine ⟨⟨c0, by simp only [s, if_pos]⟩, q, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s, q, List.mem_singleton]
      · simp only [q, m]
      · simp only [q, m]
      · simp only [s, m, List.mem_singleton]
      · unfold Ref.NewestAnswer
        rw [show s.toRef.answered = [m] from by simp only [BaseSystem.toRef, s]]
        simp only [List.filter_cons, List.filter_nil]
        rw [show decide True = true from rfl]
        rfl
    · simp only [s, m, List.mem_singleton]

/-- Every non-error step of ask and consume satisfies the common reference compatibility contract. -/
def AskToRefAussage : Prop :=
  (∀ s c e t, askRuleAt c s e t → ToRefCompatAussage s t e) ∧
  (∀ s c e t, consumeAnswerRuleAt c s e t → ToRefCompatAussage s t e)

theorem ask_consume_toRef : AskToRefAussage := by
  have hs := ask_step
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases (hs.1 s c e t hrule).1 st hst with ⟨htref, hguar⟩
      refine ⟨htref, ?_⟩
      exact ⟨hguar.1, hguar.2.1, hguar.2.2.2.1, hguar.2.2.2.2.2.2⟩
    · exact (hs.1 s c e t hrule).2
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with ⟨m, hok, he, ht⟩ | ⟨_, he, ht⟩
      · rw [he] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        constructor
        · rw [ht]
          exact toRef_applyStep s _
        · simp only [consumeStep, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.noDownFlowAt,
            Ref.confinementAt, and_self]
      · rw [he] at hst
        simp only [BaseEvent.toRefOpt, errorToRef] at hst
        cases hst
    · intro k hk
      rcases hrule with ⟨m, hok, he, ht⟩ | ⟨_, he, ht⟩
      · rw [he] at hk
        cases hk
      · rw [he] at hk
        cases hk
        exact ht

/-- An error step occurs exactly when the success precondition of the rule fails. -/
def AskErrorIffAussage : Prop :=
  (∀ s c, (∃ e t, askRuleAt c s e t ∧
      e = some (BaseEvent.error ErrorKind.effectFromOlderAnswer)) ↔ ¬ askPre s c) ∧
  (∀ s c, (∃ e t, consumeAnswerRuleAt c s e t ∧
      e = some (BaseEvent.error ErrorKind.effectFromOlderAnswer)) ↔
    ¬ (∃ m : Ref.Msg, consumeAnswerOk s c m))

theorem ask_error_iff : AskErrorIffAussage := by
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, he⟩
      rcases hrule with hgood | ⟨hnot, herr, ht⟩
      · rcases hgood with ⟨_, hcase⟩
        rcases hcase with hA | hB
        · rcases hA with ⟨q, m, _, _, _, _, _, _, heq, _⟩
          rw [heq] at he
          cases he
        · rcases hB with ⟨q, _, _, heq, _⟩
          rw [heq] at he
          cases he
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.effectFromOlderAnswer), s, ?_, rfl⟩
      exact Or.inr ⟨hnot, rfl, rfl⟩
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, he⟩
      rcases hrule with ⟨m, hok, heq, ht⟩ | ⟨hnot, herr, ht⟩
      · rw [heq] at he
        cases he
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.effectFromOlderAnswer), s, ?_, rfl⟩
      exact Or.inr ⟨hnot, rfl, rfl⟩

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
  (∀ s c e t, consumeAnswerRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.cells = s.shared.cells ∧ t.shared.held = s.shared.held ∧
    t.shared.events = s.shared.events ∧ t.shared.elapsed = s.shared.elapsed ∧
    t.shared.noncesSeen = s.shared.noncesSeen ∧ t.shared.ended = s.shared.ended ∧
    t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
    t.shared.questions = s.shared.questions ∧ t.shared.devices = s.shared.devices ∧
    t.shared.coreOf = s.shared.coreOf)

theorem ask_frame : AskFrameAussage := by
  constructor
  · intro s c e t hrule
    rcases hrule with hgood | ⟨hnot, herr, ht⟩
    · rcases hgood with ⟨_, hcase⟩
      rcases hcase with hA | hB
      · rcases hA with ⟨q, m, _, _, _, _, _, _, heq, ht⟩
        subst t
        simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
          Ref.State.charge, Ref.State.mk.injEq, true_and]
      · rcases hB with ⟨q, _, _, heq, ht⟩
        subst t
        simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
          Ref.State.charge, Ref.State.mk.injEq, true_and]
    · subst t
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
  · intro s c e t hrule
    rcases hrule with ⟨m, hok, heq, ht⟩ | ⟨hnot, herr, ht⟩
    · subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        consumeStep, Ref.State.charge, Ref.State.mk.injEq, true_and]
    · subst t
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]

end Gabbro.Core.Base.Impl
