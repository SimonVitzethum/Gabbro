module

public import Core.Trusted.Proofs.System.Group.External.Ask
public import Core.Trusted.Proofs.System.Group.External.Channel
public import Core.Trusted.Proofs.System.Group.External.DeviceProofs
public import Core.Trusted.Proofs.System.Group.External.DeviceControlProofs
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  The external group's complete rule record. Every field below is filled by one of the group's own
  rule functions; no other field is touched. The non-empty run at the end uses real rules of this
  group in two contexts: an outside answer arrives, one context emits it, and a device register is
  read through a live handle.

  Reference gaps reported to the lead (no `Ref` extension is made here):
  1. question registration has no `Ref.Step`; `ask` records the answer with `recv` and keeps the
     question list as a gap field;
  2. device regions and registers have no `Ref.Step`; device read/write and consume reuse
     `Ref.Step.access` through a device handle, while a phase transition is a non-Ref event and the
     register value stays a gap field;
  3. a device loan needs a revoke/quarantine step in addition to `grant`; take back currently grants
     the handle home and leaves the quarantine contract to the system layer;
  4. `ErrorKind` has no down-flow error, so an emit whose data label exceeds its channel is kept out
     of this relation (the checker refuses it) and a send error is reserved for a stale answer.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Fill all eleven fields owned by the external group; no other field changes. -/
def externalRules (r : GroupRules) : GroupRules :=
  deviceTakeBackRules (deviceLendRules (deviceConsumeRules (deviceTransitionRules
    (deviceFallibleReadRules (deviceWriteRules (deviceReadRules
      (releaseRules (emitRules (consumeAnswerRules (askRules r))))))))))

/-- The eleven fields of `externalRules` are the group's own rules. -/
theorem externalRules_fields (r : GroupRules) :
    (externalRules r).ask = askRule ∧ (externalRules r).consumeAnswer = consumeAnswerRule ∧
    (externalRules r).emit = emitRule ∧ (externalRules r).release = releaseRule ∧
    (externalRules r).deviceRead = deviceReadRule ∧
    (externalRules r).deviceWrite = deviceWriteRule ∧
    (externalRules r).deviceFallibleRead = deviceFallibleReadRule ∧
    (externalRules r).deviceTransition = deviceTransitionRule ∧
    (externalRules r).deviceConsume = deviceConsumeRule ∧
    (externalRules r).deviceLend = deviceLendRule ∧
    (externalRules r).deviceTakeBack = deviceTakeBackRule := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A message used by the non-empty run. -/
def extMsg : Ref.Msg := ⟨7, 0, 99⟩

/-- The question registered for context zero. -/
def extQuestion : BQuestion := ⟨0, 7, 0⟩

/-- The device register and its handle. -/
def extDev : Nat := 42

def extCap : Ref.Cap := ⟨extDev, 1, true, 0⟩

def extCell : Ref.Cell := ⟨4, 0, 1, 0, .device, 0, .live⟩

/-- A shared state with one question, one live device allocation and one held handle. -/
def extShared : Shared :=
  { Shared.empty (fun c => c) with
    questions := [extQuestion]
    asked := [7]
    cells := fun loc => if loc = extDev then some extCell else none
    held := fun c => if c = 0 then [extCap] else []
    devices := fun dev => if dev = extDev then 5 else 0 }

/-- Two live contexts over `extShared`; context zero holds the device handle. -/
def extSystem : BaseSystem :=
  { contexts := fun c => if c = 0 then some c0 else if c = 1 then some c0 else none
    domain := fun c => c
    status := fun _ => .running
    shared := extShared }

/-- The answer-arrival event. -/
def extAskEvent : Option BaseEvent := some (BaseEvent.ref (Ref.Step.recv 0 extMsg))

/-- The state after the answer has arrived and its question has been consumed. -/
def extAfterAsk : BaseSystem :=
  { extSystem.applyStep (Ref.Step.recv 0 extMsg) with shared.questions := [] }

/-- The emit event of context one. -/
def extEmitEvent : Option BaseEvent :=
  some (BaseEvent.ref (Ref.Step.send 1 ⟨0, 0, 123⟩ 0 false none))

/-- The state after context one has emitted on the public channel. -/
def extAfterEmit : BaseSystem :=
  extAfterAsk.applyStep (Ref.Step.send 1 ⟨0, 0, 123⟩ 0 false none)

/-- The device-read event of context zero. -/
def extReadEvent : Option BaseEvent :=
  some (BaseEvent.ref (Ref.Step.access 0 extCap (devEvent 0 extDev 5 .read) none 0))

/-- The state after the device register has been read. -/
def extAfterRead : BaseSystem :=
  extAfterEmit.applyStep (Ref.Step.access 0 extCap (devEvent 0 extDev 5 .read) none 0)

/-- The answer-arrival rule of the run. -/
theorem extAskStep : SysStep extSystem extAskEvent extAfterAsk := by
  apply SysStep.extStep (externalRules GroupRules.empty) .ask
  change askRule extSystem extAskEvent extAfterAsk
  change ∃ c, askRuleAt c extSystem extAskEvent extAfterAsk
  refine ⟨0, Or.inl ⟨?_, Or.inl ⟨extQuestion, extMsg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact ⟨⟨c0, rfl⟩, extQuestion, by simp only [extSystem, extShared, extQuestion, List.mem_singleton], rfl⟩
  · simp only [extSystem, extShared, extQuestion, List.mem_singleton]
  · rfl
  · rfl
  · rfl
  · change extMsg ∉ (Shared.empty (fun c => c)).answered
    simp only [Shared.empty, List.not_mem_nil, not_false_eq_true]
  · simp only [extSystem, extShared, extMsg, List.mem_singleton]
  · rfl
  · rfl

/-- The emit rule of the run. -/
theorem extEmitStep : SysStep extAfterAsk extEmitEvent extAfterEmit := by
  apply SysStep.extStep (externalRules GroupRules.empty) .emit
  change emitRule extAfterAsk extEmitEvent extAfterEmit
  change ∃ c, emitRuleAt c extAfterAsk extEmitEvent extAfterEmit
  refine ⟨1, Or.inl ⟨⟨0, 0, 123⟩, 0, none, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨⟨c0, by simp only [extAfterAsk, extSystem, BaseSystem.applyStep, Shared.copyFrom,
      BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, Ref.State.mk.injEq,
      if_false, if_true, eq_self_iff_true, Nat.reduceEqDiff, reduceCtorEq, true_and]⟩,
      by intro a h; cases h⟩
  · exact Nat.le_refl 0
  · rfl
  · rfl

/-- The device-read rule of the run. -/
theorem extReadStep : SysStep extAfterEmit extReadEvent extAfterRead := by
  apply SysStep.extStep (externalRules GroupRules.empty) .deviceRead
  change deviceReadRule extAfterEmit extReadEvent extAfterRead
  change ∃ c, deviceReadRuleAt c extAfterEmit extReadEvent extAfterRead
  refine ⟨0, Or.inl ⟨extDev, extCap, ?_, rfl, ?_, rfl, rfl⟩⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨ev, hmem, hctx, horder⟩
      change ev ∈ (Shared.empty (fun c => c)).events at hmem
      simp only [Shared.empty, List.not_mem_nil, not_false_eq_true] at hmem
    · refine ⟨extCap, rfl, ?_, ⟨extCell, ?_, by decide⟩⟩
      · refine ⟨?_, extCell, ?_, rfl, rfl⟩
        · simp only [extAfterEmit, extAfterAsk, extSystem, BaseSystem.applyStep, Shared.copyFrom,
            BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, extShared, extCap, if_true,
            List.mem_singleton]
        · simp only [extAfterEmit, extAfterAsk, extSystem, BaseSystem.applyStep, Shared.copyFrom,
            BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, extShared, extDev, extCap, extCell, if_true]
      · simp only [extAfterEmit, extAfterAsk, extSystem, BaseSystem.applyStep, Shared.copyFrom,
          BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, extShared, extDev, extCap, extCell, if_true]
  · refine ⟨?_, extCell, ?_, rfl, rfl⟩
    · simp only [extAfterEmit, extAfterAsk, extSystem, BaseSystem.applyStep, Shared.copyFrom,
        BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, extShared, extCap, if_true,
        List.mem_singleton]
    · simp only [extAfterEmit, extAfterAsk, extSystem, BaseSystem.applyStep, Shared.copyFrom,
        BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, extShared, extDev, extCap, extCell, if_true]

/-- A non-empty run of three real steps of the external group over two contexts. -/
def ExternalSatisfiableAussage : Prop :=
  ∃ (s t u v : BaseSystem),
    s.contexts 0 = some c0 ∧ s.contexts 1 = some c0 ∧
    SysStep s extAskEvent t ∧ t.contexts 0 = some c0 ∧ t.contexts 1 = some c0 ∧
    SysStep t extEmitEvent u ∧ u.contexts 0 = some c0 ∧ u.contexts 1 = some c0 ∧
    SysStep u extReadEvent v ∧ v.contexts 0 = some c0 ∧ v.contexts 1 = some c0 ∧
    SysRun s [extAskEvent, extEmitEvent, extReadEvent] v

theorem external_satisfiable : ExternalSatisfiableAussage := by
  refine ⟨extSystem, extAfterAsk, extAfterEmit, extAfterRead, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact extAskStep
  · rfl
  · rfl
  · exact extEmitStep
  · rfl
  · rfl
  · exact extReadStep
  · rfl
  · rfl
  · exact SysRun.cons extAskStep (SysRun.cons extEmitStep (SysRun.cons extReadStep (SysRun.nil _)))

end Gabbro.Core.Base.Impl
