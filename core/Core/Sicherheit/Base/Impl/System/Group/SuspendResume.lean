module

public import Core.Sicherheit.Base.Impl.System.Group.Common

/-
  Suspend, core suspension and resume on arrival are execution-state transitions. `Ref` has no
  step for scheduling status or for arrival (the report to the lead lists both gaps), so all three
  success sides are `Ref`-invisible and their error sides are the discipline error. No step halts the
  system: an error keeps the whole state unchanged.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

abbrev heldReason := Gabbro.Core.Ast.Semantik.Abschluss.fertig

/- Suspend the whole system. -/

/-- Suspending the system needs at least one live context. -/
def suspendSystemOk (s : BaseSystem) : Prop := ∃ c, s.contexts c ≠ none

/-- Every context is held; only the scheduling status changes. -/
def suspendSystemAfter (s : BaseSystem) : BaseSystem :=
  { s with status := fun _ => .held heldReason }

/-- Suspend changes the status only. -/
def suspendSystemFrameP (s t : BaseSystem) : Prop :=
  t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.shared = s.shared

/-- The `suspendSystem` rule. -/
def suspendSystemRule : GroupRule :=
  invisibleRule suspendSystemOk suspendSystemAfter .brokenLockDiscipline

/-- Set only the `suspendSystem` field. -/
def suspendSystemRules (r : GroupRules) : GroupRules :=
  { r with suspendSystem := suspendSystemRule }

/-- Obligations for `suspendSystem`. -/
def SuspendSystemAussage : Prop :=
  InvisibleAussage suspendSystemOk suspendSystemAfter .brokenLockDiscipline suspendSystemFrameP

theorem suspendSystemAfter_toRef (s : BaseSystem) : (suspendSystemAfter s).toRef = s.toRef := by
  unfold BaseSystem.toRef suspendSystemAfter
  rfl

theorem suspendSystem_frame (s : BaseSystem) : suspendSystemFrameP s (suspendSystemAfter s) := by
  unfold suspendSystemFrameP suspendSystemAfter
  exact ⟨rfl, rfl, rfl⟩

theorem suspendSystem : SuspendSystemAussage := by
  exact invisibleAussage suspendSystemOk suspendSystemAfter .brokenLockDiscipline
    suspendSystemFrameP suspendSystemAfter_toRef suspendSystem_frame

/- Suspend one core. -/

/-- A core may be suspended only while its context is live and running. -/
def suspendCoreOk (c : Ref.Ctx) (s : BaseSystem) : Prop :=
  s.contexts c ≠ none ∧ s.status c = .running

/-- Hold the status of one context. -/
def suspendCoreAfter (c : Ref.Ctx) (s : BaseSystem) : BaseSystem :=
  { s with status := Ref.upd s.status c (.held heldReason) }

/-- Suspending a core changes only that context's status. -/
def suspendCoreFrameP (c : Ref.Ctx) (s t : BaseSystem) : Prop :=
  t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.shared = s.shared ∧
  ∀ d, d ≠ c → t.status d = s.status d

/-- The `suspendCore` rule: one context selected by its id. -/
def suspendCoreRule : GroupRule := fun s e t =>
  ∃ c, invisibleRule (suspendCoreOk c) (suspendCoreAfter c) .brokenLockDiscipline s e t

/-- Set only the `suspendCore` field. -/
def suspendCoreRules (r : GroupRules) : GroupRules :=
  { r with suspendCore := suspendCoreRule }

/-- Obligations for `suspendCore`. -/
def SuspendCoreAussage : Prop :=
  (∀ s e t, suspendCoreRule s e t →
      ∃ c, (suspendCoreOk c s ∧ e = none ∧ t = suspendCoreAfter c s) ∨
           (¬ suspendCoreOk c s ∧ e = some (.error .brokenLockDiscipline) ∧ t = s)) ∧
  (∀ s t, suspendCoreRule s (some (.error .brokenLockDiscipline)) t ↔
      t = s ∧ ∃ c, ¬ suspendCoreOk c s) ∧
  (∀ s e t, suspendCoreRule s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, suspendCoreRule s none t → ∃ c, suspendCoreFrameP c s t)

theorem suspendCoreAfter_toRef (c : Ref.Ctx) (s : BaseSystem) :
    (suspendCoreAfter c s).toRef = s.toRef := by
  unfold BaseSystem.toRef suspendCoreAfter
  rfl

theorem suspendCore_frame (c : Ref.Ctx) (s : BaseSystem) :
    suspendCoreFrameP c s (suspendCoreAfter c s) := by
  unfold suspendCoreFrameP suspendCoreAfter
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro d hd
  simp only [Ref.upd, if_neg hd]

theorem suspendCore : SuspendCoreAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    rcases h with ⟨c, h⟩
    exact ⟨c, h⟩
  · intro s t
    constructor
    · intro h
      rcases h with ⟨c, h⟩
      have h' := (invisibleRule_error_iff (suspendCoreOk c) (suspendCoreAfter c)
        .brokenLockDiscipline s t).1 h
      exact ⟨h'.1, ⟨c, h'.2⟩⟩
    · intro h
      rcases h.2 with ⟨c, hnot⟩
      exact ⟨c, (invisibleRule_error_iff (suspendCoreOk c) (suspendCoreAfter c)
        .brokenLockDiscipline s t).2 ⟨h.1, hnot⟩⟩
  · intro s e t h
    rcases h with ⟨c, h⟩
    exact invisibleRule_toRef (suspendCoreOk c) (suspendCoreAfter c) .brokenLockDiscipline
      (fun s => suspendCoreAfter_toRef c s) s t e h
  · intro s t h
    rcases h with ⟨c, h⟩
    exact ⟨c, invisibleRule_frame (suspendCoreOk c) (suspendCoreAfter c) .brokenLockDiscipline
      (suspendCoreFrameP c) (fun s => suspendCore_frame c s) s t h⟩

/- Resume on arrival. -/

/-- A context may resume when it is held at some reason. -/
def resumeArrivalOk (c : Ref.Ctx) (s : BaseSystem) : Prop :=
  ∃ reason, s.status c = .held reason

/-- Resume by returning the context to the running status. -/
def resumeArrivalAfter (c : Ref.Ctx) (s : BaseSystem) : BaseSystem :=
  { s with status := Ref.upd s.status c .running }

/-- Resuming a context changes only that context's status. -/
def resumeArrivalFrameP (c : Ref.Ctx) (s t : BaseSystem) : Prop :=
  t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.shared = s.shared ∧
  ∀ d, d ≠ c → t.status d = s.status d

/-- The `resumeArrival` rule: one context selected by its id. -/
def resumeArrivalRule : GroupRule := fun s e t =>
  ∃ c, invisibleRule (resumeArrivalOk c) (resumeArrivalAfter c) .brokenLockDiscipline s e t

/-- Set only the `resumeArrival` field. -/
def resumeArrivalRules (r : GroupRules) : GroupRules :=
  { r with resumeArrival := resumeArrivalRule }

/-- Obligations for `resumeArrival`. -/
def ResumeArrivalAussage : Prop :=
  (∀ s e t, resumeArrivalRule s e t →
      ∃ c, (resumeArrivalOk c s ∧ e = none ∧ t = resumeArrivalAfter c s) ∨
           (¬ resumeArrivalOk c s ∧ e = some (.error .brokenLockDiscipline) ∧ t = s)) ∧
  (∀ s t, resumeArrivalRule s (some (.error .brokenLockDiscipline)) t ↔
      t = s ∧ ∃ c, ¬ resumeArrivalOk c s) ∧
  (∀ s e t, resumeArrivalRule s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, resumeArrivalRule s none t → ∃ c, resumeArrivalFrameP c s t)

theorem resumeArrivalAfter_toRef (c : Ref.Ctx) (s : BaseSystem) :
    (resumeArrivalAfter c s).toRef = s.toRef := by
  unfold BaseSystem.toRef resumeArrivalAfter
  rfl

theorem resumeArrival_frame (c : Ref.Ctx) (s : BaseSystem) :
    resumeArrivalFrameP c s (resumeArrivalAfter c s) := by
  unfold resumeArrivalFrameP resumeArrivalAfter
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro d hd
  simp only [Ref.upd, if_neg hd]

theorem resumeArrival : ResumeArrivalAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    rcases h with ⟨c, h⟩
    exact ⟨c, h⟩
  · intro s t
    constructor
    · intro h
      rcases h with ⟨c, h⟩
      have h' := (invisibleRule_error_iff (resumeArrivalOk c) (resumeArrivalAfter c)
        .brokenLockDiscipline s t).1 h
      exact ⟨h'.1, ⟨c, h'.2⟩⟩
    · intro h
      rcases h.2 with ⟨c, hnot⟩
      exact ⟨c, (invisibleRule_error_iff (resumeArrivalOk c) (resumeArrivalAfter c)
        .brokenLockDiscipline s t).2 ⟨h.1, hnot⟩⟩
  · intro s e t h
    rcases h with ⟨c, h⟩
    exact invisibleRule_toRef (resumeArrivalOk c) (resumeArrivalAfter c) .brokenLockDiscipline
      (fun s => resumeArrivalAfter_toRef c s) s t e h
  · intro s t h
    rcases h with ⟨c, h⟩
    exact ⟨c, invisibleRule_frame (resumeArrivalOk c) (resumeArrivalAfter c) .brokenLockDiscipline
      (resumeArrivalFrameP c) (fun s => resumeArrival_frame c s) s t h⟩

end Gabbro.Core.Base.Impl.Group
