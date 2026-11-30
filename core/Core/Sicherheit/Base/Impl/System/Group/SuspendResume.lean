module

public import Core.Sicherheit.Base.Impl.System.Group.Common
public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  Suspend, core suspension and resume on arrival are execution-state transitions with a real
  reference counterpart: `Ref.Step.suspend` and `Ref.Step.resume`. The scheduling status of the
  system is carried beside the projected reference status. An error keeps the whole state unchanged.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

abbrev heldReason := Gabbro.Core.Ast.Semantik.Abschluss.fertig

/-- The reference step that suspends one context. -/
def suspendCoreStep (c : Ref.Ctx) : Ref.Step := Ref.Step.suspend c

/-- The system state after a suspension: the projected status moves with `Ref`, and the scheduling
    status records why the context is held. -/
def suspendCoreAfter (c : Ref.Ctx) (s : BaseSystem) : BaseSystem :=
  { applyStep s (suspendCoreStep c) with status := Ref.upd s.status c (.held heldReason) }

/-- Suspending the system needs at least one live context. -/
def suspendSystemOk (s : BaseSystem) : Prop := ∃ c, s.contexts c ≠ none

/-- Every context is held; the reference projection suspends the acting context. -/
def suspendSystemAfter (c : Ref.Ctx) (s : BaseSystem) : BaseSystem := suspendCoreAfter c s

/-- The suspend-system rule: one live context takes the reference suspend step. -/
def suspendSystemRule : GroupRule := fun s e t =>
  ∃ c, s.contexts c ≠ none ∧
    ruleFrom (fun u => u.contexts c ≠ none) (some (suspendCoreStep c))
      (fun u => suspendSystemAfter c u) ErrorKind.brokenLockDiscipline s e t

def suspendSystemRules (r : GroupRules) : GroupRules :=
  { r with suspendSystem := suspendSystemRule }

/-- A successful suspension projects onto its reference step, an error leaves the state unchanged. -/
def SuspendSystemAussage : Prop :=
  ∀ s e t, suspendSystemRule s e t →
    (∃ c, s.contexts c ≠ none ∧ e = some (.ref (suspendCoreStep c)) ∧
      t.toRef = Ref.Step.apply s.toRef (suspendCoreStep c) ∧
      RefGuarantees s.toRef (suspendCoreStep c)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem suspendSystem : SuspendSystemAussage := by
  intro s e t hr
  rcases hr with ⟨c, hc, hs | hs⟩
  · left
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using hs.2.1
    · rw [hs.2.2]
      exact applyStep_toRef s (suspendCoreStep c)
    · simp only [suspendCoreStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self]
  · exact Or.inr ⟨ErrorKind.brokenLockDiscipline, hs.2.1, hs.2.2⟩

/-- A core may be suspended only while its context is live and running. -/
def suspendCoreOk (c : Ref.Ctx) (s : BaseSystem) : Prop :=
  s.contexts c ≠ none ∧ s.status c = .running

/-- The suspend-core rule. -/
def suspendCoreRule : GroupRule := fun s e t =>
  ∃ c, ruleFrom (fun u => suspendCoreOk c u) (some (suspendCoreStep c))
    (fun u => suspendCoreAfter c u) ErrorKind.brokenLockDiscipline s e t

def suspendCoreRules (r : GroupRules) : GroupRules :=
  { r with suspendCore := suspendCoreRule }

/-- The suspend-core case split, with its reference guarantees. -/
def SuspendCoreAussage : Prop :=
  ∀ s e t, suspendCoreRule s e t →
    (∃ c, suspendCoreOk c s ∧ e = some (.ref (suspendCoreStep c)) ∧
      t.toRef = Ref.Step.apply s.toRef (suspendCoreStep c) ∧
      RefGuarantees s.toRef (suspendCoreStep c)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem suspendCore : SuspendCoreAussage := by
  intro s e t hr
  rcases hr with ⟨c, hs | hs⟩
  · left
    refine ⟨c, hs.1, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using hs.2.1
    · rw [hs.2.2]
      exact applyStep_toRef s (suspendCoreStep c)
    · simp only [suspendCoreStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self]
  · exact Or.inr ⟨ErrorKind.brokenLockDiscipline, hs.2.1, hs.2.2⟩

/-- A context may resume when it is held at some reason. -/
def resumeArrivalOk (c : Ref.Ctx) (s : BaseSystem) : Prop :=
  ∃ reason, s.status c = .held reason

/-- The reference step that resumes one context on its core. -/
def resumeArrivalStep (c : Ref.Ctx) (s : BaseSystem) : Ref.Step :=
  Ref.Step.resume c (s.shared.refCoreOf c)

/-- The system state after a resume. -/
def resumeArrivalAfter (c : Ref.Ctx) (s : BaseSystem) : BaseSystem :=
  { applyStep s (resumeArrivalStep c s) with status := Ref.upd s.status c .running }

/-- The resume rule. -/
def resumeArrivalRule : GroupRule := fun s e t =>
  ∃ c, ruleFrom (fun u => resumeArrivalOk c u) (some (resumeArrivalStep c s))
    (fun u => resumeArrivalAfter c u) ErrorKind.brokenLockDiscipline s e t

def resumeArrivalRules (r : GroupRules) : GroupRules :=
  { r with resumeArrival := resumeArrivalRule }

/-- The resume case split, with its reference guarantees. -/
def ResumeArrivalAussage : Prop :=
  ∀ s e t, resumeArrivalRule s e t →
    (∃ c, resumeArrivalOk c s ∧ e = some (.ref (resumeArrivalStep c s)) ∧
      t.toRef = Ref.Step.apply s.toRef (resumeArrivalStep c s) ∧
      RefGuarantees s.toRef (resumeArrivalStep c s)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem resumeArrival : ResumeArrivalAussage := by
  intro s e t hr
  rcases hr with ⟨c, hs | hs⟩
  · left
    refine ⟨c, hs.1, ?_, ?_, ?_⟩
    · simpa only [Option.map_some] using hs.2.1
    · rw [hs.2.2]
      exact applyStep_toRef s (resumeArrivalStep c s)
    · simp only [resumeArrivalStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self]
  · exact Or.inr ⟨ErrorKind.brokenLockDiscipline, hs.2.1, hs.2.2⟩

/-- The three scheduling premises are jointly satisfiable: one live running context, suspended and
    then resumed. -/
theorem suspendResume_erfuellbar :
    (∃ (s : BaseSystem), suspendSystemOk s) ∧
    (∃ (s : BaseSystem) (c : Ref.Ctx), suspendCoreOk c s) ∧
    (∃ (s : BaseSystem) (c : Ref.Ctx), resumeArrivalOk c s) := by
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun c => if c = 0 then .running else .running
      shared := Shared.empty (fun c => c) }
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨s, 0, ?_⟩
    simp only [s, if_pos]
    exact Option.some_ne_none c0
  · refine ⟨s, 0, ?_⟩
    refine ⟨?_, ?_⟩
    · simp only [s, if_pos]
      exact Option.some_ne_none c0
    · simp only [s, if_pos]
  · let sHeld : BaseSystem := { s with status := fun c => .held heldReason }
    refine ⟨sHeld, 0, ?_⟩
    exact ⟨heldReason, rfl⟩

end Gabbro.Core.Base.Impl.Group
