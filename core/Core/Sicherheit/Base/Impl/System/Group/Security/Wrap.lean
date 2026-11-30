module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common
public import Core.Sicherheit.Crypto.Meaning

/-
  The `wrap` rule. An admitted use either performs the crypto operation with its key and single-use
  nonce, or lets the key leave into a live destination. Both are the reference steps produced by the
  crypto form meaning. An algorithm chosen by an outside answer is refused as an effect from an older
  answer; a missing or stale handle is refused as an access without a handle.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Crypto

/-- Whether the rule performs the operation or lets the key leave. -/
inductive WrapMode where
  | operation
  | egress

/-- The parameters of one wrap use. -/
structure WrapOp where
  ctx : Ref.Ctx
  key : Ref.Cap
  nonce : Option Ref.Loc
  purpose : Nat
  dest : Ref.Loc
  mode : WrapMode
  origin : Origin
  outsideAlgorithm : Option Ref.Msg
  dur : Nat

/-- The checker environment of one wrap use; the algorithm is read from the operation. -/
def wrapEnv (s : BaseSystem) (op : WrapOp) : CheckEnv :=
  { state := s.toRef, ctx := op.ctx, key := op.key, nonce := op.nonce,
    purpose := op.purpose, source := .counter, algorithmOrigin := op.origin,
    algorithmAllowed := false, outsideAlgorithm := op.outsideAlgorithm,
    compared := 0, dest := op.dest, wrappedLabel := 0, duration := op.dur }

/-- The reference step of a wrap use. -/
def wrapStep (s : BaseSystem) (op : WrapOp) : Ref.Step :=
  match op.mode with
  | .operation => .crypto op.ctx op.key op.nonce op.purpose (algorithmFrom (wrapEnv s op)) op.dur
  | .egress => .wrap op.ctx op.key op.dest

/-- A wrap use needs a usable key, an admitted algorithm and, per mode, a fresh nonce or a live destination. -/
def wrapCan (s : BaseSystem) (op : WrapOp) : Prop :=
  Usable s.toRef op.ctx op.key ∧ algorithmAdmissible (wrapEnv s op) ∧
  match op.mode with
  | .operation =>
      keyUsable (wrapEnv s op) op.purpose ∧
      (match op.nonce with | none => True | some _ => nonceFresh (wrapEnv s op))
  | .egress =>
      keyUsableAny (wrapEnv s op) ∧
      ∃ cell, s.toRef.cells op.dest = some cell ∧ cell.state = .live

/-- Only the nonce ledger and elapsed time change in the operation; the egress changes nothing. -/
def wrapShared (s : BaseSystem) (op : WrapOp) : Shared :=
  match op.mode with
  | .egress => s.shared
  | .operation =>
      { s.shared with
        noncesSeen := match op.nonce with
          | none => s.shared.noncesSeen
          | some n => (op.key.loc, s.shared.word n) :: s.shared.noncesSeen
        elapsed := Ref.upd s.shared.elapsed (s.domain op.ctx) (s.shared.elapsed (s.domain op.ctx) + op.dur) }

def wrapApply (s : BaseSystem) (op : WrapOp) : BaseSystem := s.withShared (wrapShared s op)

/-- An outside algorithm is an effect from an older answer; any other failure is a missing handle. -/
def wrapError (_ : BaseSystem) (op : WrapOp) : ErrorKind :=
  match op.origin with
  | .outside => .effectFromOlderAnswer
  | _ => .accessWithoutHandle

def wrapRel (s : BaseSystem) (op : WrapOp) : Option BaseEvent → BaseSystem → Prop
  | some (.ref st), t => st = wrapStep s op ∧ wrapCan s op ∧ t = wrapApply s op
  | some (.error k), t => k = wrapError s op ∧ ¬ wrapCan s op ∧ t = s
  | none, _ => False

def wrapRule : GroupRule := fun s e t => ∃ op, wrapRel s op e t

def wrapRules (r : GroupRules) : GroupRules := { r with wrap := wrapRule }

/-- The reference step of an admitted wrap use satisfies the projection and the trace properties. -/
def WrapToRefAussage : Prop :=
  ∀ (s : BaseSystem) (op : WrapOp), wrapCan s op →
    (wrapApply s op).toRef = Ref.Step.apply s.toRef (wrapStep s op) ∧
    cryptoHygienicAt s.toRef (wrapStep s op) ∧ memorySafeAt s.toRef (wrapStep s op)

theorem wrapToRef : WrapToRefAussage := by
  intro s op hcan
  rcases hcan with ⟨husable, hadm, hrest⟩
  cases hop : op.mode with
  | operation =>
      rw [hop] at hrest
      have hkey : keyUsable (wrapEnv s op) op.purpose := hrest.1
      have hnonce : match op.nonce with | none => True | some _ => nonceFresh (wrapEnv s op) := hrest.2
      have hhyg := cryptoStepHygienic op.purpose (wrapEnv s op) hkey hnonce hadm
      constructor
      · simp only [wrapApply, BaseSystem.withShared, wrapShared, hop, wrapStep,
          BaseSystem.toRef, Step.apply, State.charge]
        rfl
      constructor
      · simpa only [wrapStep, hop, cryptoHygienicAt, wrapEnv] using hhyg
      · simpa only [wrapStep, hop, memorySafeAt] using husable
  | egress =>
      rw [hop] at hrest
      have hkeyAny : keyUsableAny (wrapEnv s op) := hrest.1
      have hhyg := wrapStepHygienic (wrapEnv s op) hkeyAny
      constructor
      · simp only [wrapApply, BaseSystem.withShared, wrapShared, hop, wrapStep, BaseSystem.toRef, Step.apply]
      constructor
      · simpa only [wrapStep, hop, cryptoHygienicAt, wrapEnv] using hhyg
      · simp only [wrapStep, hop, memorySafeAt]
        exact ⟨husable, hrest.2⟩

/-- The error event of a wrap use occurs exactly when its precondition fails. -/
def WrapErrorIffAussage : Prop :=
  ∀ (s : BaseSystem) (op : WrapOp),
    (wrapRel s op (some (.error (wrapError s op))) s ↔ ¬ wrapCan s op) ∧
    (wrapRel s op (some (.ref (wrapStep s op))) (wrapApply s op) ↔ wrapCan s op) ∧
    (∀ (e : Option BaseEvent) (t : BaseSystem),
      e ≠ some (.ref (wrapStep s op)) → e ≠ some (.error (wrapError s op)) → ¬ wrapRel s op e t)

theorem wrapErrorIff : WrapErrorIffAussage := by
  intro s op
  constructor
  · constructor
    · intro h
      exact h.2.1
    · intro h
      exact ⟨rfl, h, rfl⟩
  constructor
  · constructor
    · intro h
      exact h.2.1
    · intro h
      exact ⟨rfl, h, rfl⟩
  · intro e t h1 h2
    cases e with
    | none => simp only [wrapRel, not_false_eq_true]
    | some ev =>
        cases ev with
        | ref st =>
            intro h
            exact h1 (by rw [h.1])
        | error k =>
            intro h
            exact h2 (by rw [h.1])

/-- A wrap step changes only the nonce ledger and elapsed time. -/
def WrapFrameAussage : Prop :=
  ∀ (s : BaseSystem) (op : WrapOp),
    let t := wrapApply s op
    t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.status = s.status ∧
    t.shared.cells = s.shared.cells ∧ t.shared.held = s.shared.held ∧
    t.shared.word = s.shared.word ∧ t.shared.events = s.shared.events ∧
    t.shared.answered = s.shared.answered ∧ t.shared.ended = s.shared.ended ∧
    t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
    t.shared.questions = s.shared.questions ∧ t.shared.devices = s.shared.devices ∧
    t.shared.coreOf = s.shared.coreOf

theorem wrapFrame : WrapFrameAussage := by
  intro s op
  cases hop : op.mode <;>
    simp only [hop, wrapApply, BaseSystem.withShared, wrapShared, and_self, true_and, and_true]

/-- One admitted wrap operation exists with all its premises satisfied. -/
def wrapOp0 : WrapOp := ⟨0, ⟨100, 0, true, 0⟩, some 200, 7, 300, .operation, .compileTime, none, 0⟩

def wrapTestShared : Shared where
  cells := fun l => match l with
    | 100 => some ⟨1, 0, 0, 1, .key, 7, .live⟩
    | 200 => some ⟨1, 0, 0, 0, .nonce, 0, .live⟩
    | _ => none
  word := fun _ => 0
  held := fun c => match c with
    | 0 => [⟨100, 0, true, 0⟩]
    | _ => []
  events := []
  answered := []
  elapsed := fun _ => 0
  noncesSeen := []
  ended := fun _ => false
  lockOwner := fun _ => none
  lockQueue := fun _ => []
  questions := []
  devices := fun _ => 0
  coreOf := fun c => c
  locks := fun _ => none
  refLockQueue := fun _ => []
  refCoreOf := fun _ => 0
  asked := []
  status := fun _ => Ref.Status.running
  durable := fun _ => 0
  devPhase := fun _ => 0
  declared := []
  groupMembers := fun _ => []
  barriersReached := fun _ => []

def wrapTestStart : BaseSystem := { groupStart with shared := wrapTestShared }

theorem wrapCan_erfuellbar : ∃ (s : BaseSystem) (op : WrapOp), wrapCan s op := by
  refine ⟨wrapTestStart, wrapOp0, ?_⟩
  unfold wrapCan wrapEnv
  simp only [wrapOp0, wrapTestStart, wrapTestShared, BaseSystem.toRef,
    Usable, List.mem_cons, List.not_mem_nil, or_false,
    keyUsable, keyCell, nonceFresh, algorithmAdmissible, reduceCtorEq, and_self, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨1, 0, 0, 1, .key, 7, .live⟩, rfl, rfl, rfl⟩
  · exact ⟨by decide, fun h => h⟩
  · intro h
    exact h

end Gabbro.Core.Base.Impl
