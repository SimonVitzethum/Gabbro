module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common

/-
  The `attest` rule. An attestation quote is an outside send at a public channel; the reference
  vocabulary has no dedicated attest step, so `Ref.Step.send` carries the quote. The reported
  refinement gap is a dedicated attest step whose payload is the measurement log.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The parameters of one attestation quote. -/
structure AttestOp where
  ctx : Ref.Ctx
  msg : Ref.Msg
  channel : Ref.Label

def attestStep (_ : BaseSystem) (op : AttestOp) : Ref.Step :=
  .send op.ctx op.msg op.channel false none

/-- A quote may only leave on a channel that permits its label. -/
def attestCan (_ : BaseSystem) (op : AttestOp) : Prop := op.msg.label ≤ op.channel

/-- A send records no state change. -/
def attestApply (s : BaseSystem) (_ : AttestOp) : BaseSystem := s

def attestError : ErrorKind := .accessWithoutHandle

def attestRel (s : BaseSystem) (op : AttestOp) : Option BaseEvent → BaseSystem → Prop
  | some (.ref st), t => st = attestStep s op ∧ attestCan s op ∧ t = attestApply s op
  | some (.error k), t => k = attestError ∧ ¬ attestCan s op ∧ t = s
  | none, _ => False

def attestRule : GroupRule := fun s e t => ∃ op, attestRel s op e t

def attestRules (r : GroupRules) : GroupRules := { r with attest := attestRule }

/-- The quote is a reference send that respects the down-flow rule. -/
def AttestToRefAussage : Prop :=
  ∀ (s : BaseSystem) (op : AttestOp), attestCan s op →
    (attestApply s op).toRef = Ref.Step.apply s.toRef (attestStep s op) ∧
    noDownFlowAt s.toRef (attestStep s op)

theorem attestToRef : AttestToRefAussage := by
  intro s op hcan
  constructor
  · rfl
  · simpa only [attestStep, noDownFlowAt, attestCan, reduceCtorEq, false_or] using hcan

/-- The error event of a quote occurs exactly when its label exceeds the channel. -/
def AttestErrorIffAussage : Prop :=
  ∀ (s : BaseSystem) (op : AttestOp),
    (attestRel s op (some (.error attestError)) s ↔ ¬ attestCan s op) ∧
    (attestRel s op (some (.ref (attestStep s op))) (attestApply s op) ↔ attestCan s op) ∧
    (∀ (e : Option BaseEvent) (t : BaseSystem),
      e ≠ some (.ref (attestStep s op)) → e ≠ some (.error attestError) → ¬ attestRel s op e t)

theorem attestErrorIff : AttestErrorIffAussage := by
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
    | none => simp only [attestRel, not_false_eq_true]
    | some ev =>
        cases ev with
        | ref st =>
            intro h
            exact h1 (by rw [h.1])
        | error k =>
            intro h
            exact h2 (by rw [h.1])

/-- A quote changes no part of the system. -/
def AttestFrameAussage : Prop :=
  ∀ (s : BaseSystem) (op : AttestOp), attestApply s op = s

theorem attestFrame : AttestFrameAussage := by
  intro s op
  rfl

theorem attestCan_erfuellbar : ∃ (s : BaseSystem) (op : AttestOp), attestCan s op :=
  ⟨groupStart, ⟨0, ⟨1, 0, 0⟩, 0⟩, by unfold attestCan; decide⟩

end Gabbro.Core.Base.Impl
