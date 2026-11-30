module

public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  Core control rules: `waitInterrupt` emits the reference suspend step, `stopCore` emits the
  reference stop step. Both leave the state projection exactly as `Ref` does and an error leaves the
  whole system unchanged. `Ref.activeOnlyAt` exempts both steps from the running-status requirement.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

/-- Waiting for an interrupt vector from a live context. -/
structure WaitInterruptReq where
  c : Ref.Ctx
  vector : Nat

def waitInterruptOk (s : BaseSystem) (p : WaitInterruptReq) : Prop :=
  Active s p.c

/-- The reference step representing a wait: the context leaves the running status. -/
def waitInterruptStep (p : WaitInterruptReq) : Ref.Step := Ref.Step.suspend p.c

/-- A wait is a real suspend step or the no-live-context error. -/
def waitInterruptRule : GroupRule := fun s e t =>
  ∃ p : WaitInterruptReq, ruleFrom (fun u => waitInterruptOk u p) (some (waitInterruptStep p))
    (fun u => applyStep u (waitInterruptStep p)) ErrorKind.accessWithoutHandle s e t

/-- The step case of the wait rule, including its reference guarantees. -/
def waitInterruptCase : Prop := StepRuleCase waitInterruptOk waitInterruptStep waitInterruptRule

theorem waitInterrupt_case : waitInterruptCase := by
  apply stepRule_case
  · intro p s hok
    simp only [waitInterruptStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
      Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
      and_self]
  · intro s e t
    rfl

def waitInterruptErrorIff : Prop :=
  RuleErrorIff waitInterruptOk ErrorKind.accessWithoutHandle waitInterruptRule

theorem waitInterrupt_errorIff : waitInterruptErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def waitInterruptFrame : Prop := RuleFrame waitInterruptRule

theorem waitInterrupt_frame : waitInterruptFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- Stopping the core the acting context is assigned to. -/
structure StopCoreReq where
  c : Ref.Ctx
  core : Nat

def stopCoreOk (s : BaseSystem) (p : StopCoreReq) : Prop :=
  Active s p.c ∧ s.shared.coreOf p.c = p.core

/-- The reference step of a core stop. -/
def stopCoreStep (p : StopCoreReq) : Ref.Step := Ref.Step.stopCore p.c p.core

/-- Stopping a core is a real `Ref.Step.stopCore` or the no-live-context error. -/
def stopCoreRule : GroupRule := fun s e t =>
  ∃ p : StopCoreReq, ruleFrom (fun u => stopCoreOk u p) (some (stopCoreStep p))
    (fun u => applyStep u (stopCoreStep p)) ErrorKind.accessWithoutHandle s e t

/-- The step case of the stop rule, including its reference guarantees. -/
def stopCoreCase : Prop := StepRuleCase stopCoreOk stopCoreStep stopCoreRule

theorem stopCore_case : stopCoreCase := by
  apply stepRule_case
  · intro p s hok
    simp only [stopCoreStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
      Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
      and_self]
  · intro s e t
    rfl

def stopCoreErrorIff : Prop := RuleErrorIff stopCoreOk ErrorKind.accessWithoutHandle stopCoreRule

theorem stopCore_errorIff : stopCoreErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def stopCoreFrame : Prop := RuleFrame stopCoreRule

theorem stopCore_frame : stopCoreFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- The wait and stop premises are jointly satisfiable at a live context. -/
theorem control_erfuellbar :
    (∃ (s : BaseSystem) (p : WaitInterruptReq), waitInterruptOk s p) ∧
    (∃ (s : BaseSystem) (p : StopCoreReq), stopCoreOk s p) := by
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := Shared.empty (fun c => c) }
  constructor
  · refine ⟨s, ⟨0, 7⟩, ?_⟩
    refine ⟨?_, rfl⟩
    change (if (0 : Nat) = 0 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · refine ⟨s, ⟨0, 0⟩, ?_⟩
    refine ⟨⟨?_, rfl⟩, ?_⟩
    · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
      rw [if_pos rfl]
      exact Option.some_ne_none c0
    · simp only [s, Shared.empty]

end Gabbro.Core.Base.Impl.Group
