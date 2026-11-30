module

public import Core.Sicherheit.Base.Impl.System.Group.CommonRef

/-
  Core control rules: `waitInterrupt`, `stopCore`. `Ref` has no interrupt event and no core
  status, so both successes are silent and invisible to `Ref`; the exact extension needed is
  reported to the lead. `stopCore` can already check that the acting context is assigned to the
  core it stops, using the `coreOf` field that `Shared` does have. `waitInterrupt` keeps a success
  channel (the wait completes) and an error channel (no live waiter); it never halts.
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

def waitInterruptRule : GroupRule := fun s e t =>
  ∃ p : WaitInterruptReq, ruleFrom (fun u => waitInterruptOk u p) none (fun u => u)
    ErrorKind.accessWithoutHandle s e t

def waitInterruptCase : Prop := SilentRuleCase waitInterruptOk waitInterruptRule

theorem waitInterrupt_case : waitInterruptCase := by
  exact silentRule_case (fun _ _ _ => Iff.rfl)

def waitInterruptErrorIff : Prop :=
  RuleErrorIff waitInterruptOk ErrorKind.accessWithoutHandle waitInterruptRule

theorem waitInterrupt_errorIff : waitInterruptErrorIff := by
  exact silentRule_errorIff (fun _ _ _ => Iff.rfl)

def waitInterruptFrame : Prop := RuleFrame waitInterruptRule

theorem waitInterrupt_frame : waitInterruptFrame := by
  exact silentRule_frame (fun _ _ _ => Iff.rfl)

/-- Stopping the core the acting context is assigned to. -/
structure StopCoreReq where
  c : Ref.Ctx
  core : Nat

def stopCoreOk (s : BaseSystem) (p : StopCoreReq) : Prop :=
  Active s p.c ∧ s.shared.coreOf p.c = p.core

def stopCoreRule : GroupRule := fun s e t =>
  ∃ p : StopCoreReq, ruleFrom (fun u => stopCoreOk u p) none (fun u => u)
    ErrorKind.accessWithoutHandle s e t

def stopCoreCase : Prop := SilentRuleCase stopCoreOk stopCoreRule

theorem stopCore_case : stopCoreCase := by
  exact silentRule_case (fun _ _ _ => Iff.rfl)

def stopCoreErrorIff : Prop := RuleErrorIff stopCoreOk ErrorKind.accessWithoutHandle stopCoreRule

theorem stopCore_errorIff : stopCoreErrorIff := by
  exact silentRule_errorIff (fun _ _ _ => Iff.rfl)

def stopCoreFrame : Prop := RuleFrame stopCoreRule

theorem stopCore_frame : stopCoreFrame := by
  exact silentRule_frame (fun _ _ _ => Iff.rfl)

end Gabbro.Core.Base.Impl.Group
