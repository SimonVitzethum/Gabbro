module

public import Core.Ast.LowLevel.Accel.Dispatch.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelDispatch

open Gabbro.Core.Text

/-- Every submission prints to exactly its canonical token production. -/
def AccelDispatchPrintAussage : Prop :=
  ∀ (form : AccelDispatchForm) (tree : AccelDispatchTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a device, code value, argument record,
    fence or handler. -/
def AccelDispatchElaborateAussage : Prop :=
  ∀ (form : AccelDispatchForm) (tree : AccelDispatchTree form) (scope : AccelDispatchScope)
    (op : AccelDispatchInstruction),
    elaborateAccelDispatch scope tree = some op → AccelDispatchElaborationResult tree scope op

/-- The checker decision is sound and complete for the written conditions. -/
def AccelDispatchAdmissibleAussage : Prop :=
  (∀ s device code args, dispatchAdmissible s device code args = true →
      ∃ c a, typedPair s code args = some (c, a) ∧
        s.devices.contains device = true ∧ c.kernel = a.kernel ∧
        c.layout = s.layout ∧ a.layout = s.layout) ∧
  (∀ s device code args,
      (∃ c a, typedPair s code args = some (c, a) ∧
        s.devices.contains device = true ∧ c.kernel = a.kernel ∧
        c.layout = s.layout ∧ a.layout = s.layout) →
      dispatchAdmissible s device code args = true)

/-- A refused submission takes the else channel with an unchanged frame. -/
def AccelDispatchElseAussage : Prop :=
  ∀ (s : AccelDispatchState) device code args fence handler,
    dispatchAdmissible s device code args = false →
      evaluateLaunch s device code args fence handler = some (s, .elseLaunch handler)

/-- A kernel code value can never be paired with another kernel's arguments: a
    mismatched pair is refused before any queue entry is recorded. -/
def DispatchMismatchAussage : Prop :=
  ∀ (s : AccelDispatchState) device code args fence handler c a,
    typedPair s code args = some (c, a) → c.kernel ≠ a.kernel →
      evaluateLaunch s device code args fence handler = some (s, .elseLaunch handler)

/-- Generic safety of a submitted packet: only a code value and an argument
    record of the same kernel under the row's dispatch layout reach the queue.
    The statement reads queue entries of the machine state and never repeats the
    defining equality of the evaluator. -/
def AccelDispatchTypedAussage : Prop :=
  ∀ (s : AccelDispatchState) device code args fence handler
    (next : AccelDispatchState) (entry : DispatchEntry),
    (∀ e ∈ s.submitted, typedEntry s.layout e) →
    evaluateLaunch s device code args fence handler = some (next, .submitted entry) →
      typedEntry s.layout entry ∧ entry ∈ next.submitted ∧
      ∀ e ∈ next.submitted, typedEntry next.layout e

/-- A completed entry is one that was submitted on this device and whose fence
    value the device has reached; it moves into the completed ledger. -/
def AccelDispatchCompletionAussage : Prop :=
  ∀ (s : AccelDispatchState) device handler
    (next : AccelDispatchState) (entry : DispatchEntry),
    evaluateCompletion s device handler = some (next, .completed entry) →
      entry ∈ s.submitted ∧ entry.device = device ∧ s.fenceValue ≥ entry.fence ∧
      entry ∈ next.completed

/-- Exhausting the declared budget takes the else channel and records no
    completion: the submitted and completed ledgers are unchanged. -/
def AccelDispatchBudgetAussage : Prop :=
  ∀ (s : AccelDispatchState) device handler (next : AccelDispatchState),
    s.budget = 0 →
    evaluateCompletion s device handler = some (next, .elseCompletion handler) →
      next.submitted = s.submitted ∧ next.completed = s.completed

/-- A non-degenerate instance: the well-formed GPU row's layout pairs one
    kernel's code and arguments, the fence is reached, and the device answer
    completes the submitted packet. -/
def AccelDispatchSatisfiableAussage : Prop :=
  ∃ (op : AccelDispatchInstruction) (s next next2 : AccelDispatchState)
    (entry : DispatchEntry),
    op = .launch 0 0 0 3 0 ∧
    s.layout = 2 ∧ s.codes = [⟨0, 2⟩] ∧ s.argumentRecords = [⟨0, 2⟩] ∧
    s.devices = [0] ∧ s.fenceValue = 5 ∧ s.completionAnswer = true ∧ s.budget = 1 ∧
    evaluateLaunch s 0 0 0 3 0 = some (next, .submitted entry) ∧
    typedEntry next.layout entry ∧
    evaluateCompletion next 0 0 = some (next2, .completed entry)

/-- The complete proved statement of the L19.9 form. -/
def AccelDispatchFormAussage : Prop :=
  AccelDispatchPrintAussage ∧ AccelDispatchElaborateAussage ∧
    AccelDispatchSatisfiableAussage

/-- The complete proved packet of the L19.9 family. -/
def AccelDispatchAussage : Prop :=
  AccelDispatchFormAussage ∧ AccelDispatchAdmissibleAussage ∧
    AccelDispatchElseAussage ∧ DispatchMismatchAussage ∧
    AccelDispatchTypedAussage ∧ AccelDispatchCompletionAussage ∧
    AccelDispatchBudgetAussage

end Gabbro.Core.Ast.LowLevel.AccelDispatch
