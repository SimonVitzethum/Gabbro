module

public import Core.Ast.LowLevel.Exec.ThreadSwitch.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ThreadSwitch

open Gabbro.Core.Text

/-- Every thread-switch form prints to exactly its canonical token production. -/
def ThreadPrintAussage : Prop :=
  ∀ (form : ThreadSwitchForm) (tree : ThreadTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a thread or a handler. -/
def ThreadElaborateAussage : Prop :=
  ∀ (form : ThreadSwitchForm) (tree : ThreadTree form) (scope : ThreadScope)
    (op : ThreadInstruction),
    elaborateThread scope tree = some op → ThreadElaborationResult tree scope op

/-- The checker decision is exactly the conjunction of its three conditions. -/
def SwitchAdmissibleAussage : Prop :=
  ∀ s source target,
    switchAdmissible s source target = true ↔
      hasThread s source = true ∧ hasThread s target = true ∧
        sameDomainOrDeclared s source target = true

/-- A switch runs only between threads of one domain, except over a transition
    the program declared by name. -/
def ThreadDomainAussage : Prop :=
  (∀ s source target domain,
    threadDomain s source = some domain → threadDomain s target = some domain →
      sameDomainOrDeclared s source target = true) ∧
  (∀ s source target fromDomain toDomain,
    threadDomain s source = some fromDomain → threadDomain s target = some toDomain →
      fromDomain ≠ toDomain →
      s.transitions.any (fun p => p.1 == source && p.2 == target) = false →
      sameDomainOrDeclared s source target = false)

/-- A refused switch takes the else channel with an unchanged frame. -/
def SwitchElseAussage : Prop :=
  ∀ s target handler,
    switchAdmissible s s.current target = false →
      evaluateSwitch s target handler = some (s, .elseSwitch handler)

/-- An admitted switch saves the live context into the source thread's saved
    frame, restores the target context into the live registers and moves the core
    to the named thread. -/
def SwitchContextAussage : Prop :=
  ∀ s target handler,
    switchAdmissible s s.current target = true →
      ∃ next, evaluateSwitch s target handler = some (next, .switched s.current target) ∧
        next.current = target ∧ next.live = contextAt s target ∧
        next.contexts = s.contexts.map
          (fun entry => if entry.1 == s.current then (entry.1, s.live) else entry)

/-- Held authority stays with its thread: a switch never changes the authority
    ledger, in either channel. -/
def SwitchAuthorityAussage : Prop :=
  ∀ op s outcome, ThreadInstruction.evaluate op s = some outcome →
    outcome.1.authority = s.authority

/-- Non-degeneracy: two held threads of one domain admit a switch that restores
    the target context. No compiler run is involved. -/
def SwitchSatisfiableAussage : Prop :=
  ∃ s target handler outcome,
    switchAdmissible s s.current target = true ∧
    evaluateSwitch s target handler = some outcome ∧
    outcome.2 = .switched s.current target ∧ outcome.1.current = target

def SwitchToThreadAussage : Prop :=
  ThreadPrintAussage ∧ ThreadElaborateAussage ∧ ThreadDomainAussage ∧ SwitchAdmissibleAussage ∧
    SwitchElseAussage ∧ SwitchContextAussage ∧ SwitchAuthorityAussage ∧
    SwitchSatisfiableAussage

def ThreadSwitchAussage : Prop := SwitchToThreadAussage

end Gabbro.Core.Ast.LowLevel.ThreadSwitch
