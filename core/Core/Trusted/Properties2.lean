module

public import Core.Trusted.Properties

/-
  The guarantees added to the reference vocabulary for the ten reported gaps. Each is a predicate on a
  single step in the state before it (`…At`) lifted to a run with `AllSteps`, exactly like the guarantees
  in `Properties`. Device and lane accesses need no new step: an `access` through a handle whose cell has
  kind `.device` is a device access, and a lane access is an `access` with a lane-tagged event; `bindRegion`
  is `alloc`, `lend` is `grant` and `fence` is a location-free event. No definition here mentions `Impl`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Lock discipline: a lock is acquired at a rank above every rank the context already holds, a lock
    held by another context may only be joined, and a lock is released only by its owner. -/
def lockDisciplineAt (s : State) : Step → Prop
  | .lockAcquire c l rank =>
      (∀ l' r', s.locks l' = some (c, r') → r' < rank) ∧
      (match s.locks l with | none => True | some (c', _) => c' ≠ c)
  | .lockRelease c l => ∃ r, s.locks l = some (c, r)
  | _ => True

/-- Lock discipline of a run: every step satisfies `lockDisciplineAt` in the state before it. -/
def LockDiscipline (init : State) (steps : Run) : Prop := AllSteps init steps lockDisciplineAt

/-- Answer provenance: a message is received only for a question that was asked, and a question is asked
    once, so every answer belongs to exactly one asking. -/
def askProvenanceAt (s : State) : Step → Prop
  | .recv _ m => m.qid ∈ s.asked
  | .ask _ qid => qid ∉ s.asked
  | _ => True

/-- Answer provenance in a run: every step satisfies `askProvenanceAt` in the state before it. -/
def AskProvenance (init : State) (steps : Run) : Prop := AllSteps init steps askProvenanceAt

/-- A device phase change needs a writable device handle of that device held by the context. -/
def devicePhaseAt (s : State) : Step → Prop
  | .devicePhase c dev _ =>
      ∃ cap ∈ s.held c, ∃ cell, s.cells cap.loc = some cell ∧ cell.kind = .device ∧ cap.loc = dev ∧ cap.write = true
  | _ => True

/-- Device phases in a run: every step satisfies `devicePhaseAt` in the state before it. -/
def DevicePhase (init : State) (steps : Run) : Prop := AllSteps init steps devicePhaseAt

/-- Only a running context performs an effect; status transitions and a crash are not effects. -/
def activeOnlyAt (s : State) (st : Step) : Prop :=
  match st with
  | .suspend .. | .resume .. | .stopCore .. | .crash => True
  | _ => s.status st.ctx = .running

/-- Only active contexts act in a run: every step satisfies `activeOnlyAt` in the state before it. -/
def ActiveOnly (init : State) (steps : Run) : Prop := AllSteps init steps activeOnlyAt

/-- Crash consistency: a crash is only admitted from a state in which memory equals its durable image and
    every write has been persisted since. -/
def crashConsistentAt (s : State) : Step → Prop
  | .crash => (∀ l, s.word l = s.durable l) ∧ s.unpersisted = []
  | _ => True

/-- Crash consistency of a run: every step satisfies `crashConsistentAt` in the state before it. -/
def CrashConsistent (init : State) (steps : Run) : Prop := AllSteps init steps crashConsistentAt

/-- Constant time: every comparison step carries the declared fixed duration. -/
def ctEqDurAt (d : Nat) (_ : State) : Step → Prop
  | .ctEq _ _ _ dur => dur = d
  | _ => True

/-- Constant time in a run: every comparison takes the declared duration `d` (`ctEqDurAt`). -/
def ConstTime (d : Nat) (init : State) (steps : Run) : Prop := AllSteps init steps (ctEqDurAt d)

/-- Barriers in rounds: a member arrives once per round and passes only after it arrived; the `k`-th
    pass of a member needs the `k`-th arrival of every member of its group. -/
def barrierCompleteAt (s : State) : Step → Prop
  | .barrier c g =>
      c ∈ s.groupMembers g ∧ s.arrived g c = s.passed g c + 1 ∧
        ∀ c' ∈ s.groupMembers g, s.passed g c + 1 ≤ s.arrived g c'
  | .arrive c g => c ∈ s.groupMembers g ∧ s.arrived g c = s.passed g c
  | _ => True

/-- Complete barriers in a run: every step satisfies `barrierCompleteAt` in the state before it. -/
def BarrierComplete (init : State) (steps : Run) : Prop := AllSteps init steps barrierCompleteAt

/-- Rights only shrink: a protected handle keeps a bit set of its old rights. -/
def rightsOnlyShrinkAt (s : State) : Step → Prop
  | .protect c via rights =>
      ∃ old ∈ s.held c, old.loc = via.loc ∧ old.gen = via.gen ∧ Nat.land rights old.rights = rights
  | _ => True

/-- Rights only shrink in a run: every step satisfies `rightsOnlyShrinkAt` in the state before it. -/
def RightsOnlyShrink (init : State) (steps : Run) : Prop := AllSteps init steps rightsOnlyShrinkAt

/-- A jump goes only to a declared state. -/
def jumpDeclaredAt (s : State) : Step → Prop
  | .jump _ t => t ∈ s.declared
  | _ => True

/-- Declared jumps in a run: every step satisfies `jumpDeclaredAt` in the state before it. -/
def JumpDeclared (init : State) (steps : Run) : Prop := AllSteps init steps jumpDeclaredAt

/-- Erasure order: taking a handle back ends the life of a high cell; it must already be erased, so
    erasing precedes quarantine. -/
def takeBackOrderAt (s : State) : Step → Prop
  | .takeBack _ via => ∀ cell, s.cells via.loc = some cell → 0 < cell.label → s.word via.loc = 0
  | _ => True

/-- Take-back order in a run: every step satisfies `takeBackOrderAt` in the state before it. -/
def ErasureOrder (init : State) (steps : Run) : Prop := AllSteps init steps takeBackOrderAt

/-- No conjunct is decoration: every new property is violated by some run, and one non-empty run
    satisfies the original and the new guarantees together. Kept as a statement beside the original
    so that each file stays below the size limit. -/
def RefNonEmptyStatement2 : Prop :=
  (∃ init steps, ¬ LockDiscipline init steps) ∧
  (∃ init steps, ¬ AskProvenance init steps) ∧
  (∃ init steps, ¬ DevicePhase init steps) ∧
  (∃ init steps, ¬ ActiveOnly init steps) ∧
  (∃ init steps, ¬ CrashConsistent init steps) ∧
  (∃ d init steps, ¬ ConstTime d init steps) ∧
  (∃ init steps, ¬ BarrierComplete init steps) ∧
  (∃ init steps, ¬ RightsOnlyShrink init steps) ∧
  (∃ init steps, ¬ JumpDeclared init steps) ∧
  (∃ init steps, ¬ ErasureOrder init steps) ∧
  (∃ init steps, steps ≠ [] ∧ MemorySafe init steps ∧ RaceFree init steps ∧ ToctouFree init steps ∧
    LeakFree init steps ∧ NoDownFlow init steps ∧ CryptoHygienic init steps ∧ Erasure init steps ∧
    Confinement init steps ∧ LockDiscipline init steps ∧ AskProvenance init steps ∧
    DevicePhase init steps ∧ ActiveOnly init steps ∧ CrashConsistent init steps ∧
    ConstTime 7 init steps ∧ BarrierComplete init steps ∧ RightsOnlyShrink init steps ∧
    JumpDeclared init steps ∧ ErasureOrder init steps)

end Gabbro.Core.Ref
