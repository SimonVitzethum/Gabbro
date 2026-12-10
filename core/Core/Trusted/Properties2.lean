module

public import Core.Trusted.Properties

/-
  Further guarantees of the reference machine: lock discipline, answer provenance, constant-time comparison,
  rights that only shrink, order obligations and crash consistency. Each is a predicate on a single step in the state before it (`…At`) lifted to a
  run with `AllSteps`, exactly like the guarantees in `Properties`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Lock discipline: a lock is acquired only when it is free and at a rank above every rank the context
    already holds and at the one rank the lock keeps, and a lock is released only by its owner. -/
def lockDisciplineAt (s : State) : Step → Prop
  | .lockAcquire c l rank =>
      (∀ l' r', s.locks l' = some (c, r') → r' < rank) ∧ s.locks l = none ∧ ∀ r, s.lockRank l = some r → r = rank
  | .lockRelease c l => ∃ r, s.locks l = some (c, r)
  | _ => True

/-- Lock discipline of a run: every step satisfies `lockDisciplineAt` in the state before it. -/
def LockDiscipline (init : State) (steps : Run) : Prop := AllSteps init steps lockDisciplineAt

/-- Answer provenance: the outside may send any message at any time, so the program takes an answer as the
    authority of an effect only when its context received it to a question that context had already asked
    when it arrived,
    and it asks every question once, so every answer it relies on belongs to exactly one asking. -/
def askProvenanceAt (s : State) : Step → Prop
  | .ask _ qid => qid ∉ s.asked
  | .send c _ _ _ (some a) => (c, a) ∈ s.prompted
  | .grant c _ _ (some a) => (c, a) ∈ s.prompted
  | .access c _ _ (some a) _ => (c, a) ∈ s.prompted
  | _ => True

/-- Answer provenance in a run: every step satisfies `askProvenanceAt` in the state before it. -/
def AskProvenance (init : State) (steps : Run) : Prop := AllSteps init steps askProvenanceAt

/-- Constant time: when a fixed duration is declared, every comparison step carries it. -/
def ctEqDurAt (d : Option Nat) (_ : State) : Step → Prop
  | .ctEq _ _ _ dur => ∀ n, d = some n → dur = n
  | _ => True

/-- Constant time in a run: when a duration `d` is declared, every comparison takes it (`ctEqDurAt`). This leg
    carries a hardware row into the run and adds nothing of its own: `declare consttime N` selects the row
    `compare` (every comparison instruction takes `N`), so it holds under that assumption. That secrets do not
    change when anything happens is the timed noninterference of the goal, not this leg. -/
def ConstTime (d : Option Nat) (init : State) (steps : Run) : Prop := AllSteps init steps (ctEqDurAt d)

/-- Rights only shrink: a protected handle keeps a bit set of its old rights. -/
def rightsOnlyShrinkAt (s : State) : Step → Prop
  | .protect _ via rights => Nat.land rights via.rights = rights
  | _ => True

/-- Rights only shrink in a run: every step satisfies `rightsOnlyShrinkAt` in the state before it. -/
def RightsOnlyShrink (init : State) (steps : Run) : Prop := AllSteps init steps rightsOnlyShrinkAt

/-- Order obligations: a required point was marked before, in this start (a crash forgets every point). -/
def requiredAt (s : State) : Step → Prop
  | .require _ p => p ∈ s.marked
  | _ => True

/-- Every requirement has a mark of its point before it in happens-before, with no crash between, as in B
    and S: a mark another context makes reaches the requirement only through a synchronisation, not by the order
    in which the trace happens to list them. -/
def RequiredOrdered (steps : Run) : Prop :=
  ∀ i c p, steps[i]? = some (.require c p) → ∃ j c', steps[j]? = some (.mark c' p) ∧ StepHb steps j i ∧
    ∀ k, j < k → k < i → steps[k]? ≠ some .crash

/-- Order obligations in a run: every step satisfies `requiredAt` in the state before it, and every
    requirement follows a mark of its point in happens-before (`RequiredOrdered`). -/
def Required (init : State) (steps : Run) : Prop := AllSteps init steps requiredAt ∧ RequiredOrdered steps

/-- Crash consistency: a crash may come at any point where the hardware or the host may stop the machine,
    and wherever it comes the durable contents it falls back to satisfy the declared recovery invariant. -/
def crashConsistentAt (decl : Decl) (s : State) : Step → Prop
  | .crash => ∀ img : Loc → Nat, (∀ l, img l = s.durable l ∨ (l, img l) ∈ s.dirty) → decl.recover img = true
  | _ => True

/-- Crash consistency of a run: every step satisfies `crashConsistentAt` in the state before it. -/
def CrashConsistent (decl : Decl) (init : State) (steps : Run) : Prop :=
  AllSteps init steps (crashConsistentAt decl)

/-- No conjunct is decoration: every new property is violated by some run, and one non-empty run
    satisfies the original and the new guarantees together. Kept as a statement beside the original
    so that each file stays below the size limit. -/
def RefNonEmptyStatement2 : Prop :=
  (∃ init steps, ¬ LockDiscipline init steps) ∧
  (∃ init steps, ¬ AskProvenance init steps) ∧
  (∃ d init steps, ¬ ConstTime d init steps) ∧
  (∃ init steps, ¬ RightsOnlyShrink init steps) ∧
  (∃ init steps, ¬ Required init steps) ∧
  (∃ decl init steps, ¬ CrashConsistent decl init steps) ∧
  (∃ init steps, ¬ ClausesHold init steps) ∧
  (∃ decl init steps, ¬ BoundsMet decl init steps) ∧
  (∃ decl dom dur steps, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ LockDiscipline (State.empty dom dur) steps ∧
    AskProvenance (State.empty dom dur) steps ∧
    ConstTime (some 7) (State.empty dom dur) steps ∧ RightsOnlyShrink (State.empty dom dur) steps ∧
    Required (State.empty dom dur) steps ∧
    CrashConsistent decl (State.empty dom dur) steps ∧ ClausesHold (State.empty dom dur) steps ∧
    BoundsMet decl (State.empty dom dur) steps ∧
    Faithful (State.empty dom dur) steps)

/-- Releases are declared: a send marked as a release goes on a channel on which the program declares that
    its context may release. -/
def releaseDeclaredAt (decl : Decl) (_ : State) : Step → Prop
  | .send c _ channel released _ => released = true → decl.release c channel = true
  | _ => True

/-- Releases are declared in a run: every step satisfies `releaseDeclaredAt`. -/
def ReleasesDeclared (decl : Decl) (init : State) (steps : Run) : Prop :=
  AllSteps init steps (releaseDeclaredAt decl)

/-- Domain changes are declared: a context switches to a domain only where the text lets its current domain go
    (`declare switch`), so a budget, share or limit of its domain is not escaped by a change the text does not
    name; and a context is spawned only into the domain the text declares for it (its start domain), as S
    starts every thread of a context in that domain, so a spawn changes no domain the text does not fix. -/
def switchDeclaredAt (decl : Decl) (s : State) : Step → Prop
  | .switchDomain c d => decl.switches (s.dom c) d = true
  | .spawn _ c' d => d = s.startDom c'
  | _ => True

/-- Declared domain changes in a run. -/
def SwitchesDeclared (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (switchDeclaredAt decl)

/-- A crash ends the memory of its start, as on S: a step of a program context uses no cell created before the
    last crash, only the cell of the handle's generation created in this start (the durable cell is created
    again after a crash, and keeps its contents); and every cell that overlaps the durable region the text
    declares (`dur`: word address and number of words) is that region. -/
def CrashScoped (dur : Option (Nat × Nat)) (outside : Ctx → Bool) (init : State) (steps : Run) : Prop :=
  AllSteps init steps fun s st => (outside st.ctx = false → ∀ cap, st.capUsed = some cap →
    cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
    ∀ c base size label kind purpose d ly ex b n, st = .alloc c base size label kind purpose d ly ex →
      dur = some (b, n) → base < b + n → b < base + size → base = b ∧ size = n

end Gabbro.Core.Ref
