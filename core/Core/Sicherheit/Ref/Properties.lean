module

public import Core.Sicherheit.Ref.Machine

/-
  The guarantees over `Ref` runs (PERFECT-MODEL §2.7). Each is a predicate on a run, defined by what a
  single step may do in the state before it. `NI` compares runs. Nothing here mentions `Impl`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Memory safety: every access and every free hits a live allocation through authority of its generation. -/
def memorySafeAt (s : State) : Step → Prop
  | .access c ev .. =>
      ∃ cell, s.mem ev.loc = some cell ∧ cell.live = true ∧
        ∃ cap ∈ s.held c, cap.loc = ev.loc ∧ cap.gen = cell.gen
  | .free c loc _ =>
      ∃ cell, s.mem loc = some cell ∧ cell.live = true ∧
        ∃ cap ∈ s.held c, cap.loc = loc ∧ cap.gen = cell.gen
  | _ => True

def MemorySafe (init : State) (steps : Run) : Prop := AllSteps init steps memorySafeAt

/-- Race freedom in the C11 sense over the events of the run. -/
def RaceFree (init : State) (steps : Run) : Prop :=
  ∀ i j, ¬ Race (init.after steps).events i j

/-- An effect depends only on the newest answer to its question. -/
def toctouFreeAt (s : State) : Step → Prop
  | .access _ _ _ (some a) _ => (s.answered.filter fun m => m.qid = a.qid).getLast? = some a
  | _ => True

def ToctouFree (init : State) (steps : Run) : Prop := AllSteps init steps toctouFreeAt

/-- No data flows down: a send respects its channel unless released; a write respects the cell label. -/
def leakFreeAt (s : State) : Step → Prop
  | .send _ m channel released => released = true ∨ m.label ≤ channel
  | .access _ ev valueLabel .. =>
      ev.kind.writes = true → ∀ cell, s.mem ev.loc = some cell → valueLabel ≤ cell.label
  | _ => True

def LeakFree (init : State) (steps : Run) : Prop := AllSteps init steps leakFreeAt

/-- A key is only used by a cryptographic operation; a nonce is used at most once. -/
def cryptoHygienicAt (s : State) : Step → Prop
  | .access _ ev .. => ∀ cell, s.mem ev.loc = some cell → cell.kind ≠ Kind.key
  | .crypto _ key nonce _ =>
      (∃ cell, s.mem key = some cell ∧ cell.kind = Kind.key) ∧
      ∀ n, nonce = some n → (∃ cell, s.mem n = some cell ∧ cell.kind = Kind.nonce) ∧ s.nonceUses n = 0
  | _ => True

def CryptoHygienic (init : State) (steps : Run) : Prop := AllSteps init steps cryptoHygienicAt

/-- Erasure: a secret cell is overwritten before its lifetime ends. -/
def erasureAt (s : State) : Step → Prop
  | .free _ loc _ => ∀ cell, s.mem loc = some cell → cell.label = 0 ∨ cell.value = 0
  | _ => True

def Erasure (init : State) (steps : Run) : Prop := AllSteps init steps erasureAt

/-- Confinement: a write uses a write right, a grant passes only a held right. -/
def confinementAt (s : State) : Step → Prop
  | .access c ev .. =>
      ev.kind.writes = true → ∃ cap ∈ s.held c, cap.loc = ev.loc ∧ cap.write = true
  | .grant c _ cap => cap ∈ s.held c
  | _ => True

def Confinement (init : State) (steps : Run) : Prop := AllSteps init steps confinementAt

/-- Time isolation: the clock a context in an isolated domain reads is its own domain's elapsed time. -/
def timeIsolationAt (iso : Domain → Domain → Prop) (s : State) : Step → Prop
  | .clockRead c observed => (∃ a, iso a (s.dom c)) → observed = s.elapsed (s.dom c)
  | _ => True

def TimeIsolation (iso : Domain → Domain → Prop) (init : State) (steps : Run) : Prop :=
  AllSteps init steps (timeIsolationAt iso)

/-- Budgets: no domain ever exceeds its budget. -/
def BudgetsMet (budget : Domain → Option Nat) (init : State) (steps : Run) : Prop :=
  ∀ k d b, budget d = some b → (init.after (steps.take k)).elapsed d ≤ b

/-- The public inputs of a run. -/
def lowInputs (steps : Run) : List Nat :=
  steps.filterMap fun
    | .recv _ m => if m.label = 0 then some m.payload else none
    | _ => none

/-- The public outputs of a run; a declared release is not an output. -/
def lowOutputs (steps : Run) : List Nat :=
  steps.filterMap fun
    | .send _ m channel released => if channel = 0 ∧ released = false then some m.payload else none
    | _ => none

/-- Termination-insensitive noninterference over a set of runs of one program. -/
def NI (runs : Run → Prop) : Prop :=
  ∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
    lowOutputs r₁ <+: lowOutputs r₂ ∨ lowOutputs r₂ <+: lowOutputs r₁

/-- Every property is violated by some run and satisfied by some run: none is `True`. -/
def RefNonEmptyStatement : Prop :=
  (∃ init steps, ¬ MemorySafe init steps) ∧
  (∃ init steps, ¬ RaceFree init steps) ∧
  (∃ init steps, ¬ ToctouFree init steps) ∧
  (∃ init steps, ¬ LeakFree init steps) ∧
  (∃ init steps, ¬ CryptoHygienic init steps) ∧
  (∃ init steps, ¬ Erasure init steps) ∧
  (∃ init steps, ¬ Confinement init steps) ∧
  (∃ iso init steps, ¬ TimeIsolation iso init steps) ∧
  (∃ budget init steps, ¬ BudgetsMet budget init steps) ∧
  (∃ runs, ¬ NI runs) ∧
  (∃ init steps, MemorySafe init steps ∧ RaceFree init steps ∧ ToctouFree init steps ∧ LeakFree init steps ∧
    CryptoHygienic init steps ∧ Erasure init steps ∧ Confinement init steps)

end Gabbro.Core.Ref
