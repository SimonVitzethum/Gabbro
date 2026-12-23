module

public import Core.Trusted.Properties2

/- Textbook forms over `Ref` runs that no guarantee of the goal reads: public inputs and outputs with
    progress-insensitive noninterference, and the statements that no property of
  machine A is decoration. The proofs live beside this file (`NonEmpty`, `NonEmpty2`, `TextbookProofs`). -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The public inputs of a run. -/
def lowInputs (steps : Run) : List Nat :=
  steps.filterMap fun
    | .recv _ m => if m.label = 0 then some m.payload else none
    | _ => none
/-- The public outputs of a run, each with the identifier of the question it answers, which an observer of the send
sees; a declared release is not an output. -/
def lowOutputs (steps : Run) : List (Nat × Nat) :=
  steps.filterMap fun
    | .send _ m channel released _ => if channel = 0 ∧ released = false then some (m.qid, m.payload) else none
    | _ => none
/-- Progress-insensitive noninterference over a set of runs of one program: runs with the same public inputs have
prefix-comparable public outputs. A textbook form
    for the proofs, not a leg of the goal (which states noninterference as `Secure`). -/
def NI (runs : Run → Prop) : Prop :=
  ∀ r₁ r₂, runs r₁ → runs r₂ → lowInputs r₁ = lowInputs r₂ →
    lowOutputs r₁ <+: lowOutputs r₂ ∨ lowOutputs r₂ <+: lowOutputs r₁

/-- No conjunct is decoration: every property is violated by some run, and one non-empty run satisfies the trace
    guarantees listed in the witness below together for the pinned declaration (recovery `img 0 = 0`, limits 64 and
    1000), contains a crash, and contains an access or an allocation step. The crash-consistency conjunct is the
    torn one (`atomic = false`, no row 11): the pinned witness's word 0 is torn only from 0, so it holds torn
    as well. -/
def RefNonEmptyStatement : Prop :=
  (∃ init steps, ¬ MemorySafe init steps) ∧
  (∃ init steps, ¬ RaceFree init steps) ∧
  (∃ init steps, ¬ ToctouFree init steps) ∧
  (∃ init steps, ¬ LeakFree init steps) ∧
  (∃ init steps, ¬ NoDownFlow (fun ch => ch) init steps) ∧
  (∃ init steps, ¬ CryptoHygienic init steps) ∧
  (∃ init steps, ¬ Erasure (fun _ => false) init steps) ∧
  (∃ init steps, ¬ Confinement init steps) ∧
  (∃ isolated clock runs, ¬ ClockPrefix isolated clock runs) ∧
  (∃ budget init steps, ¬ BudgetsMet budget init steps) ∧
  (∃ runs, ¬ NI runs) ∧
  (∃ init steps, ¬ ClausesHold init steps) ∧
  (∃ decl init steps, ¬ BoundsMet decl init steps) ∧
  (∃ init steps, ¬ Faithful init steps) ∧
  (∃ decl dom dur, ∃ steps : Run, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
    decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some
      Step.crash) ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (fun ch => ch) (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ ClausesHold (State.empty dom dur) steps ∧
    CrashConsistent decl (State.empty dom dur) steps false ∧
    BoundsMet decl (State.empty dom dur) steps ∧ Faithful (State.empty dom dur) steps)

/-- No conjunct is decoration: every new property is violated by some run, and one non-empty run satisfies the
    guarantees listed in the witness below together for the pinned declaration (recovery `img 0 = 0`, limits 64 and
    1000), its run containing an access or allocation step, a crash and a lock cycle. Kept beside the original for
    file size. The refutation is at `atomic = true` (refuting the smaller word-atomic image set is the stronger
    claim); the satisfying conjunct is torn (`atomic = false`), as above. -/
def RefNonEmptyStatement2 : Prop :=
  (∃ init steps, ¬ LockDiscipline init steps) ∧
  (∃ init steps, ¬ AskProvenance init steps) ∧
  (∃ d init steps, ¬ ConstTime d init steps) ∧
  (∃ init steps, ¬ Required init steps) ∧
  (∃ decl init steps, ¬ CrashConsistent decl init steps true) ∧
  (∃ init steps, ¬ ClausesHold init steps) ∧
  (∃ decl init steps, ¬ BoundsMet decl init steps) ∧
  (∃ decl dom dur, ∃ steps : Run, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
    (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
    decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some
      Step.crash) ∧
    (∃ i j : Nat, ∃ c l r, steps[i]? = some (Step.lockAcquire c l r) ∧ steps[j]? = some (Step.lockRelease c l) ∧ i < j)
      ∧
    MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
    ToctouFree (State.empty dom dur) steps ∧
    LeakFree (State.empty dom dur) steps ∧ NoDownFlow (fun ch => ch) (State.empty dom dur) steps ∧
    CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
    Confinement (State.empty dom dur) steps ∧ LockDiscipline (State.empty dom dur) steps ∧
    AskProvenance (State.empty dom dur) steps ∧
    ConstTime (some 7) (State.empty dom dur) steps ∧
    Required (State.empty dom dur) steps ∧
    CrashConsistent decl (State.empty dom dur) steps false ∧ ClausesHold (State.empty dom dur) steps ∧
    BoundsMet decl (State.empty dom dur) steps ∧
    Faithful (State.empty dom dur) steps)

end Gabbro.Core.Ref
