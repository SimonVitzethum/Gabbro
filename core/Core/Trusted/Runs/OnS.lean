module

public import Core.Trusted.Properties
public import Core.Trusted.Platform.S.Rules

/-
  What a run of A and a trace of S have in common, read from each: what the contexts exchanged with the
  outside, and the operations of the language each context realised, without addresses. `Goal.SRealises`
  compares them, so the marks the rules put on S's code are tied to the steps of A.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- Everything the contexts sent and received in a run of A, in order, each with its context: sends (channel,
    question, payload) and answers (question, payload), in the form machine S reads them. -/
def aExchangesAll (run : Run) : List (Nat × Bool × Nat × Nat × Nat) :=
  run.filterMap fun st => match st with
    | .send c m ch _ _ => some (c, true, ch, m.qid, m.payload)
    | .recv c m => some (c, false, 0, m.qid, m.payload)
    | _ => none

/-- The operation of the language a step of A realises, as S marks it, without addresses: the creation of a
    cell (with its label), the end of one, a grant or share (with the receiver), a lock taken or released, a
    domain entered, a clause checked, a point marked or required, a cryptographic operation (with its purpose),
    a comparison in constant time, a join (with the joined context). -/
def aMarkOf : Step → Option (Nat × Nat)
  | .alloc _ _ _ label .. => some (0, label)
  | .free .. => some (1, 0)
  | .quarantine .. => some (1, 0)
  | .grant _ d _ _ => some (2, d)
  | .share _ d _ => some (3, d)
  | .lockAcquire _ l _ => some (4, l)
  | .lockRelease _ l => some (5, l)
  | .switchDomain _ d => some (6, d)
  | .clause _ b => some (7, if b then 1 else 0)
  | .mark _ p => some (8, p)
  | .require _ p => some (9, p)
  | .crypto _ _ _ purpose _ _ => some (10, purpose)
  | .ctEq .. => some (11, 0)
  | .join _ c' => some (12, c')
  | _ => none

/-- The same operation as S marks it. -/
def sMarkOf : S.SOpV → Option (Nat × Nat)
  | .alloc _ _ label _ _ => some (0, label)
  | .finishRegion .. => some (1, 0)
  | .give t _ keep => some (if keep then 3 else 2, t)
  | .acquire l _ => some (4, l)
  | .release l => some (5, l)
  | .switchDomain d => some (6, d)
  | .clause h => some (7, if h then 1 else 0)
  | .mark p => some (8, p)
  | .require p => some (9, p)
  | .crypto _ _ purpose => some (10, purpose)
  | .ctBegin => some (11, 0)
  | .join c => some (12, c)
  | _ => none

/-- The marked operations of context `c` in a run of A, in order. -/
def aMarksOf (run : Run) (c : Ctx) : List (Nat × Nat) :=
  run.filterMap fun st => if st.ctx = c ∧ st.ofHw = false then aMarkOf st else none

/-- The marked operations of context `c` in a trace of S, in order. -/
def sMarksOf (img : S.SImage) (tr : S.STrace) (c : Nat) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then (tr.op img i).bind sMarkOf else none
    | none => none

/-- In a run of A, the outside answers only questions asked: every answer arrives after its context asked its
    question, with no crash and no other answer to that question for that context between. On S an answer
    exists only as the result of an input call, so only such runs of A can be done on S. -/
def AnswersAsked (run : Run) : Prop :=
  ∀ (i : Nat) (c : Ctx) (m : Msg), run[i]? = some (Step.recv c m) → ∃ j : Nat, j < i ∧
    run[j]? = some (Step.ask c m.qid) ∧ ∀ k : Nat, j < k → k < i → run[k]? ≠ some Step.crash ∧
      ∀ m' : Msg, run[k]? = some (Step.recv c m') → m'.qid ≠ m.qid

end Gabbro.Core.Goal
