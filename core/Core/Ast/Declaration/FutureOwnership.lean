module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Erase

@[expose] public section

namespace Gabbro.Core.Ast.FutureOwnership

inductive Disposition where
  | awaited
  | cancelled
  | transferred

/-- Slots identify resolved source bindings. Recreating a slot creates a new
instance, and requires the previous instance to have been consumed. -/
inductive Event where
  | create (slot : Nat)
  | consume (slot : Nat) (disposition : Disposition)

abbrev Live := Finset Nat

inductive Flow where
  | skip
  | event (event : Event)
  | seq (first rest : Flow)
  | branch (yes no : Flow)
  | exit
  | loop (mayLeave : Bool) (body : Flow)
  /-- The empty remainder of an exhaustive match. -/
  | unreachable

inductive Outcome where
  | stopped
  | next (live : Live)

def Outcome.live : Outcome → Live
  | .stopped => ∅
  | .next live => live

def Outcome.join : Outcome → Outcome → Option Outcome
  | .stopped, other | other, .stopped => some other
  | .next yes, .next no => if yes = no then some (.next yes) else none

theorem Outcome.join_self (out : Outcome) : out.join out = some out := by
  cases out <;> simp only [Outcome.join, eq_self, if_true]

theorem Outcome.join_stopped (out : Outcome) : out.join .stopped = some out := by
  cases out <;> rfl

def loopOutcome (mayLeave : Bool) : Outcome :=
  if mayLeave then .next ∅ else .stopped

def Event.update : Event → Live → Option Live
  | .create slot, live => if slot ∈ live then none else some (insert slot live)
  | .consume slot _, live => if slot ∈ live then some (live.erase slot) else none

/-- Visit each arm once. Arms that reach the continuation must agree on the
live set. A return must discharge all futures. Loops admit futures created and
discharged within an iteration, with no live future at any iteration boundary. -/
def Flow.analyze : Flow → Live → Option Outcome
  | .skip, live => some (.next live)
  | .event operation, live => (operation.update live).map Outcome.next
  | .seq first rest, live => (first.analyze live).bind fun
    | .stopped => some .stopped
    | .next afterFirst => rest.analyze afterFirst
  | .branch yes no, live =>
    (yes.analyze live).bind fun left => (no.analyze live).bind left.join
  | .exit, live => if live = ∅ then some .stopped else none
  | .loop mayLeave body, live =>
    if live = ∅ then
      (body.analyze ∅).bind fun out =>
        if out.live = ∅ then some (loopOutcome mayLeave) else none
    else none
  | .unreachable, _ => some .stopped

def Flow.check (flow : Flow) : Bool :=
  match flow.analyze ∅ with
  | none => false
  | some out => out.live == ∅

/-- Ownership steps specified as a relation, independent of the checker. -/
inductive Move : Live → Event → Live → Prop where
  | create (fresh : slot ∉ live) : Move live (.create slot) (insert slot live)
  | consume (owned : slot ∈ live) :
      Move live (.consume slot disposition) (live.erase slot)

theorem Event.update_iff (event : Event) (live next : Live) :
    event.update live = some next ↔ Move live event next := by
  cases event with
  | create slot =>
    constructor
    · intro checked
      by_cases owned : slot ∈ live
      · simp only [Event.update, if_pos owned, reduceCtorEq] at checked
      · simp only [Event.update, if_neg owned, Option.some.injEq] at checked
        subst next
        exact .create owned
    · intro moved
      cases moved with
      | create fresh => simp only [Event.update, if_neg fresh]
  | consume slot disposition =>
    constructor
    · intro checked
      by_cases owned : slot ∈ live
      · simp only [Event.update, if_pos owned, Option.some.injEq] at checked
        subst next
        exact .consume owned
      · simp only [Event.update, if_neg owned, reduceCtorEq] at checked
    · intro moved
      cases moved with
      | consume owned => simp only [Event.update, if_pos owned]

/-- The named fragment with equal live sets at continuing joins, empty returns
and empty loop boundaries. Stopped arms impose no restriction on a join. -/
inductive Balanced : Flow → Live → Outcome → Prop where
  | skip : Balanced .skip live (.next live)
  | event : Move live event next → Balanced (.event event) live (.next next)
  | seqStopped : Balanced first live .stopped → Balanced (.seq first rest) live .stopped
  | seqNext : Balanced first live (.next next) → Balanced rest next out →
      Balanced (.seq first rest) live out
  | branchBoth : Balanced yes live out → Balanced no live out →
      Balanced (.branch yes no) live out
  | branchLeftStops : Balanced yes live .stopped → Balanced no live out →
      Balanced (.branch yes no) live out
  | branchRightStops : Balanced yes live out → Balanced no live .stopped →
      Balanced (.branch yes no) live out
  | exit : Balanced .exit ∅ .stopped
  | loop : Balanced body ∅ bodyOut → bodyOut.live = ∅ →
      Balanced (.loop mayLeave body) ∅ (loopOutcome mayLeave)
  | unreachable : Balanced .unreachable live .stopped

theorem Balanced.analyze {flow : Flow} {live : Live} {out : Outcome}
    (balanced : Balanced flow live out) : flow.analyze live = some out := by
  induction balanced with
  | skip => rfl
  | event moved => simp only [Flow.analyze, (Event.update_iff _ _ _).mpr moved, Option.map_some]
  | seqStopped _ checked => simp only [Flow.analyze, checked, Option.bind_some]
  | seqNext _ _ checked checkedRest =>
    simp only [Flow.analyze, checked, checkedRest, Option.bind_some]
  | branchBoth _ _ yes no =>
    simp only [Flow.analyze, yes, no, Option.bind_some, Outcome.join_self]
  | branchLeftStops _ _ yes no => simp only [Flow.analyze, yes, no, Option.bind_some, Outcome.join]
  | branchRightStops _ _ yes no =>
    simp only [Flow.analyze, yes, no, Option.bind_some, Outcome.join_stopped]
  | exit => simp only [Flow.analyze, eq_self, if_true]
  | loop _ closed checked =>
    simp only [Flow.analyze, eq_self, if_true, checked, Option.bind_some, if_pos closed]
  | unreachable => rfl

theorem Flow.balanced {flow : Flow} {live : Live} {out : Outcome}
    (checked : flow.analyze live = some out) : Balanced flow live out := by
  induction flow generalizing live out with
  | skip => cases checked; exact .skip
  | event event =>
    obtain ⟨next, updated, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact .event ((Event.update_iff _ _ _).mp updated)
  | seq first rest firstIH restIH =>
    obtain ⟨firstOut, analyzed, continued⟩ := Option.bind_eq_some_iff.mp checked
    cases firstOut with
    | stopped =>
      cases continued
      exact .seqStopped (firstIH analyzed)
    | next _ => exact .seqNext (firstIH analyzed) (restIH continued)
  | branch yes no yesIH noIH =>
    obtain ⟨left, leftChecked, rightBound⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨right, rightChecked, joined⟩ := Option.bind_eq_some_iff.mp rightBound
    have leftOk := yesIH leftChecked
    have rightOk := noIH rightChecked
    cases left with
    | stopped =>
      have same := Option.some.inj joined
      subst out
      exact .branchLeftStops leftOk rightOk
    | next s =>
      cases right with
      | stopped =>
        have same := Option.some.inj joined
        subst out
        exact .branchRightStops leftOk rightOk
      | next t =>
        change (if s = t then some (.next s) else none) = some out at joined
        by_cases same : s = t
        · simp only [if_pos same, Option.some.injEq] at joined
          subst t
          subst out
          exact .branchBoth leftOk rightOk
        · simp only [if_neg same, reduceCtorEq] at joined
  | exit =>
    unfold Flow.analyze at checked
    split at checked
    · rename_i empty
      subst live
      cases checked
      exact .exit
    · cases checked
  | loop mayLeave body bodyIH =>
    unfold Flow.analyze at checked
    split at checked
    · rename_i empty
      subst live
      obtain ⟨bodyOut, bodyChecked, closed⟩ := Option.bind_eq_some_iff.mp checked
      split at closed
      · cases closed
        exact .loop (bodyIH bodyChecked) ‹bodyOut.live = ∅›
      · cases closed
    · cases checked
  | unreachable =>
    cases checked
    exact .unreachable

def Flow.Closed (flow : Flow) : Prop :=
  ∃ out, Balanced flow ∅ out ∧ out.live = ∅

def FutureOwnershipCompletenessAussage : Prop :=
  ∀ flow : Flow, flow.check = true ↔ flow.Closed

theorem futureOwnershipComplete : FutureOwnershipCompletenessAussage := by
  intro flow
  constructor
  · unfold Flow.check
    split
    · intro bad
      cases bad
    · rename_i out checked
      intro closed
      exact ⟨out, Flow.balanced checked, beq_iff_eq.mp closed⟩
  · rintro ⟨out, balanced, closed⟩
    simp only [Flow.check, balanced.analyze, beq_iff_eq, closed]

theorem Flow.closedSkip : (Flow.skip).Closed := ⟨_, .skip, rfl⟩

theorem Flow.closedExit : (Flow.exit).Closed := ⟨_, .exit, rfl⟩

theorem Flow.closedUnreachable : (Flow.unreachable).Closed := ⟨_, .unreachable, rfl⟩

theorem Flow.Closed.seq {first rest : Flow} (left : first.Closed) (right : rest.Closed) :
    (first.seq rest).Closed := by
  obtain ⟨out, checked, empty⟩ := left
  cases out with
  | stopped => exact ⟨_, .seqStopped checked, rfl⟩
  | next live =>
    change live = ∅ at empty
    subst live
    obtain ⟨_, checkedRest, closed⟩ := right
    exact ⟨_, .seqNext checked checkedRest, closed⟩

theorem Flow.Closed.branch {yes no : Flow} (left : yes.Closed) (right : no.Closed) :
    (yes.branch no).Closed := by
  obtain ⟨leftOut, leftChecked, leftEmpty⟩ := left
  obtain ⟨rightOut, rightChecked, rightEmpty⟩ := right
  cases leftOut with
  | stopped => exact ⟨_, .branchLeftStops leftChecked rightChecked, rightEmpty⟩
  | next live =>
    cases rightOut with
    | stopped => exact ⟨_, .branchRightStops leftChecked rightChecked, leftEmpty⟩
    | next other =>
      change live = ∅ at leftEmpty
      change other = ∅ at rightEmpty
      subst live other
      exact ⟨_, .branchBoth leftChecked rightChecked, rfl⟩

theorem Flow.Closed.loop {body : Flow} (closed : body.Closed) (mayLeave : Bool) :
    (Flow.loop mayLeave body).Closed := by
  obtain ⟨_, checked, empty⟩ := closed
  exact ⟨_, .loop checked empty, by cases mayLeave <;> rfl⟩

end Gabbro.Core.Ast.FutureOwnership
