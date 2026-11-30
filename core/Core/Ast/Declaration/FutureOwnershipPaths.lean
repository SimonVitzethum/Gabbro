module

public import Core.Ast.Declaration.FutureOwnership

@[expose] public section

namespace Gabbro.Core.Ast.FutureOwnership

/-- A structural source path, independent of any ownership state. The Boolean
records whether execution falls through to the enclosing continuation. -/
inductive Path : Flow → List Event → Bool → Prop where
  | skip : Path .skip [] true
  | event : Path (.event event) [event] true
  | seqStopped : Path first events false → Path (.seq first rest) events false
  | seqNext : Path first before true → Path rest after continues →
      Path (.seq first rest) (before ++ after) continues
  | branchLeft : Path yes events continues → Path (.branch yes no) events continues
  | branchRight : Path no events continues → Path (.branch yes no) events continues
  | exit : Path .exit [] false
  | loopLeave : Path (.loop true body) [] true
  | loopStopped : Path body events false → Path (.loop mayLeave body) events false
  | loopNext : Path body before true → Path (.loop mayLeave body) after continues →
      Path (.loop mayLeave body) (before ++ after) continues

inductive Trace : Live → List Event → Live → Prop where
  | done : Trace live [] live
  | step : Move live event middle → Trace middle rest final →
      Trace live (event :: rest) final

theorem Trace.append {live middle final : Live} {left right : List Event}
    (first : Trace live left middle) (rest : Trace middle right final) :
    Trace live (left ++ right) final := by
  induction first with
  | done => exact rest
  | step moved _ ih => exact .step moved (ih rest)

private theorem coveredByAny {continues : Bool} {final : Live} {out : Outcome}
    (stopped : if continues then Outcome.stopped = .next final else final = ∅) :
    if continues then out = .next final else final = ∅ := by
  cases continues
  · exact stopped
  · have impossible : Outcome.stopped = .next final := stopped
    cases impossible

theorem Path.checked {flow : Flow} {events : List Event} {continues : Bool}
    (path : Path flow events continues) {live : Live} {out : Outcome}
    (balanced : Balanced flow live out) :
    ∃ final, Trace live events final ∧
      (if continues then out = .next final else final = ∅) := by
  induction path generalizing live out with
  | skip =>
    cases balanced
    exact ⟨live, .done, rfl⟩
  | event =>
    cases balanced with
    | event moved => exact ⟨_, .step moved .done, rfl⟩
  | seqStopped _ ih =>
    cases balanced with
    | seqStopped first => exact ih first
    | seqNext first _ =>
      obtain ⟨final, trace, closed⟩ := ih first
      exact ⟨final, trace, closed⟩
  | seqNext _ _ firstIH restIH =>
    cases balanced with
    | seqStopped first =>
      obtain ⟨_, _, impossible⟩ := firstIH first
      cases impossible
    | seqNext first rest =>
      obtain ⟨_, firstTrace, continued⟩ := firstIH first
      cases continued
      obtain ⟨final, suffix, result⟩ := restIH rest
      exact ⟨final, firstTrace.append suffix, result⟩
  | branchLeft _ ih =>
    cases balanced with
    | branchBoth left _ | branchRightStops left _ => exact ih left
    | branchLeftStops left _ =>
      obtain ⟨final, steps, covered⟩ := ih left
      exact ⟨final, steps, coveredByAny covered⟩
  | branchRight _ ih =>
    cases balanced with
    | branchBoth _ right | branchLeftStops _ right => exact ih right
    | branchRightStops _ right =>
      obtain ⟨final, steps, covered⟩ := ih right
      exact ⟨final, steps, coveredByAny covered⟩
  | exit =>
    cases balanced
    exact ⟨∅, .done, rfl⟩
  | loopLeave =>
    cases balanced
    exact ⟨∅, .done, rfl⟩
  | loopStopped _ ih =>
    cases balanced with
    | loop checked _ =>
      obtain ⟨final, trace, closed⟩ := ih checked
      exact ⟨final, trace, closed⟩
  | loopNext _ _ bodyIH loopIH =>
    cases balanced with
    | loop checked closed =>
      obtain ⟨middle, bodyTrace, continued⟩ := bodyIH checked
      have empty : middle = ∅ := by
        have empty := closed
        rw [continued] at empty
        exact empty
      subst middle
      obtain ⟨final, suffix, result⟩ := loopIH (.loop checked closed)
      exact ⟨final, bodyTrace.append suffix, result⟩

/-- Project a path onto one binding. A creation is `none` and a discharge
is its concrete disposition. -/
def eventsAt (slot : Nat) : List Event → List (Option Disposition)
  | [] => []
  | .create binding :: rest =>
      if slot = binding then none :: eventsAt slot rest else eventsAt slot rest
  | .consume binding disposition :: rest =>
      if slot = binding then some disposition :: eventsAt slot rest else eventsAt slot rest

/-- Each creation is followed by exactly one discharge of the same instance. -/
inductive Paired : List (Option Disposition) → Prop where
  | done : Paired []
  | pair : Paired rest → Paired (none :: some disposition :: rest)

theorem Trace.paired {live final : Live} {events : List Event}
    (trace : Trace live events final) (closed : final = ∅) (slot : Nat) :
    if slot ∈ live then
      ∃ disposition rest, eventsAt slot events = some disposition :: rest ∧ Paired rest
    else Paired (eventsAt slot events) := by
  induction trace with
  | done =>
    subst_vars
    simpa only [Finset.notMem_empty, if_false, eventsAt] using Paired.done
  | @step ownedBefore _ _ _ _ moved _ ih =>
    cases moved with
    | create fresh =>
      rename_i binding tailSteps
      by_cases same : slot = binding
      · subst binding
        simp only [Finset.mem_insert_self, if_true] at ih
        obtain ⟨disposition, rest, tail, paired⟩ := ih closed
        simp only [fresh, if_false, eventsAt, if_pos rfl, tail]
        exact .pair paired
      · have unchanged : slot ∈ insert binding ownedBefore ↔ slot ∈ ownedBefore := by
          simp only [Finset.mem_insert, same, false_or]
        simp only [unchanged] at ih
        simpa only [eventsAt, if_neg same] using ih closed
    | consume owned =>
      rename_i binding disposition tailSteps
      by_cases same : slot = binding
      · subst binding
        have erased : slot ∉ ownedBefore.erase slot := Finset.notMem_erase _ _
        simp only [erased, if_false] at ih
        simp only [owned, if_true, eventsAt, if_pos rfl]
        exact ⟨disposition, _, rfl, ih closed⟩
      · have unchanged : slot ∈ ownedBefore.erase binding ↔ slot ∈ ownedBefore := by
          exact Finset.mem_erase.trans ⟨And.right, fun member => ⟨same, member⟩⟩
        simp only [unchanged] at ih
        simpa only [eventsAt, if_neg same] using ih closed

def FutureOwnershipSoundnessAussage : Prop :=
  ∀ flow : Flow, flow.check = true → ∀ events continues, Path flow events continues →
    Trace ∅ events ∅ ∧ ∀ slot, Paired (eventsAt slot events)

theorem futureOwnershipSound : FutureOwnershipSoundnessAussage := by
  intro flow checked events continues path
  obtain ⟨out, balanced, closed⟩ := (futureOwnershipComplete flow).mp checked
  obtain ⟨final, steps, covered⟩ := path.checked balanced
  have empty : final = ∅ := by
    cases continues
    · exact covered
    · rw [show out = .next final from covered] at closed
      exact closed
  subst final
  refine ⟨steps, fun slot => ?_⟩
  simpa only [Finset.notMem_empty, if_false] using steps.paired rfl slot

/-- An early return and a fallthrough each discharge the same incoming future,
using different operations. The continuation is reachable on one arm only. -/
def FutureOwnershipErfuellbarAussage : Prop :=
  ∃ flow slot,
    flow.check = true ∧
    Path flow [.create slot, .consume slot .cancelled] false ∧
    Path flow [.create slot, .consume slot .awaited, .create slot, .consume slot .transferred] true

theorem futureOwnership_erfuellbar : FutureOwnershipErfuellbarAussage := by
  let create : Flow := .event (.create 0)
  let cancel : Flow := .event (.consume 0 .cancelled)
  let await : Flow := .event (.consume 0 .awaited)
  let transfer : Flow := .event (.consume 0 .transferred)
  let flow : Flow := .seq create (.seq (.branch (.seq cancel .exit) await) (.seq create transfer))
  refine ⟨flow, 0, ?_, ?_, ?_⟩
  · have created : Balanced create ∅ (.next {0}) :=
      .event (.create (Finset.notMem_empty _))
    have consumed (disposition) : Balanced (.event (.consume 0 disposition)) {0} (.next ∅) := by
      have empty : ({0} : Live).erase 0 = ∅ := by
        ext slot
        simp only [Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        exact fun h => h.1 h.2
      rw [← empty]
      exact .event (.consume (Finset.mem_singleton_self _))
    exact (futureOwnershipComplete flow).mpr
      ⟨_, .seqNext created (.seqNext
        (.branchLeftStops (.seqNext (consumed .cancelled) .exit) (consumed .awaited))
        (.seqNext created (consumed .transferred))), rfl⟩
  · exact .seqNext .event (.seqStopped (.branchLeft (.seqNext .event .exit)))
  · exact .seqNext .event (.seqNext (.branchRight .event) (.seqNext .event .event))

/-- A future is discharged at most once. The second disposition has no live
    future to consume, so the checker refuses create-then-consume-then-consume
    independently of the dispositions: awaiting twice and awaiting then
    cancelling are both rejected. -/
def FutureOwnershipDoubleDischargeRejectedAussage : Prop :=
  ∀ (slot : Nat) (first second : Disposition),
    Flow.check (.seq (.event (.create slot))
      (.seq (.event (.consume slot first)) (.event (.consume slot second)))) = false

theorem futureOwnership_doubleDischarge_rejected :
    FutureOwnershipDoubleDischargeRejectedAussage := by
  intro slot first second
  simp only [Flow.check, Flow.analyze, Event.update, Finset.notMem_empty, if_false,
    Finset.mem_singleton, if_true, Finset.insert_empty, Finset.notMem_erase,
    Option.map_some, Option.map_none, Option.bind_some, Option.bind_none]

end Gabbro.Core.Ast.FutureOwnership
