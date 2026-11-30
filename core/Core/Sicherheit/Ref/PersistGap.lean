module

public import Core.Sicherheit.Ref.Properties
public import Core.Sicherheit.Ref.NonEmpty

/-
  Proof-only counterexample showing that the `persist` clause of `memorySafeAt` is not decoration.
  A persist through a handle the context does not hold was admitted by the former catch-all branch
  and is refused by the clause now in force. The catch-all is written inline in the statement only
  for this one comparison; it is not a second trusted property.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A freed cell at location 10 with no context holding a handle to it. -/
def persistGapState : State :=
  { State.empty (fun _ => 0) with
    cells := fun b => if b = 10 then some
      { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .freed }
      else none }

def persistGapCap : Cap := { loc := 10, gen := 0, write := true }

def persistGapStep : Step := .persist 0 persistGapCap

/-- The old catch-all admitted the one-step run; the new clause refuses it. -/
theorem persistFreedHandleSharpeningIsReal :
    AllSteps persistGapState [persistGapStep]
      (fun s st => match st with | .persist _ _ => True | _ => memorySafeAt s st) ∧
    ¬ MemorySafe persistGapState [persistGapStep] := by
  constructor
  · apply allSteps_singleton_of
    simp only [persistGapStep]
  · intro h
    have hnot : ¬ memorySafeAt persistGapState persistGapStep := by
      intro hm
      simp only [memorySafeAt, persistGapStep, Usable, persistGapState, persistGapCap,
        State.empty, List.not_mem_nil] at hm
      exact hm.1
    exact notAllSteps_of_notAt persistGapState persistGapStep hnot h

end Gabbro.Core.Ref
