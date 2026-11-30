module

public import Core.Trusted.Simulation

/-
  The generic simulation notion is neither vacuous nor trivial. A concrete simulation is the reference
  machine simulating itself, with the identity projection and emission, and it has a step that changes
  the projection. A system whose step changes the projection while emitting nothing is not a simulation.
  These are statements about small closed systems, not runs of a checker or a compiler.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The reference machine simulates itself non-trivially: emission and projection are identities, and
    an `endCtx` step changes the projected state. -/
theorem simulates_satisfiable :
    ∃ (Sys Ev : Type) (step : Sys → Option Ev → Sys → Prop)
      (emit : Option Ev → Option Step) (abs : Sys → State),
      Simulates step emit abs ∧ ∃ s e t, step s e t ∧ abs t ≠ abs s := by
  refine ⟨State, Step, (fun s e t => ∃ r, e = some r ∧ t = Step.apply s r), id, id, ?_, ?_⟩
  · refine ⟨?_⟩
    intro s e t hs
    rcases hs with ⟨r, he, ht⟩
    left
    exact ⟨r, by rw [he], ht⟩
  · let s : State := State.empty (fun _ => 0)
    refine ⟨s, some (.endCtx 0), Step.apply s (.endCtx 0), ⟨.endCtx 0, rfl, rfl⟩, ?_⟩
    intro h
    have h' : true = false := by
      simpa only [Step.apply, State.empty, upd, if_pos rfl] using congrArg (fun t : State => t.ended 0) h
    cases h'

/-- A step that changes the projection without emitting anything is not a simulation. -/
theorem simulates_nonTrivial :
    ∃ (Sys Ev : Type) (step : Sys → Option Ev → Sys → Prop)
      (emit : Option Ev → Option Step) (abs : Sys → State), ¬ Simulates step emit abs := by
  refine ⟨State, Step, (fun s _ t => t ≠ s), (fun _ => none), id, ?_⟩
  intro hsim
  let s : State := State.empty (fun _ => 0)
  let t : State := Step.apply s (.endCtx 0)
  have hne : t ≠ s := by
    intro h
    have h' : true = false := by
      simpa only [t, Step.apply, State.empty, upd, if_pos rfl] using congrArg (fun u : State => u.ended 0) h
    cases h'
  rcases hsim.follows s (some (.endCtx 0)) t hne with ⟨r, he, _⟩ | ⟨he, ht⟩
  · cases he
  · cases he
    exact hne ht

end Gabbro.Core.Ref
