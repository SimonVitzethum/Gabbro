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
    a `recv` step appends to the answer log of the projected state. -/
theorem simulates_satisfiable :
    ∃ (Sys Ev : Type) (step : Sys → Option Ev → Sys → Prop)
      (emit : Option Ev → Option Step) (abs : Sys → State),
      Simulates step emit abs ∧ ∃ s e t, step s e t ∧ abs t ≠ abs s := by
  let m : Msg := { qid := 0, label := 0, payload := 0 }
  refine ⟨State, Step, (fun s e t => ∃ r, e = some r ∧ t = Step.apply s r), id, id, ?_, ?_⟩
  · refine ⟨?_⟩
    intro s e t hs
    rcases hs with ⟨r, he, ht⟩
    left
    exact ⟨r, by rw [he]; rfl, ht⟩
  · refine ⟨State.empty (fun _ => 0), some (.recv 0 m), Step.apply (State.empty (fun _ => 0)) (.recv 0 m),
      ⟨.recv 0 m, rfl, rfl⟩, ?_⟩
    intro h
    have h' := congrArg (fun t : State => t.answered) h
    simp only [Step.apply, State.empty, List.nil_append] at h'
    cases h'

/-- A step that changes the projection without emitting anything is not a simulation. -/
theorem simulates_nonTrivial :
    ∃ (Sys Ev : Type) (step : Sys → Option Ev → Sys → Prop)
      (emit : Option Ev → Option Step) (abs : Sys → State), ¬ Simulates step emit abs := by
  let m : Msg := { qid := 0, label := 0, payload := 0 }
  refine ⟨State, Step, (fun s _ t => t ≠ s), (fun _ => none), id, ?_⟩
  intro hsim
  let s : State := State.empty (fun _ => 0)
  let t : State := Step.apply s (.recv 0 m)
  have hne : t ≠ s := by
    intro h
    have h' := congrArg (fun u : State => u.answered) h
    simp only [t, s, Step.apply, State.empty, List.nil_append] at h'
    cases h'
  rcases hsim.follows s (some (.recv 0 m)) t hne with ⟨r, he, _⟩ | ⟨he, ht⟩
  · cases he
  · cases he
    exact hne ht

end Gabbro.Core.Ref
