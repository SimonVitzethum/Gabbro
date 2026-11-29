module

public import Core.Ast.LowLevel.Accel.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Accel

/-- A barrier never releases at a partial arrival: with a well-formed counter
    below the group size, a released state has the last lane counted and a
    waiting state has fewer arrivals than lanes. A non-uniform path takes the
    refusal channel. -/
def BarrierNeverPartialAussage : Prop :=
  ∀ (group : GroupShape) (path : List BranchCondition) (state : BarrierState)
    (outcome : BarrierOutcome),
    state.arrived < group.lanes.length →
    barrierStep group path state = outcome →
      match outcome with
      | .refused => ¬ (uniformPathDecide path = true ∧ group.lanes ≠ [])
      | .waiting next =>
          next.arrived < group.lanes.length ∧ next.generation = state.generation ∧
            next.events = state.events
      | .released next =>
          next.arrived = 0 ∧ next.generation = state.generation + 1 ∧
            next.events = state.events + 1 ∧ state.arrived + 1 = group.lanes.length

theorem barrierNeverPartial : BarrierNeverPartialAussage := by
  intro group path state outcome hinv hstep
  by_cases hu : uniformPathDecide path = true ∧ group.lanes ≠ []
  · have hs : barrierStep group path state =
        (if state.arrived + 1 < group.lanes.length then
          .waiting { state with arrived := state.arrived + 1 }
        else .released ⟨0, state.generation + 1, state.events + 1⟩) := by
      rw [barrierStep, if_pos hu]
    by_cases hlt : state.arrived + 1 < group.lanes.length
    · have hout : barrierStep group path state =
          .waiting { state with arrived := state.arrived + 1 } := by
        rw [hs, if_pos hlt]
      rw [hout]
      exact ⟨hlt, rfl, rfl⟩
    · have hout : barrierStep group path state =
          .released ⟨0, state.generation + 1, state.events + 1⟩ := by
        rw [hs, if_neg hlt]
      rw [hout]
      refine ⟨rfl, rfl, rfl, ?_⟩
      omega
  · have hout : barrierStep group path state = .refused := by
      rw [barrierStep, if_neg hu]
    rw [hout]
    intro hne
    exact hu hne

/-- A condition that reads the lane index sends the barrier to the refusal
    channel instead of letting it hang. -/
def BarrierRefusalAussage : Prop :=
  ∀ (group : GroupShape) (path : List BranchCondition) (state : BarrierState),
    (∃ condition ∈ path, condition.uniform = false) →
      barrierStep group path state = .refused

theorem barrierRefusal : BarrierRefusalAussage := by
  intro group path state h
  have hd : uniformPathDecide path = false := uniformPathDecide_false_of_member h
  have hc : ¬ (uniformPathDecide path = true ∧ group.lanes ≠ []) := by
    intro hc
    rcases hc with ⟨hc1, _⟩
    rw [hd] at hc1
    simp only [Bool.false_eq_true] at hc1
  rw [barrierStep, if_neg hc]

/-- A concrete admitted barrier: the last lane releases the group and the
    event counter advances. No compiler run is involved. -/
def BarrierSatisfiableAussage : Prop :=
  ∃ (group : GroupShape) (state next : BarrierState),
    GroupShape.wellFormed group ∧
    barrierStep group [] state = .released next ∧
    state.arrived + 1 = group.lanes.length ∧
    next.arrived = 0 ∧ next.generation = state.generation + 1 ∧
      next.events = state.events + 1

theorem barrierSatisfiable : BarrierSatisfiableAussage := by
  refine ⟨⟨[0, 1, 2], 1⟩, ⟨2, 5, 9⟩, ⟨0, 6, 10⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, Nat.reduceEqDiff, or_false, not_false_eq_true, true_and, and_true]
    · intro h
      cases h
    · simp only [Nat.zero_lt_one]
  · rw [barrierStep, if_pos]
    · rw [if_neg]
      · rfl
      · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
          Nat.reduceLT, not_false_eq_true]
    · constructor
      · rfl
      · intro h
        cases h
  · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
  · rfl
  · rfl
  · rfl

/-- A concrete refused barrier from a lane-dependent condition. -/
def BarrierLaneDependentAussage : Prop :=
  ∃ (group : GroupShape) (state : BarrierState),
    GroupShape.wellFormed group ∧ barrierStep group [.laneLess 4] state = .refused

theorem barrierLaneDependent : BarrierLaneDependentAussage := by
  refine ⟨⟨[0, 1], 1⟩, ⟨0, 0, 0⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_nil, List.mem_singleton, List.not_mem_nil,
        Nat.reduceEqDiff, not_false_eq_true, true_and, and_true]
    · intro h
      cases h
    · simp only [Nat.zero_lt_one]
  · have hd : uniformPathDecide [.laneLess 4] = false := by
      simp only [uniformPathDecide, BranchCondition.uniform, Bool.false_and]
    have hc : ¬ (uniformPathDecide [.laneLess 4] = true ∧ ([0, 1] : List Nat) ≠ []) := by
      intro hc
      rcases hc with ⟨hc1, _⟩
      rw [hd] at hc1
      simp only [Bool.false_eq_true] at hc1
    rw [barrierStep, if_neg hc]

def BarrierAussage : Prop :=
  BarrierNeverPartialAussage ∧ BarrierRefusalAussage ∧ BarrierSatisfiableAussage ∧
    BarrierLaneDependentAussage ∧ BarrierPflichtAussage

theorem barrier_aussage : BarrierAussage := by
  refine ⟨barrierNeverPartial, barrierRefusal, barrierSatisfiable, barrierLaneDependent, ?_⟩
  intro group state hw hinv
  have hne : group.lanes ≠ [] := hw.2.1
  by_cases hlt : state.arrived + 1 < group.lanes.length
  · refine ⟨.waiting { state with arrived := state.arrived + 1 }, ?_, ?_⟩
    · rw [barrierStep, if_pos ⟨rfl, hne⟩, if_pos hlt]
    · intro hEq
      cases hEq
  · refine ⟨.released ⟨0, state.generation + 1, state.events + 1⟩, ?_, ?_⟩
    · rw [barrierStep, if_pos ⟨rfl, hne⟩, if_neg hlt]
    · intro hEq
      cases hEq

end Gabbro.Core.Ast.LowLevel.Accel
