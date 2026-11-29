module

public import Core.Ast.LowLevel.Accel.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Accel

/-- A lane-dependent condition makes the whole path non-uniform. -/
theorem uniformPathDecide_false_of_member : ∀ {path : List BranchCondition},
    (∃ condition ∈ path, condition.uniform = false) → uniformPathDecide path = false
  | [] => by
      intro h
      rcases h with ⟨condition, hmem, _⟩
      simp only [List.not_mem_nil] at hmem
  | condition :: rest => by
      intro h
      rcases h with ⟨c, hmem, hc⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp only [uniformPathDecide, hc, Bool.false_and]
      · have hrest : uniformPathDecide rest = false :=
          uniformPathDecide_false_of_member ⟨c, hmem, hc⟩
        cases hcond : condition.uniform with
        | false => simp only [uniformPathDecide, hcond, Bool.false_and]
        | true => simp only [uniformPathDecide, hcond, Bool.true_and, hrest]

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
  · simp only [barrierStep, hu, if_true] at hstep
    by_cases hlt : state.arrived + 1 < group.lanes.length
    · simp only [hlt, if_true] at hstep
      subst outcome
      simp only [BarrierNeverPartialAussage]
      exact ⟨hlt, rfl, rfl⟩
    · simp only [hlt, if_false] at hstep
      subst outcome
      simp only [BarrierNeverPartialAussage]
      refine ⟨rfl, rfl, rfl, ?_⟩
      omega
  · simp only [barrierStep, hu, if_false] at hstep
    subst outcome
    simp only [BarrierNeverPartialAussage]
    by_cases hp : uniformPathDecide path = true
    · intro hne
      exact hu ⟨hp, hne⟩
    · cases hb : uniformPathDecide path with
      | false => simp only [hb]
      | true => exact False.elim (hp rfl)

/-- A condition that reads the lane index sends the barrier to the refusal
    channel instead of letting it hang. -/
def BarrierRefusalAussage : Prop :=
  ∀ (group : GroupShape) (path : List BranchCondition) (state : BarrierState),
    (∃ condition ∈ path, condition.uniform = false) →
      barrierStep group path state = .refused

theorem barrierRefusal : BarrierRefusalAussage := by
  intro group path state h
  have hd : uniformPathDecide path = false := uniformPathDecide_false_of_member h
  simp only [barrierStep, hd, Bool.false_eq_true, false_and, if_false]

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
  · simp only [GroupShape.wellFormed, List.nodup_cons, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, and_self, List.cons_ne_nil, Nat.zero_lt_one]
  · simp only [barrierStep, uniformPathDecide, List.length_cons, List.length_nil,
      List.cons_ne_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, if_true, if_false]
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
  · simp only [GroupShape.wellFormed, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, and_self, List.cons_ne_nil, Nat.zero_lt_one]
  · simp only [barrierStep, uniformPathDecide, BranchCondition.uniform, Bool.false_and,
      Bool.false_eq_true, false_and, if_false]

def BarrierAussage : Prop :=
  BarrierNeverPartialAussage ∧ BarrierRefusalAussage ∧ BarrierSatisfiableAussage ∧
    BarrierLaneDependentAussage ∧ BarrierPflichtAussage

theorem barrier_aussage : BarrierAussage := by
  refine ⟨barrierNeverPartial, barrierRefusal, barrierSatisfiable, barrierLaneDependent, ?_⟩
  intro group state hw hinv
  have hne : group.lanes ≠ [] := hw.2.1
  by_cases hlt : state.arrived + 1 < group.lanes.length
  · refine ⟨.waiting { state with arrived := state.arrived + 1 }, ?_, ?_⟩
    · simp only [barrierStep, uniformPathDecide, hne, true_and, hlt, if_true]
    · simp only [reduceCtorEq, not_false_eq_true]
  · refine ⟨.released ⟨0, state.generation + 1, state.events + 1⟩, ?_, ?_⟩
    · simp only [barrierStep, uniformPathDecide, hne, true_and, hlt, if_false]
    · simp only [reduceCtorEq, not_false_eq_true]

end Gabbro.Core.Ast.LowLevel.Accel
