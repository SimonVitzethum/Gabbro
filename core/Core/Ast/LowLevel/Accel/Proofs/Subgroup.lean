module

public import Core.Ast.LowLevel.Accel.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Accel

/-- Lane values read into a list agree whenever the two value functions agree
    on every lane of the list. -/
def LaneAgreementAussage : Prop :=
  ∀ (values values' : Nat → Nat) (lanes : List Nat),
    (∀ lane ∈ lanes, values lane = values' lane) →
      laneValues values lanes = laneValues values' lanes

theorem laneAgreement : LaneAgreementAussage := by
  intro values values' lanes h
  induction lanes with
  | nil => rfl
  | cons lane rest ih =>
      have hhead : values lane = values' lane :=
        h lane (by simp only [List.mem_cons, eq_self, true_or])
      have htail : ∀ l ∈ rest, values l = values' l := by
        intro l hl
        exact h l (by simp only [List.mem_cons, hl, or_true])
      simp only [laneValues, hhead, ih htail]

def ValueAtLaneMemAussage : Prop :=
  ∀ (lanes : List Nat) (values : Nat → Nat) (source : Nat),
    source ∈ lanes → ∃ result, valueAtLane lanes values source = some result

theorem valueAtLaneMem : ValueAtLaneMemAussage := by
  intro lanes values source hmem
  induction lanes with
  | nil => simp only [List.not_mem_nil] at hmem
  | cons lane rest ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · refine ⟨values lane, ?_⟩
        simp only [valueAtLane, if_true]
      · rcases ih hmem with ⟨result, hresult⟩
        by_cases heq : lane = source
        · subst source
          simp only [List.mem_cons] at hmem
          exact ⟨values lane, by simp only [valueAtLane, if_true]⟩
        · refine ⟨result, ?_⟩
          simp only [valueAtLane, if_neg heq, hresult]

def ValueAtLaneCongrAussage : Prop :=
  ∀ (lanes : List Nat) (values values' : Nat → Nat) (source : Nat),
    (∀ lane ∈ lanes, values lane = values' lane) →
      valueAtLane lanes values source = valueAtLane lanes values' source

theorem valueAtLaneCongr : ValueAtLaneCongrAussage := by
  intro lanes values values' source h
  induction lanes with
  | nil => rfl
  | cons lane rest ih =>
      have hhead : values lane = values' lane :=
        h lane (by simp only [List.mem_cons, eq_self, true_or])
      have htail : ∀ l ∈ rest, values l = values' l := by
        intro l hl
        exact h l (by simp only [List.mem_cons, hl, or_true])
      by_cases heq : lane = source
      · subst source
        simp only [valueAtLane, if_true, hhead]
      · simp only [valueAtLane, if_neg heq, ih htail]

/-- Every subgroup result is a pure function of the lane values: two value
    functions that agree on the subgroup give the same shuffle, reduction and
    ballot. -/
def SubgroupPureAussage : Prop :=
  ∀ (values values' : Nat → Nat) (lanes : List Nat) (source : Nat) (predicate : Nat → Bool),
    (∀ lane ∈ lanes, values lane = values' lane) →
      subgroupShuffleResult values lanes source = subgroupShuffleResult values' lanes source ∧
      subgroupReduceAddResult values lanes = subgroupReduceAddResult values' lanes ∧
      subgroupBallotResult predicate values lanes = subgroupBallotResult predicate values' lanes

theorem subgroupPure : SubgroupPureAussage := by
  intro values values' lanes source predicate h
  have hlv : laneValues values lanes = laneValues values' lanes := laneAgreement values values' lanes h
  have hmap : lanes.map (fun lane => predicate (values lane)) =
      lanes.map (fun lane => predicate (values' lane)) := by
    apply List.map_congr_left
    intro lane hlane
    rw [h lane hlane]
  simp only [subgroupShuffleResult, subgroupReduceAddResult, subgroupBallotResult,
    valueAtLaneCongr lanes values values' source h, hlv, hmap]

/-- Uniform participation gives a value; the three operations share the same
    decision rule as the barrier. -/
def SubgroupMeaningAussage : Prop :=
  ∀ (group : GroupShape) (path : List BranchCondition) (values : Nat → Nat)
    (source : Nat) (predicate : Nat → Bool),
    GroupShape.wellFormed group → uniformPathDecide path = true → source ∈ group.lanes →
      subgroupShuffle group path values source =
        .value (subgroupShuffleResult values group.lanes source) ∧
      subgroupReduceAdd group path values = .value (subgroupReduceAddResult values group.lanes) ∧
      subgroupBallot group path predicate values =
        .value (subgroupBallotResult predicate values group.lanes)

theorem subgroupMeaning : SubgroupMeaningAussage := by
  intro group path values source predicate hw hu hsrc
  have hne : group.lanes ≠ [] := hw.2.1
  rcases valueAtLaneMem group.lanes values source hsrc with ⟨result, hresult⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [subgroupShuffle, hu, hne, true_and, subgroupShuffleResult, hresult]
  · simp only [subgroupReduceAdd, hu, hne, true_and]
  · simp only [subgroupBallot, hu, hne, true_and]

def SubgroupRefusalAussage : Prop :=
  ∀ (group : GroupShape) (path : List BranchCondition) (values : Nat → Nat)
    (source : Nat) (predicate : Nat → Bool),
    (∃ condition ∈ path, condition.uniform = false) →
      subgroupShuffle group path values source = .refused ∧
      subgroupReduceAdd group path values = .refused ∧
      subgroupBallot group path predicate values = .refused

theorem subgroupRefusal : SubgroupRefusalAussage := by
  intro group path values source predicate h
  have hd : uniformPathDecide path = false := uniformPathDecide_false_of_member h
  refine ⟨?_, ?_, ?_⟩
  · simp only [subgroupShuffle, hd, Bool.false_eq_true, false_and, if_false]
  · simp only [subgroupReduceAdd, hd, Bool.false_eq_true, false_and, if_false]
  · simp only [subgroupBallot, hd, Bool.false_eq_true, false_and, if_false]

/-- A concrete subgroup: shuffle, reduce and ballot all return values with
    uniform participation. No compiler run is involved. -/
def SubgroupSatisfiableAussage : Prop :=
  ∃ (group : GroupShape) (path : List BranchCondition) (values : Nat → Nat)
    (source : Nat) (predicate : Nat → Bool),
    GroupShape.wellFormed group ∧ UniformPath path ∧ source ∈ group.lanes ∧
      subgroupShuffle group path values source = .value 12 ∧
      subgroupReduceAdd group path values = .value 33 ∧
      subgroupBallot group path predicate values = .value 6

theorem subgroupSatisfiable : SubgroupSatisfiableAussage := by
  refine ⟨⟨[0, 1, 2], 1⟩, [], (fun lane => lane + 10), 2,
    (fun lane => lane > 10), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [GroupShape.wellFormed, List.nodup_cons, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, and_self, List.cons_ne_nil, Nat.zero_lt_one]
  · simp only [UniformPath, True.intro]
  · simp only [List.mem_cons, List.mem_singleton, eq_self, or_true]
  · simp only [subgroupShuffle, uniformPathDecide, subgroupShuffleResult, valueAtLane,
      List.cons_ne_nil, Nat.reduceEqDiff, if_false, if_true, Nat.reduceAdd]
  · simp only [subgroupReduceAdd, uniformPathDecide, subgroupReduceAddResult, laneValues,
      sumValues, List.cons_ne_nil, Nat.reduceAdd, if_true]
  · simp only [subgroupBallot, uniformPathDecide, subgroupBallotResult, List.map_cons,
      List.map_nil, List.cons_ne_nil, Nat.reduceLT, if_true, if_false,
      Nat.reduceAdd, Nat.reduceMul]

def SubgroupAussage : Prop :=
  LaneAgreementAussage ∧ ValueAtLaneMemAussage ∧ ValueAtLaneCongrAussage ∧
    SubgroupPureAussage ∧ SubgroupMeaningAussage ∧ SubgroupRefusalAussage ∧
    SubgroupSatisfiableAussage ∧ SubgroupPflichtAussage

theorem subgroup_aussage : SubgroupAussage := by
  refine ⟨laneAgreement, valueAtLaneMem, valueAtLaneCongr, subgroupPure, subgroupMeaning,
    subgroupRefusal, subgroupSatisfiable, ?_⟩
  intro group path values source hw hu hsrc
  refine ⟨subgroupShuffleResult values group.lanes source, ?_, ?_, ?_⟩
  · have hne : group.lanes ≠ [] := hw.2.1
    rcases valueAtLaneMem group.lanes values source hsrc with ⟨result, hresult⟩
    simp only [subgroupShuffle, hu, hne, true_and, subgroupShuffleResult, hresult]
  · have hne : group.lanes ≠ [] := hw.2.1
    simp only [subgroupReduceAdd, hu, hne, true_and]
  · have hne : group.lanes ≠ [] := hw.2.1
    simp only [subgroupBallot, hu, hne, true_and]

end Gabbro.Core.Ast.LowLevel.Accel
