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
      · refine ⟨values source, ?_⟩
        simp only [valueAtLane, if_true]
      · rcases ih hmem with ⟨result, hresult⟩
        by_cases heq : lane = source
        · subst source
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
    valueAtLaneCongr lanes values values' source h, hlv, hmap, and_self, true_and, and_true]

/-- Uniform participation gives a value; the three operations share the same
    decision rule as the barrier. -/
def SubgroupMeaningAussage : Prop :=
  ∀ (group : GroupShape) (path : List BranchCondition) (values : Nat → Nat)
    (source : Nat) (predicate : Nat → Bool),
    GroupShape.wellFormed group → uniformPathDecide path = true → source ∈ group.lanes →
      ∃ result,
        subgroupShuffle group path values source = .value result ∧
        subgroupReduceAdd group path values = .value (subgroupReduceAddResult values group.lanes) ∧
        subgroupBallot group path predicate values =
          .value (subgroupBallotResult predicate values group.lanes)

theorem subgroupMeaning : SubgroupMeaningAussage := by
  intro group path values source predicate hw hu hsrc
  have hne : group.lanes ≠ [] := hw.2.1
  rcases valueAtLaneMem group.lanes values source hsrc with ⟨result, hresult⟩
  refine ⟨result, ?_, ?_, ?_⟩
  · rw [subgroupShuffle, if_pos ⟨hu, hne⟩]
    simp only [subgroupShuffleResult, hresult]
  · rw [subgroupReduceAdd, if_pos ⟨hu, hne⟩]
  · rw [subgroupBallot, if_pos ⟨hu, hne⟩]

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
  have hc : ¬ (uniformPathDecide path = true ∧ group.lanes ≠ []) := by
    intro hc
    rcases hc with ⟨hc1, _⟩
    rw [hd] at hc1
    simp only [Bool.false_eq_true] at hc1
  refine ⟨?_, ?_, ?_⟩
  · rw [subgroupShuffle, if_neg hc]
  · rw [subgroupReduceAdd, if_neg hc]
  · rw [subgroupBallot, if_neg hc]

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
    (fun lane => if 10 < lane then true else false), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, Nat.reduceEqDiff, or_false, not_false_eq_true, true_and, and_true]
    · intro h
      cases h
    · simp only [Nat.zero_lt_one]
  · simp only [UniformPath]
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, Nat.reduceEqDiff,
      or_false, eq_self, or_true]
  · rw [subgroupShuffle, if_pos]
    · simp only [subgroupShuffleResult, valueAtLane, Nat.reduceEqDiff, if_false, if_true,
        Nat.reduceAdd]
    · constructor
      · rfl
      · intro h
        cases h
  · rw [subgroupReduceAdd, if_pos]
    · simp only [subgroupReduceAddResult, laneValues, sumValues, Nat.reduceAdd]
    · constructor
      · rfl
      · intro h
        cases h
  · rw [subgroupBallot, if_pos]
    · simp only [subgroupBallotResult, List.map_cons, List.map_nil, ballotFrom,
        Nat.reduceLT, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd, Nat.reduceMul]
    · constructor
      · rfl
      · intro h
        cases h

def SubgroupAussage : Prop :=
  LaneAgreementAussage ∧ ValueAtLaneMemAussage ∧ ValueAtLaneCongrAussage ∧
    SubgroupPureAussage ∧ SubgroupMeaningAussage ∧ SubgroupRefusalAussage ∧
    SubgroupSatisfiableAussage ∧ SubgroupPflichtAussage

theorem subgroup_aussage : SubgroupAussage := by
  refine ⟨laneAgreement, valueAtLaneMem, valueAtLaneCongr, subgroupPure, subgroupMeaning,
    subgroupRefusal, subgroupSatisfiable, ?_⟩
  intro group path values source hw hu hsrc
  have hne : group.lanes ≠ [] := hw.2.1
  rcases valueAtLaneMem group.lanes values source hsrc with ⟨result, hresult⟩
  refine ⟨result, ?_, ?_, ?_⟩
  · rw [subgroupShuffle, if_pos ⟨hu, hne⟩]
    simp only [subgroupShuffleResult, hresult]
  · rw [subgroupReduceAdd, if_pos ⟨hu, hne⟩]
  · rw [subgroupBallot, if_pos ⟨hu, hne⟩]

end Gabbro.Core.Ast.LowLevel.Accel
