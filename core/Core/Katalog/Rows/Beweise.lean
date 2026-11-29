module
public import Core.Katalog.Rows.Semantik

@[expose] public section

namespace Gabbro.Core.Katalog

/-- A concrete well-formed timing row: caches of two levels, TLB, branch predictor, prefetcher
    and interconnect, each named once, with a partition or a flush and a declared cost. -/
def beispielTimingRow : TimingRow :=
  [⟨"l1-cache", .cache 1, some .ways, true, 2⟩,
   ⟨"l2-cache", .cache 2, some .pageColors, false, 5⟩,
   ⟨"tlb", .tlb, some .pageColors, true, 3⟩,
   ⟨"branch-predictor", .branchPredictor, none, true, 4⟩,
   ⟨"prefetcher", .prefetcher, none, true, 1⟩,
   ⟨"interconnect", .interconnect, some .slices, false, 6⟩]

theorem timingRow_satisfiable : ∃ row : TimingRow, TimingRow.gut row ∧ row ≠ [] := by
  refine ⟨beispielTimingRow, ?_, ?_⟩
  · unfold TimingRow.gut
    simp only [beispielTimingRow]
    constructor
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.mem_nil_iff, String.reduceEq, false_or, or_false,
        not_false_eq_true, false_and, true_and, and_true]
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [String.reduceEq, not_false_eq_true]
  · simp only [beispielTimingRow, List.cons_ne_nil]

theorem timingRow_nichtTrivial : ∃ row : TimingRow, ¬ TimingRow.gut row := by
  refine ⟨[⟨"l1-cache", .cache 1, none, false, 0⟩, ⟨"l1-cache", .cache 1, none, false, 0⟩], ?_⟩
  unfold TimingRow.gut
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
    List.mem_cons, List.mem_nil_iff, String.reduceEq, true_or, or_false,
    not_true_eq_false, false_and, and_false, not_false_eq_true]

/-- The empty row partitions nothing and flushes nothing. -/
theorem unprotected_by_default :
    TimingRow.partitions ([] : TimingRow) = [] ∧ TimingRow.flushes ([] : TimingRow) = [] ∧
    ∀ name : String, ¬ TimingStateHandledAussage [] name := by
  refine ⟨rfl, rfl, ?_⟩
  intro name handled
  rcases handled with ⟨s, membership, _, _⟩
  cases membership

/-- With no state handled, every name may change any duration. -/
theorem timingSemantics_leer (name : String) (before after : Nat) :
    TimingSemantics [] name before after := by
  apply Or.inl
  intro handled
  rcases handled with ⟨s, membership, _, _⟩
  cases membership

end Gabbro.Core.Katalog
