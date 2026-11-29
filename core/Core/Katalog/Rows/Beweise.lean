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

theorem timingRow_satisfiable : ∃ row : TimingRow, TimingRow.gut row ∧ row ≠ [] ∧
    TimingRow.partitions row ≠ [] ∧ TimingRow.flushes row ≠ [] := by
  refine ⟨beispielTimingRow, ?_, ?_, ?_, ?_⟩ <;> decide

theorem timingRow_nichtTrivial : ∃ row : TimingRow, ¬ TimingRow.gut row := by
  refine ⟨[⟨"l1-cache", .cache 1⟩, ⟨"l1-cache", .cache 1⟩], by decide⟩

/-- The empty row partitions nothing and flushes nothing. -/
theorem unprotected_by_default :
    ([] : TimingRow).partitions = [] ∧ ([] : TimingRow).flushes = [] ∧
    ∀ name : String, ¬ TimingStateHandledAussage [] name := by
  refine ⟨rfl, rfl, ?_⟩
  intro name handled
  rcases handled with ⟨s, membership, _, _⟩
  cases membership

/-- With no state handled, every name may change any duration. -/
theorem timingSemantics_leer (name : String) (before after : Nat) :
    TimingSemantics [] name before after := by
  intro handled
  rcases handled with ⟨s, membership, _, _⟩
  cases membership

end Gabbro.Core.Katalog
