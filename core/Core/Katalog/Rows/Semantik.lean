module
public import Core.Katalog.Rows.Typen

@[expose] public section

namespace Gabbro.Core.Katalog

/-- A state name is handled in the row when the row declares it partitioned or flushed. -/
def TimingStateHandledAussage (row : TimingRow) (name : String) : Prop :=
  ∃ s ∈ row, s.name = name ∧ (s.partitionable.isSome = true ∨ s.flushable = true)

/-- The timing-semantics pre-stage (PERFECT-MODEL §2.1, B41): a shared state the row neither
    partitions nor flushes may change any duration; a handled state leaves it unchanged. The
    permission is a predicate over state names and a pair of durations, independent of any
    program, run or clock. -/
def TimingSemantics (row : TimingRow) (name : String) (before after : Nat) : Prop :=
  ¬ TimingStateHandledAussage row name ∨ before = after

end Gabbro.Core.Katalog
