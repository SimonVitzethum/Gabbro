/-
  File:      Core/Ast/Index/Satisfiable.lean
  Subject:   One jointly satisfiable premise bundle per U2 form. Each witness is a small
             concrete collection, index or slice; the theorems are proved in Lean and do not
             run a checker or a compiler on a source text.
-/
module

public import Core.Ast.Index.Slice

@[expose] public section

namespace Gabbro.Core.Ast.Index

/-- A three-element collection and an index in the middle: the common instance for the
    form witnesses below. -/
def sampleCollection : Collection := ⟨Gabbro.Core.Ast.indexSomeName, 3⟩

def sampleIndex : Idx sampleCollection := ⟨1, by simp [sampleCollection]⟩

def sampleSlice : Slice Nat 3 := ⟨fun k => k.val⟩

def ForInSatisfiable : Prop :=
  ∃ (xs : Collection) (i : Idx xs), i.position < xs.length

theorem forIn_satisfiable : ForInSatisfiable :=
  ⟨sampleCollection, sampleIndex, sampleIndex.bound⟩

def ForEnumerateSatisfiable : Prop :=
  ∃ (xs : Collection) (pair : Idx xs × Nat), pair.1.position < xs.length

theorem forEnumerate_satisfiable : ForEnumerateSatisfiable :=
  ⟨sampleCollection, (sampleIndex, 7), sampleIndex.bound⟩

def IndicesSatisfiable : Prop :=
  ∃ (xs : Collection) (i : Idx xs), i ∈ indicesOf xs ∧ i.position < xs.length

theorem indices_satisfiable : IndicesSatisfiable := by
  refine ⟨sampleCollection, sampleIndex, ?_, sampleIndex.bound⟩
  simp only [indicesOf, List.mem_ofFn]
  exact ⟨⟨1, by simp [sampleCollection]⟩, rfl⟩

def PositionSatisfiable : Prop :=
  ∃ (xs : Collection) (found : Idx xs),
    found ∈ indicesOf xs ∧ found.position < xs.length

theorem position_satisfiable : PositionSatisfiable := by
  exact indices_satisfiable

def IndexElseSatisfiable : Prop :=
  ∃ (xs : Collection) (answer : OutsideAnswer) (otherwise : Outcome (Idx xs)),
    ∃ result : Outcome (Idx xs), result = indexElse xs answer otherwise

theorem indexElse_satisfiable : IndexElseSatisfiable := by
  refine ⟨sampleCollection, .inRange 1, .elseBranch, ?_⟩
  exact ⟨.proceed ⟨1, by simp [sampleCollection]⟩,
    indexElse_inRange sampleCollection 1 (by simp [sampleCollection]) .elseBranch⟩

def AccessSatisfiable : Prop :=
  ∃ (xs : Collection) (i : Idx xs), decideAccess xs i = .accepted

theorem access_satisfiable : AccessSatisfiable :=
  ⟨sampleCollection, sampleIndex, decideAccess_accepted sampleIndex (sameCollection_refl _)⟩

def SplitAtSatisfiable : Prop :=
  ∃ (xs : Collection) (s : Slice Nat xs.length) (k : Nat) (le : k ≤ xs.length),
    (splitAtSlice s k le).1.span = k ∧ (splitAtSlice s k le).2.span = xs.length - k

theorem splitAt_satisfiable : SplitAtSatisfiable := by
  refine ⟨sampleCollection, sampleSlice, 1, ?_, rfl, rfl⟩
  simp [sampleCollection]

def ChunksSatisfiable : Prop :=
  ∃ (n k : Nat) (positive : 0 < k) (m : Nat), m ∈ chunkLengths n k positive ∧ m ≤ n

theorem chunks_satisfiable : ChunksSatisfiable := by
  refine ⟨3, 2, by omega, 2, ?_, by omega⟩
  simp [chunkLengths, chunkLengthsAux]

def WindowsSatisfiable : Prop :=
  ∃ (n k : Nat) (bound : k ≤ n) (m : Nat), m ∈ windowLengths n k ∧ m ≤ n

theorem windows_satisfiable : WindowsSatisfiable := by
  refine ⟨3, 2, by omega, 2, ?_, by omega⟩
  simp [windowLengths]

def ZipSatisfiable : Prop :=
  ∃ (n : Nat) (s : Slice Nat n) (t : Slice Nat n), (zipSlice s t).span = n

theorem zip_satisfiable : ZipSatisfiable :=
  ⟨3, sampleSlice, sampleSlice, rfl⟩

def PrefixSatisfiable : Prop :=
  ∃ (n k : Nat) (le : k ≤ n) (s : Slice Nat n), (prefixSlice s k le).span = k

theorem prefix_satisfiable : PrefixSatisfiable :=
  ⟨3, 1, by omega, sampleSlice, rfl⟩

def ResizeSatisfiable : Prop :=
  ∃ (xs : Collection) (r : Resize) (i : Idx xs),
    (r.apply xs).length ≠ xs.length →
      decideAccess (r.apply xs) i = .refused (.useAfterResize xs (r.apply xs))

theorem resize_satisfiable : ResizeSatisfiable := by
  refine ⟨sampleCollection, .append 1, sampleIndex, ?_⟩
  exact idx_invalid_after_resize (.append 1) sampleIndex

end Gabbro.Core.Ast.Index
