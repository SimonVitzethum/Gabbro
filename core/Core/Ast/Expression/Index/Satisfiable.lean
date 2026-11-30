/-
  File:      Core/Ast/Expression/Index/Satisfiable.lean
  Subject:   One jointly satisfiable premise bundle per U2 form. Each witness is a small
             concrete collection, index or slice; the theorems are proved in Lean and do not
             run a checker or a compiler on a source text.
-/
module

public import Core.Ast.Expression.Index.Slice

@[expose] public section

namespace Gabbro.Core.Ast.Index

/-- A three-element collection and an index in the middle: the common instance for the
    form witnesses below. -/
def sampleCollection : Collection := ⟨Gabbro.Core.Ast.indexSomeName, 3⟩

def sampleIndex : Idx sampleCollection := ⟨1, by change 1 < 3; omega⟩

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
  exact ⟨⟨1, by change 1 < 3; omega⟩, rfl⟩

/-- An instance of the first-position generator: an accepting predicate and the first index it
    accepts, not the whole list of in-bounds indices. -/
def PositionSatisfiable : Prop :=
  ∃ (xs : Collection) (accepts : Nat → Bool) (found : Idx xs),
    firstPosition xs accepts = some found ∧ accepts found.position = true

theorem position_satisfiable : PositionSatisfiable := by
  let xs : Collection := ⟨sampleCollection.name, 1⟩
  refine ⟨xs, (fun _ => true), ⟨0, by change 0 < 1; omega⟩, ?_, rfl⟩
  rfl

/-- The index-else premise bundle holds at a non-degenerate instance: a collection longer than one
    with an in-bounds position proceeds with a typed index, while the outside answer actually takes
    the written else channel. Both outcomes are exercised, not merely equated to themselves. -/
def IndexElseSatisfiable : Prop :=
  ∃ (xs : Collection) (position : Nat) (bound : position < xs.length),
    indexElse xs (.inRange position) .elseBranch = .proceed ⟨position, bound⟩ ∧
    indexElse xs .outside .elseBranch = .elseBranch ∧
    1 < xs.length

theorem indexElse_satisfiable : IndexElseSatisfiable := by
  let bound : 1 < sampleCollection.length := by change 1 < 3; omega
  refine ⟨sampleCollection, 1, bound, ?_, rfl, ?_⟩
  · exact indexElse_inRange sampleCollection 1 bound .elseBranch
  · change 1 < 3
    omega

def AccessSatisfiable : Prop :=
  ∃ (xs : Collection) (i : Idx xs), decideAccess xs i = .accepted

theorem access_satisfiable : AccessSatisfiable :=
  ⟨sampleCollection, sampleIndex, decideAccess_accepted sampleIndex (sameCollection_refl _)⟩

def SplitAtSatisfiable : Prop :=
  ∃ (xs : Collection) (s : Slice Nat xs.length) (k : Nat) (le : k ≤ xs.length),
    (splitAtSlice s k le).1.span = k ∧ (splitAtSlice s k le).2.span = xs.length - k

theorem splitAt_satisfiable : SplitAtSatisfiable := by
  refine ⟨sampleCollection, sampleSlice, 1, ?_, rfl, rfl⟩
  change 1 ≤ 3
  omega

def ChunksSatisfiable : Prop :=
  ∃ (n k : Nat) (positive : 0 < k) (m : Nat), m ∈ chunkLengths n k positive ∧ m ≤ n

theorem chunks_satisfiable : ChunksSatisfiable := by
  refine ⟨3, 2, by omega, 2, ?_, by omega⟩
  simp only [chunkLengths, chunkLengthsAux]
  unfold chunkSize
  have h : 2 ≤ 2 + 1 := by omega
  simp only [if_pos h, List.mem_cons, eq_self, true_or]

def WindowsSatisfiable : Prop :=
  ∃ (n k : Nat) (bound : k ≤ n) (m : Nat), m ∈ windowLengths n k ∧ m ≤ n

theorem windows_satisfiable : WindowsSatisfiable := by
  refine ⟨3, 2, by omega, 2, ?_, by omega⟩
  simp only [windowLengths, List.mem_replicate]
  constructor
  · omega
  · trivial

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
