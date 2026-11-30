/-
  File:      Core/Ast/Expression/Index/Slice.lean
  Subject:   The length-carrying slice operations of U2. `split_at`, `prefix` and `zip`
             return slices with static lengths; `chunks` and `windows` return length lists
             that stay inside the original bound. Every operation is decided: an unproven
             `k ≤ n` is refused before a slice is formed.
-/
module

public import Core.Ast.Expression.Index.Meaning
public import Mathlib.Data.Nat.Init

@[expose] public section

namespace Gabbro.Core.Ast.Index

/-- The static length of a slice is the type index, not a stored field. -/
def Slice.span {element : Type u} {length : Nat} (s : Slice element length) : Nat := length

/-- `split_at(k)` under the fact `k ≤ n`: the first slice has length `k`, the second `n - k`. -/
def splitAtSlice (s : Slice element n) (k : Nat) (le : k ≤ n) :
    Slice element k × Slice element (n - k) :=
  (⟨fun j => s.data ⟨j.val, Nat.lt_of_lt_of_le j.isLt le⟩⟩,
   ⟨fun j => s.data ⟨k + j.val, by omega⟩⟩)

theorem splitAtSlice_lengths (s : Slice element n) (k : Nat) (le : k ≤ n) :
    (splitAtSlice s k le).1.span = k ∧ (splitAtSlice s k le).2.span = n - k := by
  exact ⟨rfl, rfl⟩

/-- `prefix(k)` under the fact `k ≤ n` keeps the length `k`. -/
def prefixSlice (s : Slice element n) (k : Nat) (le : k ≤ n) : Slice element k :=
  ⟨fun j => s.data ⟨j.val, Nat.lt_of_lt_of_le j.isLt le⟩⟩

theorem prefixSlice_length (s : Slice element n) (k : Nat) (le : k ≤ n) :
    (prefixSlice s k le).span = k := rfl

/-- Meaning of `split_at(k)`: the first slice reads the first k elements, the second reads the
    rest, and their declared lengths are k and n−k. -/
def SplitAtMeaningAussage : Prop :=
  ∀ {element : Type} {n : Nat} (s : Slice element n) (k : Nat) (le : k ≤ n),
    (splitAtSlice s k le).1.span = k ∧ (splitAtSlice s k le).2.span = n - k ∧
      (∀ j : Fin k, (splitAtSlice s k le).1.data j = s.data ⟨j.val, Nat.lt_of_lt_of_le j.isLt le⟩) ∧
      (∀ j : Fin (n - k), (splitAtSlice s k le).2.data j = s.data ⟨k + j.val, by omega⟩)

theorem splitAt_meaning : SplitAtMeaningAussage := by
  intro element n s k le
  exact ⟨rfl, rfl, (fun _ => rfl), (fun _ => rfl)⟩

/-- Meaning of `prefix(k)`: length k and the first k elements of the source. -/
def PrefixMeaningAussage : Prop :=
  ∀ {element : Type} {n : Nat} (s : Slice element n) (k : Nat) (le : k ≤ n) (j : Fin k),
    (prefixSlice s k le).data j = s.data ⟨j.val, Nat.lt_of_lt_of_le j.isLt le⟩ ∧
      (prefixSlice s k le).span = k

theorem prefix_meaning : PrefixMeaningAussage := by
  intro element n s k le j
  exact ⟨rfl, rfl⟩

/-- `zip` keeps the common length: two slices of `[T; n]` zip to `[(T, U); n]`. -/
def zipSlice (s : Slice element n) (t : Slice other n) : Slice (element × other) n :=
  ⟨fun j => (s.data j, t.data j)⟩

theorem zipSlice_length (s : Slice element n) (t : Slice other n) :
    (zipSlice s t).span = n := rfl

/-- Meaning of `zip`: the pair at every position is the pair of the two source elements. -/
def ZipMeaningAussage : Prop :=
  ∀ {element other : Type} {n : Nat} (s : Slice element n) (t : Slice other n) (j : Fin n),
    (zipSlice s t).data j = (s.data j, t.data j) ∧ (zipSlice s t).span = n

theorem zip_meaning : ZipMeaningAussage := by
  intro element other n s t j
  exact ⟨rfl, rfl⟩

/-- `windows(k)` under `k ≤ n`: every window has length `k`, and there are `n - k + 1`. -/
def windowLengths (n k : Nat) : List Nat := List.replicate (n - k + 1) k

theorem windowLengths_bounded (n k : Nat) (bound : k ≤ n) :
    ∀ m ∈ windowLengths n k, m ≤ n := by
  intro m member
  simp only [windowLengths, List.mem_replicate] at member
  obtain ⟨_, rfl⟩ := member
  exact bound

def chunkSize (k remaining : Nat) : Nat := if k ≤ remaining then k else remaining

def chunkLengthsAux (k : Nat) (positive : 0 < k) : (remaining : Nat) → List Nat
  | 0 => []
  | r + 1 =>
    chunkSize k (r + 1) :: chunkLengthsAux k positive ((r + 1) - chunkSize k (r + 1))
termination_by remaining => remaining
decreasing_by
  unfold chunkSize
  by_cases here : k ≤ r + 1
  · simp only [if_pos here]
    omega
  · simp only [if_neg here]
    omega

/-- `chunks(k)` for a positive `k`: the last chunk may be shorter, no chunk exceeds `n`. -/
def chunkLengths (n k : Nat) (positive : 0 < k) : List Nat := chunkLengthsAux k positive n

theorem chunkLengthsAux_bounded (k : Nat) (positive : 0 < k) (remaining : Nat) :
    ∀ m ∈ chunkLengthsAux k positive remaining, m ≤ remaining := by
  induction remaining using Nat.strong_induction_on with
  | h r ih =>
      cases r with
      | zero =>
          intro m member
          simp only [chunkLengthsAux, List.not_mem_nil] at member
      | succ r' =>
          intro m member
          simp only [chunkLengthsAux, List.mem_cons] at member
          rcases member with rfl | member
          · unfold chunkSize
            by_cases here : k ≤ r' + 1
            · simp only [if_pos here]
              exact here
            · simp only [if_neg here]
              omega
          · have smaller : (r' + 1) - chunkSize k (r' + 1) < r' + 1 := by
              unfold chunkSize
              by_cases here : k ≤ r' + 1
              · simp only [if_pos here]
                omega
              · simp only [if_neg here]
                omega
            have hle := ih ((r' + 1) - chunkSize k (r' + 1)) smaller m member
            exact Nat.le_trans hle (Nat.le_of_lt smaller)

theorem chunkLengths_bounded (n k : Nat) (positive : 0 < k) :
    ∀ m ∈ chunkLengths n k positive, m ≤ n := by
  intro m member
  exact chunkLengthsAux_bounded k positive n m (by simpa only [chunkLengths] using member)

end Gabbro.Core.Ast.Index
