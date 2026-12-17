module

@[expose] public section

namespace Gabbro.Core.Goal.M1

/-- Excluded offsets shifted down by one: with `n` neither zero, nor at an
    excluded offset, nor at a branch-landing offset, `n - 1` is at no excluded
    offset. Separate lemma so the main reachability proof stays within its
    heartbeat budget. -/
theorem pBig_ne_and_sub_one {n : Nat} (hn0 : n ≠ 0)
    (hnE :
      n ≠ 2 ∧ n ≠ 7 ∧ n ≠ 10 ∧ n ≠ 13 ∧ n ≠ 20 ∧ n ≠ 21 ∧ n ≠ 25 ∧ n ≠ 32 ∧
      n ≠ 41 ∧ n ≠ 50 ∧ n ≠ 55 ∧ n ≠ 63 ∧ n ≠ 72 ∧ n ≠ 81 ∧ n ≠ 89 ∧ n ≠ 97 ∧
      n ≠ 103 ∧ n ≠ 110 ∧ n ≠ 113 ∧ n ≠ 122 ∧ n ≠ 130)
    (hnT : ¬(n = 3 ∨ n = 8 ∨ n = 11 ∨ n = 14 ∨ n = 22 ∨ n = 26 ∨ n = 33 ∨
      n = 42 ∨ n = 51 ∨ n = 56 ∨ n = 64 ∨ n = 73 ∨ n = 82 ∨ n = 90 ∨ n = 98 ∨
      n = 104 ∨ n = 111 ∨ n = 114 ∨ n = 123 ∨ n = 131)) :
    ((n - 1) ≠ 2 ∧ (n - 1) ≠ 7 ∧ (n - 1) ≠ 10 ∧ (n - 1) ≠ 13 ∧ (n - 1) ≠ 20 ∧
      (n - 1) ≠ 21 ∧ (n - 1) ≠ 25 ∧ (n - 1) ≠ 32 ∧ (n - 1) ≠ 41 ∧ (n - 1) ≠ 50 ∧ (n - 1) ≠ 55 ∧
      (n - 1) ≠ 63 ∧ (n - 1) ≠ 72 ∧ (n - 1) ≠ 81 ∧ (n - 1) ≠ 89 ∧ (n - 1) ≠ 97 ∧
      (n - 1) ≠ 103 ∧ (n - 1) ≠ 110 ∧ (n - 1) ≠ 113 ∧ (n - 1) ≠ 122 ∧ (n - 1) ≠ 130) := by
  have key : ∀ k : Nat, n - 1 = k → n = k + 1 := by
    intro k hk
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    omega
  obtain ⟨e2, e7, e10, e13, e20, e21, e25, e32, e41, e50, e55, e63, e72, e81,
    e89, e97, e103, e110, e113, e122, e130⟩ := hnE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    first
      | exact e21 (key _ h)
      | (apply hnT
         repeat (first | exact Or.inl (key _ h) | exact key _ h |
           apply Or.inr))

/-- Excluded offsets shifted down by two at the branch-landing offsets (the
    two landing offsets whose shift lands on an excluded offset are ruled
    out separately). Separate lemma for the heartbeat budget. -/
theorem pBig_ne_and_sub_two {n : Nat}
    (hnT :
      n = 3 ∨ n = 8 ∨ n = 11 ∨ n = 14 ∨ n = 22 ∨ n = 26 ∨ n = 33 ∨
      n = 42 ∨ n = 51 ∨ n = 56 ∨ n = 64 ∨ n = 73 ∨ n = 82 ∨ n = 90 ∨ n = 98 ∨
      n = 104 ∨ n = 111 ∨ n = 114 ∨ n = 123 ∨ n = 131)
    (hn22 : n ≠ 22) (hn123 : n ≠ 123) :
    ((n - 2) ≠ 2 ∧ (n - 2) ≠ 7 ∧ (n - 2) ≠ 10 ∧ (n - 2) ≠ 13 ∧ (n - 2) ≠ 20 ∧
      (n - 2) ≠ 21 ∧ (n - 2) ≠ 25 ∧ (n - 2) ≠ 32 ∧ (n - 2) ≠ 41 ∧ (n - 2) ≠ 50 ∧ (n - 2) ≠ 55 ∧
      (n - 2) ≠ 63 ∧ (n - 2) ≠ 72 ∧ (n - 2) ≠ 81 ∧ (n - 2) ≠ 89 ∧ (n - 2) ≠ 97 ∧
      (n - 2) ≠ 103 ∧ (n - 2) ≠ 110 ∧ (n - 2) ≠ 113 ∧ (n - 2) ≠ 122 ∧ (n - 2) ≠ 130) := by
  rcases hnT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact (hn22 rfl).elim
      | exact (hn123 rfl).elim
      | decide

end Gabbro.Core.Goal.M1
