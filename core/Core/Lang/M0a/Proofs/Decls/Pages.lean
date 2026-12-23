module

public import Core.Lang.M0a.CheckBody

/-
  Words in whole pages.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- Whole pages for `x` bytes. -/
theorem round_up (x : Nat) : x ≤ (x + 4095) / 4096 * 4096 := by
  have h : x + 4095 < (x + 4095) / 4096 * 4096 + 4096 := Nat.lt_div_mul_add (Nat.succ_pos 4095)
  exact Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right (n := 4095) h)

theorem wholePages_eq (n : Nat) : wholePages n = ((8 * n + 4095) / 4096 * 4096 + 7) / 8 := by
  rw [wholePages, S.SysIO.mappedWords, show S.genericContract.io.pageBytes = 4096 from rfl,
    Nat.add_sub_assoc (Nat.succ_pos 4095)]

theorem wholePages_zero : wholePages 0 = 0 := rfl

theorem le_wholePages (n : Nat) : n ≤ wholePages n := by
  rw [wholePages_eq, Nat.le_div_iff_mul_le (Nat.succ_pos 7), Nat.mul_comm]
  exact Nat.le_trans (round_up _) (Nat.le_add_right _ _)

theorem wholePages_mono {n m : Nat} (h : n ≤ m) : wholePages n ≤ wholePages m := by
  rw [wholePages_eq, wholePages_eq]
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left 8 h) _))) _)

theorem pages_twice (q : Nat) : (q * 4096 + 4096 - 1) / 4096 = q :=
  Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (Nat.lt_of_lt_of_eq (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos)
    (Nat.succ_mul q 4096).symm)

/-- Whole pages are the pages of themselves. -/
theorem mapped_wholePages {io : S.SysIO} (h : io.pageBytes = 4096) (n : Nat) :
    io.mappedWords ((8 * n + 4095) / 4096 * 4096) = wholePages n := by
  rw [S.SysIO.mappedWords, h, wholePages_eq]
  generalize (8 * n + 4095) / 4096 = q
  rw [pages_twice]

/-- Words counted one by one are at most those of their pages. -/
theorem sum_wholePages {α : Type} (f : α → Nat) : ∀ l : List α, (l.map f).sum ≤ (l.map fun a => wholePages (f a)).sum
  | [] => Nat.le_refl 0
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (le_wholePages _) (sum_wholePages f l)

end Gabbro.Core.Lang.M0a
