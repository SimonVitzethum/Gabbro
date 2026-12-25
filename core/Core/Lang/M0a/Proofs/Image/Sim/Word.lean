module

public import Core.Trusted.Proofs.Ideal.MoveS.Moves
public import Core.Trusted.Proofs.Ideal.MoveS.Shadow
public import Core.Trusted.Proofs.Platform.StartOnS

/-
  The memory of machine S word by word: a store of a word, and a range set to zero.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Word `l` of the memory `m`: the eight bytes from `8 * l` on. -/
def wordOf (m : Bytes) (l : Nat) : Nat := read64 m (8 * l)

theorem wordOf_lt (m : Bytes) (l : Nat) : wordOf m l < 2 ^ 64 := read64_lt m _

/-- The memory after a store of the word `v` at word `l`. -/
def storeWord (m : Bytes) (l v : Nat) : Bytes := Pending.apply ⟨8 * l, bytesOf v⟩ m

theorem wordOf_store {m : Bytes} {l v : Nat} (hv : v < 2 ^ 64) : wordOf (storeWord m l v) l = v := by
  refine Goal.read64_digits (fun k hk => ?_) (Goal.word_in_bytes hv)
  have h1 : (bytesOf v).length = 8 := by rw [bytesOf, List.length_map, List.length_range]
  show (if 8 * l ≤ 8 * l + k ∧ 8 * l + k < 8 * l + (bytesOf v).length then
    ((bytesOf v).getD (8 * l + k - 8 * l) 0) % 256 else _) = _
  rw [h1, if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩, Nat.add_sub_cancel_left, bytesOf,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  exact Nat.mod_mod _ _

theorem bytesOf_word (v : Nat) : bytesOf (v % 2 ^ 64) = bytesOf v := by
  refine List.map_congr_left fun k hk => ?_
  have h1 : k < 8 := List.mem_range.mp hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h1
  have h2 : 2 ^ 64 = 256 ^ k * 256 ^ (d + 1) := by
    rw [← Nat.pow_add, ← Nat.add_assoc, ← hd]
    rfl
  rw [h2, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ ⟨256 ^ d, Nat.pow_succ'⟩

/-- A store of a number leaves its word in memory. -/
theorem wordOf_stored {m : Bytes} {l v : Nat} : wordOf (storeWord m l v) l = v % 2 ^ 64 := by
  rw [storeWord, ← bytesOf_word]
  exact wordOf_store (Nat.mod_lt _ (Nat.two_pow_pos 64))

/-- A byte lies in one word only. -/
theorem word_apart {x l l' : Nat} (h1 : 8 * l ≤ x) (h2 : x < 8 * l' + 8) (h : l' < l) : False :=
  Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_left 8 h : 8 * (l' + 1) ≤ 8 * l) h1) h2

theorem wordOf_other {m : Bytes} {l l' v : Nat} (h : l' ≠ l) : wordOf (storeWord m l v) l' = wordOf m l' := by
  refine read64_congr fun x h1 h2 => ?_
  have h3 : (bytesOf v).length = 8 := by rw [bytesOf, List.length_map, List.length_range]
  show (if 8 * l ≤ x ∧ x < 8 * l + (bytesOf v).length then _ else m x) = m x
  rw [h3, if_neg fun h4 => (Nat.lt_or_gt_of_ne h).elim (word_apart h4.1 h2) (word_apart h1 h4.2)]

/-- The memory with the bytes of `[a, a + n)` set to zero. -/
def zeroed (m : Bytes) (a n : Nat) : Bytes := fun x => if a ≤ x ∧ x < a + n then 0 else m x

theorem wordOf_zeroed {m : Bytes} {b n l : Nat} (h : b ≤ l ∧ l < b + n) : wordOf (zeroed m (8 * b) (8 * n)) l = 0 := by
  refine Goal.read64_digits (fun k hk => ?_) (Goal.word_in_bytes (Nat.two_pow_pos 64))
  rw [zeroed, if_pos (Goal.in_bytes hk h), Nat.zero_div]

/-- Memory that holds nothing. -/
theorem wordOf_empty {m : Bytes} {l : Nat} (hm : ∀ x, m x = 0) : wordOf m l = 0 := by
  have h : m = zeroed m (8 * l) (8 * 1) := funext fun x => by
    rw [zeroed]
    split
    · exact hm x
    · rfl
  rw [h]
  exact wordOf_zeroed ⟨Nat.le_refl l, Nat.lt_succ_self l⟩

theorem wordOf_apart {m : Bytes} {b n l : Nat} (h : l < b ∨ b + n ≤ l) :
    wordOf (zeroed m (8 * b) (8 * n)) l = wordOf m l := by
  refine read64_congr fun x h1 h2 => ?_
  rw [zeroed, if_neg fun h4 => ?_]
  rw [← Nat.mul_add] at h4
  rcases h with h | h
  · exact word_apart h4.1 h2 h
  · exact Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_left 8 h) h1) h4.2

/-- A store at the end of a buffer shows in the memory its thread reads. -/
theorem view_store (t : Thread) (m : Bytes) (p : Pending) :
    ({ t with buf := t.buf ++ [p] } : Thread).view m = p.apply (t.view m) := by
  rw [Thread.view, List.foldl_append]
  rfl

end Gabbro.Core.S
