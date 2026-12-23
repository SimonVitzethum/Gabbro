module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Perm.Subperm

/-
  Ranges of memory asked for one by one, given back in any order and never moved always find a place, in any order of
  requests: with pages of `P` units and at most `P * 2 ^ w` units live at a time, `(w + 2) * 2 ^ (w + 1) * P` units of
  address space suffice. Ranges of the same size up to a factor of two share an area of `2 ^ (w + 1) * P` units, cut
  into slots of one size, so a hole is as good as any other. The first area is never used: what else the program holds
  may lie there. The theorem is about lists of ranges only; page size, limit and top address are parameters.
-/

@[expose] public section

namespace Gabbro.Core.Memory

/-- The units of one area. -/
def areaOf (P w : Nat) : Nat := 2 ^ (w + 1) * P

/-- The range `c` lies in a slot of the area of its class `k`: it fills more than half the slot, or the slot is one
    page. -/
def InSlot (P w : Nat) (c : Nat × Nat) (k i : Nat) : Prop :=
  k ≤ w ∧ i < 2 ^ (w + 1 - k) ∧ c.1 = (k + 1) * areaOf P w + i * (2 ^ k * P) ∧ c.2 ≤ 2 ^ k * P ∧
    (k = 0 ∨ 2 ^ k * P < 2 * c.2)

/-- Every live range lies in a slot. -/
def Placed (P w : Nat) (rooms : List (Nat × Nat)) : Prop := ∀ c ∈ rooms, ∃ k i, InSlot P w c k i

theorem slots_area {P w k : Nat} (hk : k ≤ w) : 2 ^ (w + 1 - k) * (2 ^ k * P) = areaOf P w := by
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]; rfl

/-- A slot lies in its area. -/
theorem InSlot.area {P w k i : Nat} {c : Nat × Nat} (h : InSlot P w c k i) :
    (k + 1) * areaOf P w ≤ c.1 ∧ c.1 + 2 ^ k * P ≤ (k + 2) * areaOf P w := by
  obtain ⟨hk, hi, hc, -, -⟩ := h
  have h1 : (i + 1) * (2 ^ k * P) ≤ areaOf P w := slots_area (P := P) hk ▸ Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : (k + 2) * areaOf P w = (k + 1) * areaOf P w + areaOf P w := by rw [← Nat.succ_mul]
  exact ⟨by omega, by omega⟩

/-- Ranges in two slots are apart. -/
theorem InSlot.apart {P w k i k' i' : Nat} {c c' : Nat × Nat} (h : InSlot P w c k i) (h' : InSlot P w c' k' i')
    (hn : k ≠ k' ∨ i ≠ i') : c.1 + c.2 ≤ c'.1 ∨ c'.1 + c'.2 ≤ c.1 := by
  have hs := h.2.2.2.1
  have hs' := h'.2.2.2.1
  rcases Nat.lt_trichotomy k k' with hk | hk | hk
  · have := Nat.mul_le_mul_right (areaOf P w) (show k + 2 ≤ k' + 1 by omega)
    exact .inl (by have := h.area.2; have := h'.area.1; omega)
  · subst hk
    have h1 := h.2.2.1
    have h2 := h'.2.2.1
    rcases Nat.lt_or_gt_of_ne (hn.resolve_left fun h => h rfl) with hi | hi
    · have := Nat.mul_le_mul_right (2 ^ k * P) (show i + 1 ≤ i' from hi)
      rw [Nat.add_mul, Nat.one_mul] at this; exact .inl (by omega)
    · have := Nat.mul_le_mul_right (2 ^ k * P) (show i' + 1 ≤ i from hi)
      rw [Nat.add_mul, Nat.one_mul] at this; exact .inr (by omega)
  · have := Nat.mul_le_mul_right (areaOf P w) (show k' + 2 ≤ k + 1 by omega)
    exact .inr (by have := h'.area.2; have := h.area.1; omega)

/-- A list shorter than `n` leaves out a number below `n`. -/
theorem left_out {n : Nat} {l : List Nat} (h : l.length < n) : ∃ i, i < n ∧ i ∉ l := by
  by_contra hc
  have hs : List.range n ⊆ l := fun i hi => by
    by_contra hl; exact hc ⟨i, List.mem_range.mp hi, hl⟩
  have := (List.subperm_of_subset List.nodup_range hs).length_le
  rw [List.length_range] at this
  omega

/-- The class of a size. -/
theorem class_of {P w n : Nat} (hn : n ≤ 2 ^ w * P) :
    ∃ k, k ≤ w ∧ n ≤ 2 ^ k * P ∧ (k = 0 ∨ 2 ^ k * P < 2 * n) := by
  induction w with
  | zero => exact ⟨0, Nat.le_refl _, hn, .inl rfl⟩
  | succ w ih =>
    by_cases h : n ≤ 2 ^ w * P
    · obtain ⟨k, h1, h2⟩ := ih h; exact ⟨k, by omega, h2⟩
    · refine ⟨w + 1, Nat.le_refl _, hn, .inr ?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm 2 n]
      exact Nat.mul_lt_mul_of_pos_right (Nat.not_le.mp h) Nat.two_pos

theorem sum_filter_le (p : Nat × Nat → Bool) (l : List (Nat × Nat)) :
    ((l.filter p).map Prod.snd).sum ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons c l ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega

/-- Ranges of more than half of `s` units each take together more than half of `s` units per range. -/
theorem length_mul {s : Nat} {l : List (Nat × Nat)} (h : ∀ c ∈ l, s < 2 * c.2) :
    l.length * s ≤ 2 * (l.map Prod.snd).sum := by
  induction l with
  | nil => simp only [List.length_nil, Nat.zero_mul, Nat.zero_le]
  | cons c l ih =>
    have h1 := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    have h2 := h c List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    exact Nat.add_comm _ s ▸ Nat.add_le_add (Nat.le_of_lt h2) h1

/-- **Placement.** Live ranges lie in slots, a new one of `n` units keeps them within `2 ^ w` pages, and fewer than
    `2 ^ (w + 1)` ranges are live: then there is a place for the new one, at a page boundary, behind the first area,
    below `(w + 2)` areas, apart from every live range; and the ranges lie in slots again, so the next request finds
    one too, whatever is given back in between (`Placed.sub`). -/
theorem Placed.place {P w n : Nat} {rooms : List (Nat × Nat)} (hP : 0 < P) (h : Placed P w rooms)
    (hsum : (rooms.map Prod.snd).sum + n ≤ 2 ^ w * P) (hlen : rooms.length < 2 ^ (w + 1)) :
    ∃ b, b % P = 0 ∧ areaOf P w ≤ b ∧ b + n ≤ (w + 2) * areaOf P w ∧
      (∀ c ∈ rooms, b + n ≤ c.1 ∨ c.1 + c.2 ≤ b) ∧ Placed P w ((b, n) :: rooms) := by
  obtain ⟨k, hk, hn, hk'⟩ := class_of (P := P) (w := w) (n := n) (by omega)
  let mine : Nat × Nat → Bool := fun c => decide (c.1 < (k + 2) * areaOf P w ∧ (k + 1) * areaOf P w ≤ c.1)
  have hmine : ∀ c ∈ rooms.filter mine, k = 0 ∨ 2 ^ k * P < 2 * c.2 := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
    have hc3 := (decide_eq_true_iff (p := c.1 < (k + 2) * areaOf P w ∧ (k + 1) * areaOf P w ≤ c.1)).mp hc2
    obtain ⟨k', i', hs⟩ := h c hc1
    rcases Nat.lt_trichotomy k k' with hl | hl | hl
    · have := Nat.mul_le_mul_right (areaOf P w) (show k + 2 ≤ k' + 1 by omega)
      have := hs.area.1; omega
    · subst hl; exact hs.2.2.2.2
    · have := Nat.mul_le_mul_right (areaOf P w) (show k' + 2 ≤ k + 1 by omega)
      have := hs.area.2
      have : 0 < 2 ^ k' * P := Nat.mul_pos (Nat.two_pow_pos _) hP
      omega
  have hcount : (rooms.filter mine).length < 2 ^ (w + 1 - k) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
    · have hall : ∀ c ∈ rooms.filter mine, 2 ^ k * P < 2 * c.2 := fun c hc =>
        (hmine c hc).resolve_left (Nat.ne_of_gt h0)
      have hnew := hk'.resolve_left (Nat.ne_of_gt h0)
      have h1 := length_mul hall
      have h2 := sum_filter_le mine rooms
      have h3 := slots_area (P := P) hk
      have h4 : areaOf P w = 2 * (2 ^ w * P) := by
        rw [areaOf, Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mul_assoc]
      have hpos : 0 < n := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hnew)
      have h5 : (rooms.map Prod.snd).sum < 2 ^ w * P := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) hsum
      refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ k * P) (Nat.lt_of_le_of_lt h1 ?_)
      rw [h3, h4]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt h2 h5) Nat.two_pos
  obtain ⟨i, hi, hfree⟩ := left_out (l := (rooms.filter mine).map
    fun c => (c.1 - (k + 1) * areaOf P w) / (2 ^ k * P)) (n := 2 ^ (w + 1 - k)) (by rwa [List.length_map])
  have hnew : InSlot P w ((k + 1) * areaOf P w + i * (2 ^ k * P), n) k i := ⟨hk, hi, rfl, hn, hk'⟩
  have hz : ∀ x y z, (x * (y * P) + z * (2 ^ k * P)) % P = 0 := by
    intro x y z
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_mod_left]
  refine ⟨(k + 1) * areaOf P w + i * (2 ^ k * P), hz (k + 1) (2 ^ (w + 1)) i, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) hnew.area.1
  · have := hnew.area.2
    have := Nat.mul_le_mul_right (areaOf P w) (show k + 2 ≤ w + 2 by omega)
    exact Nat.le_trans (Nat.add_le_add_left hn _) (by omega)
  · intro c hc
    obtain ⟨k', i', hs⟩ := h c hc
    refine hnew.apart hs (Classical.or_iff_not_imp_left.mpr fun hkk hii => ?_)
    have hkk := Classical.not_not.mp hkk
    subst hkk hii
    have h0 : 0 < 2 ^ k * P := Nat.mul_pos (Nat.two_pow_pos _) hP
    refine hfree (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true ?_⟩, ?_⟩)
    · have := hs.area; exact ⟨by omega, this.1⟩
    · rw [hs.2.2.1, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ h0]
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨k, i, hnew⟩
    · exact h c hc

/-- **There is a place below any top `T`** that leaves room for the areas of the classes: the limit of live units,
    `2 ^ w * P`, may be the `2 * (w + 2)`-th part of the address range. -/
theorem Placed.place_below {P w n T : Nat} {rooms : List (Nat × Nat)} (hT : (w + 2) * areaOf P w ≤ T) (hP : 0 < P)
    (h : Placed P w rooms) (hsum : (rooms.map Prod.snd).sum + n ≤ 2 ^ w * P) (hlen : rooms.length < 2 ^ (w + 1)) :
    ∃ b, b % P = 0 ∧ areaOf P w ≤ b ∧ b + n ≤ T ∧
      (∀ c ∈ rooms, b + n ≤ c.1 ∨ c.1 + c.2 ≤ b) ∧ Placed P w ((b, n) :: rooms) := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := h.place hP hsum hlen
  exact ⟨b, h1, h2, Nat.le_trans h3 hT, h4, h5⟩

theorem Placed.nil {P w : Nat} : Placed P w [] := fun _ h => absurd h List.not_mem_nil

/-- Ranges given back leave the others in their slots. -/
theorem Placed.sub {P w : Nat} {l l' : List (Nat × Nat)} (h : Placed P w l) (hs : l' ⊆ l) : Placed P w l' :=
  fun c hc => h c (hs hc)

end Gabbro.Core.Memory
