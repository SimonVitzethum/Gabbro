module

public import Core.Trusted.Instr

/- Reading and writing some bytes of a word: `keep` leaves the bytes in place and the rest zero, `get` is the number
    they
   hold, `set` replaces them and leaves the rest. -/

@[expose] public section

namespace Gabbro.Core.Ref.Bytes

theorem get_whole (v : Nat) : ({} : Bytes).get v = v := if_pos rfl

theorem keep_whole (v : Nat) : ({} : Bytes).keep v = v := if_pos rfl

theorem set_whole (old v : Nat) : ({} : Bytes).set old v = v := if_pos rfl

theorem ok_whole : ({} : Bytes).Ok := ⟨Or.inr (Or.inr (Or.inr rfl)), rfl, Nat.le_refl 8⟩

theorem meets_whole : ({} : Bytes).meets {} = true := rfl

theorem meets_iff {p q : Bytes} : p.meets q = true ↔
    p.off < q.off + q.len ∧ q.off < p.off + p.len ∨ 8 < p.off + p.len ∨ 8 < q.off + q.len := by
  unfold meets
  exact decide_eq_true_iff

theorem meets_comm (p q : Bytes) : p.meets q = q.meets p := by
  unfold meets
  exact decide_eq_decide.mpr (or_congr And.comm Or.comm)

theorem Ok.len_pos {p : Bytes} (h : p.Ok) : 0 < p.len := by
  rcases h.1 with h | h | h | h <;> omega

theorem Ok.meets_self {p : Bytes} (h : p.Ok) : p.meets p = true := by
  have := h.len_pos
  exact meets_iff.mpr (.inl ⟨by omega, by omega⟩)

theorem Ok.whole_meets {p : Bytes} (h : p.Ok) : ({} : Bytes).meets p = true := by
  have h1 := h.len_pos
  have h2 := h.2.2
  refine meets_iff.mpr (.inl ⟨?_, ?_⟩)
  · show 0 < _
    omega
  · show _ < 0 + 8
    omega

theorem Ok.meets_whole {p : Bytes} (h : p.Ok) : p.meets {} = true := (meets_comm p {}).trans h.whole_meets

/-- A word is the bytes above a part, the part and the bytes below it. -/
theorem split (p : Bytes) (v : Nat) :
    v = v / 2 ^ (8 * p.off) / 2 ^ (8 * p.len) * (2 ^ (8 * p.len) * 2 ^ (8 * p.off)) +
      v / 2 ^ (8 * p.off) % 2 ^ (8 * p.len) * 2 ^ (8 * p.off) + v % 2 ^ (8 * p.off) := by
  have h1 := Nat.div_add_mod' v (2 ^ (8 * p.off))
  have h2 := Nat.div_add_mod' (v / 2 ^ (8 * p.off)) (2 ^ (8 * p.len))
  have h3 := congrArg (· * 2 ^ (8 * p.off)) h2
  simp only [Nat.add_mul, Nat.mul_assoc] at h3
  omega

/-- The part of a word put together from what lies above it, the part and what lies below. -/
theorem part_eq {S B hi f lo : Nat} (hS : 0 < S) (hlo : lo < S) (hf : f < B) :
    (hi * (B * S) + f * S + lo) / S % B = f := by
  have h : hi * (B * S) + f * S + lo = lo + S * (f + B * hi) := by
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [h, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hf]

theorem set_eq {p : Bytes} (hp : p ≠ {}) (old v : Nat) :
    p.set old v = old / 2 ^ (8 * p.off) / 2 ^ (8 * p.len) * (2 ^ (8 * p.len) * 2 ^ (8 * p.off)) +
      v % 2 ^ (8 * p.len) * 2 ^ (8 * p.off) + old % 2 ^ (8 * p.off) := by
  unfold set keep get
  rw [if_neg hp, if_neg hp, if_neg hp]
  have := p.split old
  omega

/-- A written part reads back what was written, cut to its bytes. -/
theorem get_set {p : Bytes} (hp : p ≠ {}) (old v : Nat) : p.get (p.set old v) = v % 2 ^ (8 * p.len) := by
  rw [set_eq hp]
  unfold get
  rw [if_neg hp]
  exact part_eq (Nat.two_pow_pos _) (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- Writing back what the part held before gives the word before: a write of a part changes nothing else. -/
theorem set_set_get (p : Bytes) (old v : Nat) : p.set (p.set old v) (p.get old) = old := by
  by_cases hp : p = {}
  · subst hp
    rw [set_whole, get_whole]
  · have h1 : p.keep (p.set old v) = v % 2 ^ (8 * p.len) * 2 ^ (8 * p.off) := by
      rw [keep, if_neg hp, get_set hp]
    have h2 := set_eq hp old v
    have h3 := p.split old
    have h4 : p.set (p.set old v) (p.get old) = p.set old v - p.keep (p.set old v) +
        p.get old % 2 ^ (8 * p.len) * 2 ^ (8 * p.off) := by
      rw [set, if_neg hp]
    rw [h4, h1, h2]
    have h5 : p.get old % 2 ^ (8 * p.len) = old / 2 ^ (8 * p.off) % 2 ^ (8 * p.len) := by
      rw [get, if_neg hp, Nat.mod_mod]
    rw [h5]
    omega

theorem keep_eq_get {p : Bytes} {v w : Nat} (h : p.keep v = p.keep w) : p.get v = p.get w := by
  by_cases hp : p = {}
  · subst hp
    rw [get_whole, get_whole]
    rwa [keep_whole, keep_whole] at h
  · unfold keep at h
    rw [if_neg hp, if_neg hp] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h

theorem get_eq_keep {p : Bytes} {v w : Nat} (h : p.get v = p.get w) : p.keep v = p.keep w := by
  by_cases hp : p = {}
  · subst hp
    rw [keep_whole, keep_whole]
    rwa [get_whole, get_whole] at h
  · unfold keep
    rw [if_neg hp, if_neg hp, h]

theorem get_le (p : Bytes) (v : Nat) : p.get v ≤ v := by
  unfold get
  split
  · exact Nat.le_refl v
  · exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)

theorem keep_le (p : Bytes) (v : Nat) : p.keep v ≤ v := by
  by_cases hp : p = {}
  · subst hp
    rw [keep_whole]
    exact Nat.le_refl v
  · unfold keep get
    rw [if_neg hp, if_neg hp]
    have := p.split v
    omega

theorem keep_zero (p : Bytes) : p.keep 0 = 0 := Nat.le_zero.mp (p.keep_le 0)

/-- Writing bytes that lie in the word leaves a word. -/
theorem set_lt {p : Bytes} {old v : Nat} (hp : p.off + p.len ≤ 8) (ho : old < 2 ^ 64) (hv : v < 2 ^ 64) :
    p.set old v < 2 ^ 64 := by
  by_cases h : p = {}
  · subst h
    rw [set_whole]
    exact hv
  · rw [set_eq h]
    generalize hS : 2 ^ (8 * p.off) = S
    generalize hB : 2 ^ (8 * p.len) = B
    have hSB : B * S * 2 ^ (64 - 8 * (p.off + p.len)) = 2 ^ 64 := by
      rw [← hS, ← hB, ← Nat.pow_add, ← Nat.pow_add]
      rw [← Nat.mul_add, Nat.add_comm p.len, Nat.add_sub_of_le (Nat.mul_le_mul_left 8 hp)]
    have hBpos : 0 < B * S := by
      rw [← hS, ← hB]
      exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have h1 : old / S / B < 2 ^ (64 - 8 * (p.off + p.len)) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm S B, Nat.div_lt_iff_lt_mul hBpos, Nat.mul_comm, hSB]
      exact ho
    have h2 : v % B * S + old % S < B * S := by
      have h3 : v % B + 1 ≤ B := Nat.mod_lt _ (by rw [← hB]; exact Nat.two_pow_pos _)
      have h4 := Nat.mul_le_mul_right S h3
      have h5 : old % S < S := Nat.mod_lt _ (by rw [← hS]; exact Nat.two_pow_pos _)
      rw [Nat.add_mul, Nat.one_mul] at h4
      omega
    have h6 := Nat.mul_le_mul_right (B * S) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ _) (B * S), hSB] at h6
    omega

/-- Writing some bytes keeps those of a part it does not meet. -/
theorem keep_set_apart {p q : Bytes} (hq : q.Ok) (h : q.meets p = false) (old v : Nat) :
    p.keep (q.set old v) = p.keep old := by
  have hp0 : p ≠ {} := fun h1 => by rw [h1, hq.meets_whole] at h; cases h
  have hn : ¬ (q.off < p.off + p.len ∧ p.off < q.off + q.len ∨ 8 < q.off + q.len ∨ 8 < p.off + p.len) :=
    fun h1 => by rw [meets_iff.mpr h1] at h; cases h
  refine get_eq_keep ?_
  unfold get
  rcases Nat.eq_zero_or_pos p.len with hl | hl
  · rw [if_neg hp0, if_neg hp0, hl, Nat.mod_one, Nat.mod_one]
  have hq0 : q ≠ {} := fun h1 => by
    subst h1
    refine hn (.inl ⟨by show 0 < _; omega, ?_⟩)
    have := fun h2 => hn (.inr (.inr h2))
    show p.off < 0 + 8
    omega
  rw [if_neg hp0, if_neg hp0, set_eq hq0]
  generalize hS : 2 ^ (8 * q.off) = S
  generalize hB : 2 ^ (8 * q.len) = B
  have hSp : 0 < S := hS ▸ Nat.two_pow_pos _
  have hBp : 0 < B := hB ▸ Nat.two_pow_pos _
  rcases Nat.lt_or_ge q.off (p.off + p.len) with h1 | h1
  · have h2 : q.off + q.len ≤ p.off := Nat.le_of_not_lt fun h3 => hn (.inl ⟨h1, h3⟩)
    have h3 : 2 ^ (8 * p.off) = B * S * 2 ^ (8 * p.off - 8 * (q.off + q.len)) := by
      rw [← hS, ← hB, ← Nat.pow_add, ← Nat.pow_add, ← Nat.mul_add, Nat.add_comm q.len,
        Nat.add_sub_of_le (Nat.mul_le_mul_left 8 h2)]
    have h4 : v % B * S + old % S < B * S := by
      have h5 := Nat.mul_le_mul_right S (Nat.succ_le_of_lt (Nat.mod_lt v hBp))
      have h6 := Nat.mod_lt old hSp
      rw [Nat.succ_mul] at h5
      omega
    have h5 : (old / S / B * (B * S) + v % B * S + old % S) / (B * S) = old / (B * S) := by
      rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hBp hSp), Nat.div_eq_of_lt h4,
        Nat.zero_add, Nat.div_div_eq_div_mul, Nat.mul_comm S B]
    rw [h3, ← Nat.div_div_eq_div_mul, h5, Nat.div_div_eq_div_mul]
  · have h3 : 2 ^ (8 * p.off) * 2 ^ (8 * p.len) ∣ S := by
      rw [← hS, ← Nat.pow_add, ← Nat.mul_add]
      exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left 8 h1)
    have h4 : (old / S / B * (B * S) + v % B * S + old % S) % S = old % S := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ h3, h4,
      Nat.mod_mod_of_dvd _ h3]

end Gabbro.Core.Ref.Bytes

namespace Gabbro.Core.Ref

/-- A position that rests on registers without a label has none. -/
theorem Width.label_zero {w : Width} {lab : Reg → Nat} {off : Reg} (h : ∀ r ∈ w.regs off, lab r = 0) :
    w.label lab off = 0 := by
  rcases w with ⟨n, _ | ⟨r, k⟩⟩
  · exact h off List.mem_cons_self
  · show joinLabel (lab off) (lab r) = 0
    rw [h off List.mem_cons_self, h r (List.mem_cons_of_mem _ List.mem_cons_self)]
    rfl

/-- The bytes an access covers rest on the registers of its position. -/
theorem Width.bytes_congr {w : Width} {f g : Reg → Nat} {off : Reg} (h : ∀ r ∈ w.regs off, f r = g r) :
    w.bytes f = w.bytes g := by
  rcases w with ⟨n, _ | ⟨r, k⟩⟩
  · rfl
  · exact congrArg (Bytes.mk · k) (h r (List.mem_cons_of_mem _ List.mem_cons_self))

/-- So does its label. -/
theorem Width.label_congr {w : Width} {f g : Reg → Nat} {off : Reg} (h : ∀ r ∈ w.regs off, f r = g r) :
    w.label f off = w.label g off := by
  rcases w with ⟨n, _ | ⟨r, k⟩⟩
  · exact h off List.mem_cons_self
  · show joinLabel (f off) (f r) = joinLabel (g off) (g r)
    rw [h off List.mem_cons_self, h r (List.mem_cons_of_mem _ List.mem_cons_self)]

end Gabbro.Core.Ref
