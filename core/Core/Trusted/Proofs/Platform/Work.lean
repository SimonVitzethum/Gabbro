module

public import Core.Trusted.Code

/-
  Row 4 bounds an instruction by its work. A processor that erases and persists word by word satisfies the row, and
  no constant bounds it, so the row promises only what hardware delivers; and the bound it gives for a cell of a known
  size is a number, so a declared budget or hold limit over an erasure is met by counting the cell's words.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Hardware that takes one unit for each instruction and one more for each unit of its work. -/
def hwLinear : Hw := { hwZero with dur := fun ins _ v => 1 + workWords 0 ins v, pageWords := 0 }

/-- It satisfies row 4 with bound one. -/
theorem hwLinear_bounded : (catalogue (32 * 1 + 4)).holds hwLinear := by
  change 0 < 1 ∧ ∀ ins w v, 1 + workWords 0 ins v ≤ 1 * (1 + workWords 0 ins v)
  exact ⟨Nat.one_pos, fun ins _ v => by rw [Nat.one_mul]⟩

/-- No constant bounds an erasure or a persist on it, whatever the constant. -/
theorem hwLinear_no_constant (n : Nat) (k : Reg) :
    ∃ v, n < hwLinear.dur (.erase k) 0 v ∧ n < hwLinear.dur (.persist k) 0 v := by
  refine ⟨⟨0, fun _ => 0, 0, [0, n]⟩, ?_, ?_⟩ <;>
    · change n < 1 + n
      omega

/-- Under row 4 the erasure and the persist of a cell of `size` words take at most the row's bound per word. -/
theorem erase_persist_bounded {h : Hw} {n : Nat} (hrow : (catalogue (32 * n + 4)).holds h) {s : State} {l : Ctl}
    {k : Reg} {cell : Cell} (hc : s.cells (l.cap k).loc = some cell) (w : Nat) :
    h.dur (.erase k) w (ctlView s l (.erase k)) ≤ n * (1 + cell.size) ∧
      h.dur (.persist k) w (ctlView s l (.persist k)) ≤ n * (1 + cell.size) := by
  have h1 : (32 * n + 4) % 32 = 4 := Nat.mul_add_mod 32 n 4
  have h2 : (32 * n + 4) / 32 = n := by
    rw [Nat.mul_add_div (Nat.succ_pos 31)]
    exact Nat.add_zero n
  have hr : 0 < n ∧ ∀ ins w v, h.dur ins w v ≤ n * (1 + workWords h.pageWords ins v) := by
    unfold catalogue at hrow
    rw [h1, h2] at hrow
    exact hrow
  have hv : ∀ i, i = .erase k ∨ i = .persist k → workWords h.pageWords i (ctlView s l i) = cell.size := by
    intro i hi
    rcases hi with rfl | rfl <;>
      · change (s.cells (l.cap k).loc).elim 0 Cell.size = cell.size
        rw [hc]
        rfl
  exact ⟨hv _ (Or.inl rfl) ▸ hr.2 _ w _, hv _ (Or.inr rfl) ▸ hr.2 _ w _⟩

end Gabbro.Core.Ref
