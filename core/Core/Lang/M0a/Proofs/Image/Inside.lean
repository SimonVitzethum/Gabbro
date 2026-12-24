module

public import Core.Lang.M0a.Proofs.Decls.Limit
public import Core.Lang.M0a.Proofs.Decls.Tame

/-
  The registers of the text are numbered without gaps worth a line: every register a line names, read or written, lies
  below the count of the memory limit, and the count is at most the number of lines.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- Every register the lines name lies below `N`. -/
def KCode.Inside (N : Nat) : KCode → Prop
  | .done => True
  | .set r e k => r < N ∧ (∀ x ∈ e.regs, x < N) ∧ k.Inside N
  | .atom a k => (∀ r ∈ a.writes ++ a.reads, r < N) ∧ k.Inside N
  | .cond r t k | .loop r t k => r < N ∧ t.Inside N ∧ k.Inside N
  | .alt r t e k => r < N ∧ t.Inside N ∧ e.Inside N ∧ k.Inside N

variable {N M n : Nat} {vs : Homes} {k t : KCode} {x : Name}

theorem KCode.Inside.mono (hn : N ≤ M) : ∀ {k : KCode}, k.Inside N → k.Inside M
  | .done, _ => trivial
  | .set _ _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hn, fun x hx => Nat.lt_of_lt_of_le (h.2.1 x hx) hn, h.2.2.mono hn⟩
  | .atom _ _, h => ⟨fun r hr => Nat.lt_of_lt_of_le (h.1 r hr) hn, h.2.mono hn⟩
  | .cond _ _ _, h | .loop _ _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hn, h.2.1.mono hn, h.2.2.mono hn⟩
  | .alt _ _ _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hn, h.2.1.mono hn, h.2.2.1.mono hn, h.2.2.2.mono hn⟩

theorem KCode.Inside.app (ht : t.Inside N) : ∀ {k : KCode}, k.Inside N → (k.app t).Inside N
  | .done, _ => ht
  | .set _ _ _, h | .cond _ _ _, h | .loop _ _ _, h => ⟨h.1, h.2.1, KCode.Inside.app ht h.2.2⟩
  | .atom _ _, h => ⟨h.1, KCode.Inside.app ht h.2⟩
  | .alt _ _ _ _, h => ⟨h.1, h.2.1, h.2.2.1, KCode.Inside.app ht h.2.2.2⟩

/-- The registers of the lines. -/
theorem KCode.Inside.regs : ∀ {k : KCode}, k.Inside N → ∀ r ∈ k.regs, r < N := by
  intro k
  induction k with
  | done => exact fun _ r hr => absurd hr List.not_mem_nil
  | set x e k ih =>
    intro h r hr
    simp only [KCode.regs, KCode.lines, List.flatMap_cons, KLine.regs, List.mem_append, List.mem_cons] at hr
    rcases hr with (rfl | hr) | hr
    · exact h.1
    · exact h.2.1 r hr
    · exact ih h.2.2 r hr
  | atom a k ih =>
    intro h r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.1 r hr
    · exact ih h.2 r hr
  | cond x t k ih1 ih2 | loop x t k ih1 ih2 =>
    intro h r hr
    simp only [KCode.regs, KCode.lines, List.cons_append, List.flatMap_cons, List.flatMap_append, KLine.regs,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hr
    rcases hr with rfl | hr | hr
    · exact h.1
    · exact ih1 h.2.1 r hr
    · exact ih2 h.2.2 r hr
  | alt x t e k ih1 ih2 ih3 =>
    intro h r hr
    simp only [KCode.regs, KCode.lines, List.cons_append, List.flatMap_cons, List.flatMap_append, KLine.regs,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hr
    rcases hr with rfl | hr | hr | hr
    · exact h.1
    · exact ih1 h.2.1 r hr
    · exact ih2 h.2.2.1 r hr
    · exact ih3 h.2.2.2 r hr

theorem cell_inside (h : vs.Below n) {o : Home} (ho : vs.find x = some o) {b : Bool} {r : Nat} (hr : (b, r) ∈ o.cells) :
    r < max 1 n := by
  rw [Homes.find, Option.map_eq_some_iff] at ho
  obtain ⟨v, hv, rfl⟩ := ho
  exact Nat.lt_of_lt_of_le (h v (List.mem_of_find?_eq_some hv) _ hr) (Nat.le_max_right _ _)

theorem handle_inside (h : vs.Below n) (x : Name) : vs.handle x < max 1 n := by
  rw [Homes.handle]
  split
  · rename_i hr
    exact cell_inside h hr (b := true) (by exact List.mem_cons_self)
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

theorem len_inside (h : vs.Below n) (x : Name) : vs.len x < max 1 n := by
  rw [Homes.len]
  split
  · rename_i hr
    exact cell_inside h hr (b := false) (by exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

theorem quest_inside (h : vs.Below n) (x : Name) : vs.quest x < max 1 n := by
  rw [Homes.quest]
  split
  · rename_i hr
    exact cell_inside h hr (b := false) (by exact List.mem_cons_self)
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

theorem context_inside (h : vs.Below n) (x : Name) : vs.context x < max 1 n := by
  rw [Homes.context]
  split
  · rename_i hr
    exact cell_inside h hr (b := false) (by exact List.mem_cons_self)
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

theorem num_inside (h : vs.Below n) : ∀ e : Num, ∀ r ∈ (e.low vs).regs, r < max 1 n
  | .lit _, _, hr => absurd hr List.not_mem_nil
  | .var x, r, hr => List.mem_singleton.mp hr ▸ word_within h x
  | .len x, r, hr => List.mem_singleton.mp hr ▸ len_inside h x
  | .paren e, r, hr => num_inside h e r hr
  | .cast e _, r, hr => num_inside h e r hr
  | .bin _ a b, r, hr => (List.mem_append.mp hr).elim (num_inside h a r) (num_inside h b r)

theorem cmp_inside (h : vs.Below n) (c : Cmp) : ∀ r ∈ (c.low vs).regs, r < max 1 n := by
  have ha := num_inside h c.a
  have hb := num_inside h c.b
  intro r hr
  rw [Cmp.low] at hr
  cases ho : c.op <;> simp only [ho, KExpr.isZero, KExpr.regs, List.append_nil, List.mem_append] at hr <;>
    rcases hr with hr | hr <;> first | exact ha r hr | exact hb r hr

theorem test_inside {r : Nat} (h : vs.Below n) (hn : max 1 n ≤ N) (hr : r < N) (hk : k.Inside N) (c : Cond) :
    (c.test vs r k).Inside N := by
  have hc : ∀ c : Cmp, ∀ r ∈ (c.low vs).regs, r < N := fun c r hr => Nat.lt_of_lt_of_le (cmp_inside h c r hr) hn
  have more : ∀ cs : List Cmp, (testMore vs r k cs).Inside N := fun cs => by
    induction cs with
    | nil => exact hk
    | cons c cs ih => exact ⟨hr, ⟨hr, hc c, trivial⟩, ih⟩
  exact ⟨hr, hc _, more _⟩

theorem assertAll_inside (h : vs.Below n) (hn : max 1 n ≤ N) (hk : k.Inside N) : ∀ (cs : List Cond) (m : Nat),
    m + cs.length ≤ N → (assertAll vs m cs k).Inside N
  | [], _, _ => hk
  | c :: cs, m, hm => by
    rw [List.length_cons] at hm
    have hr : ∀ r ∈ [m], r < N := fun r hr => by rw [List.mem_singleton.mp hr]; omega
    exact test_inside h hn (by omega) (by exact ⟨hr, assertAll_inside h hn hk cs (m + 1) (by omega)⟩) c

/-- One comparison: a register below the bound, or the bound itself moved up. -/
theorem below_one {n m : Nat} (h : n ≤ m) : max 1 n ≤ max 1 m := by omega

theorem num_below {m : Nat} (h : vs.Below n) (hn : max 1 n ≤ m) (e : Num) : ∀ r ∈ (e.low vs).regs, r < m :=
  fun r hr => Nat.lt_of_lt_of_le (num_inside h e r hr) hn

theorem measureStart_inside {N y : Nat} (h : vs.Below n) (hn : max 1 n ≤ N) (hk : k.Inside N) (m : Num)
    (hy : y + m.measureRegs ≤ N) : (measureStart vs m y k).Inside N := by
  rw [Num.measureRegs] at hy
  rw [measureStart]
  split
  · rename_i he
    rw [he] at hy
    dsimp only at hy
    exact ⟨by omega, num_below h hn _, hk⟩
  · rename_i he
    rw [he] at hy
    dsimp only at hy
    exact ⟨by omega, num_below h hn _, by omega, num_below h hn _, hk⟩

theorem measureEnd_inside {N y z : Nat} (h : vs.Below n) (hn : max 1 n ≤ N) (hk : k.Inside N) (m : Num)
    (hy : y + m.measureRegs ≤ N) (hz : z + m.measureRegs ≤ N) : (measureEnd vs m y z k).Inside N := by
  have one : ∀ {q : Nat}, q < N → ∀ r ∈ [q], r < N := fun hq r hr => by rw [List.mem_singleton.mp hr]; exact hq
  have ha := num_below h hn m.measure.1
  rw [Num.measureRegs] at hy hz
  rw [measureEnd]
  split
  · rename_i he
    rw [he] at hy hz
    dsimp only at hy hz
    refine ⟨by omega, fun r hr => ?_, one (by omega), hk⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact ha r hr
    · exact one (by omega) r hr
  · rename_i b he
    rw [he] at hy hz
    dsimp only at hy hz
    have hb := num_below h hn b
    refine ⟨by omega, fun r hr => ?_, one (by omega), by omega, fun r hr => ?_, one (by omega), hk⟩
    · simp only [KExpr.isZero, KExpr.regs, List.append_nil] at hr
      exact (List.mem_append.mp hr).elim (ha r) (hb r)
    · simp only [KExpr.regs, List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr | hr) | rfl | rfl
      · exact ha r hr
      · exact hb r hr
      · omega
      · omega

end Gabbro.Core.Lang.M0a
