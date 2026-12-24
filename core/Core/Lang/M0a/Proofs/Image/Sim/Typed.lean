module

public import Core.Lang.M0a.Proofs.Image.Sim.Roles
public import Core.Lang.M0a.Proofs.Image.Program

/-
  The registers of every block have roles.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.Ref

variable {ro ro' : Nat → Role} {vs : Homes} {n m : Nat} {k : KCode}

/-- The lines use their registers as `ro` has them. -/
abbrev By (ro : Nat → Role) (o : Owed) (k : KCode) : Prop :=
  Typed (fun r ρ => ro r = ρ) (fun e => ∀ r ∈ e.regs, ro r = .num) o k

/-- The registers of the variables hold numbers, and so does register 0. -/
structure Homes.By (ro : Nat → Role) (vs : Homes) : Prop where
  zero : ro 0 = .num
  num : ∀ v ∈ vs, ∀ r, (false, r) ∈ v.2.cells → ro r = .num

/-- The roles below `n`, and `f` for the registers from `n` on. -/
def grow (ro : Nat → Role) (n : Nat) (f : Nat → Role) : Nat → Role := fun r => if r < n then ro r else f (r - n)

/-- Both give the registers below `n` the same role, and the second makes none loose. -/
def Same (n : Nat) (ro ro' : Nat → Role) : Prop :=
  (∀ r, r < max 1 n → ro' r = ro r) ∧ ((∀ r, ro r ≠ .loose) → ∀ r, ro' r ≠ .loose)

theorem grow_same (f : Nat → Role) (h0 : ro 0 = .num) (hf : f 0 = .num) (hl : ∀ i, f i ≠ .loose) :
    Same n ro (grow ro n f) := by
  refine ⟨fun r hr => ?_, fun h r => by rw [grow]; split; exacts [h r, hl _]⟩
  rw [grow]
  split
  · rfl
  · obtain rfl : r = 0 := by omega
    rw [Nat.zero_sub, h0, hf]

theorem grow_at (f : Nat → Role) (i : Nat) : grow ro n f (n + i) = f i := by
  rw [grow, if_neg (Nat.not_lt.mpr (Nat.le_add_right n i)), Nat.add_sub_cancel_left]

theorem Same.trans {ro'' : Nat → Role} (h : Same n ro ro') (h' : Same m ro' ro'') (hn : n ≤ m) : Same n ro ro'' :=
  ⟨fun r hr => (h'.1 r (by omega)).trans (h.1 r hr), fun hl => h'.2 (h.2 hl)⟩

theorem Same.by (h : Same n ro ro') (hv : vs.Below n) (hb : Homes.By ro vs) : Homes.By ro' vs :=
  ⟨(h.1 0 (by omega)).trans hb.zero, fun v hv' r hr =>
    (h.1 r (Nat.lt_of_lt_of_le (hv v hv' _ hr) (Nat.le_max_right _ _))).trans (hb.num v hv' r hr)⟩

theorem Homes.By.cons {x : Name} {o : Home} (h : Homes.By ro vs) (ho : ∀ r, (false, r) ∈ o.cells → ro r = .num) :
    Homes.By ro ((x, o) :: vs) :=
  ⟨h.zero, fun v hv r hr => (List.mem_cons.mp hv).elim (fun he => ho r (by rw [he] at hr; exact hr))
    fun hv => h.num v hv r hr⟩

theorem By.same {o : Owed} (h : Same n ro ro') (hi : k.Inside (max 1 n)) (hb : By ro o k) : By ro' o k :=
  Typed.mono (fun r hr ρ _ he => (h.1 r hr).trans he) (fun _ _ _ hr hx x hx' => (h.1 x (hr x hx')).trans (hx x hx'))
    (fun a _ _ _ ha _ he => (h.1 a ha).trans he) hi hb

theorem cell_by (h : Homes.By ro vs) {x : Name} {o : Home} (ho : vs.find x = some o) {r : Nat}
    (hr : (false, r) ∈ o.cells) : ro r = .num := by
  rw [Homes.find, Option.map_eq_some_iff] at ho
  obtain ⟨v, hv, rfl⟩ := ho
  exact h.num v (List.mem_of_find?_eq_some hv) r hr

theorem word_by (h : Homes.By ro vs) (x : Name) : ro (vs.word x) = .num := by
  rw [Homes.word]
  split
  · rename_i hr; exact cell_by h hr List.mem_cons_self
  · exact h.zero

theorem len_by (h : Homes.By ro vs) (x : Name) : ro (vs.len x) = .num := by
  rw [Homes.len]
  split
  · rename_i hr; exact cell_by h hr (by exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact h.zero

theorem quest_by (h : Homes.By ro vs) (x : Name) : ro (vs.quest x) = .num := by
  rw [Homes.quest]
  split
  · rename_i hr; exact cell_by h hr List.mem_cons_self
  · exact h.zero

theorem context_by (h : Homes.By ro vs) (x : Name) : ro (vs.context x) = .num := by
  rw [Homes.context]
  split
  · rename_i hr; exact cell_by h hr List.mem_cons_self
  · exact h.zero

theorem num_by (h : Homes.By ro vs) : ∀ e : Num, ∀ r ∈ (e.low vs).regs, ro r = .num
  | .lit _, _, hr => absurd hr List.not_mem_nil
  | .var x, r, hr => List.mem_singleton.mp hr ▸ word_by h x
  | .len x, r, hr => List.mem_singleton.mp hr ▸ len_by h x
  | .paren e, r, hr => num_by h e r hr
  | .cast e _, r, hr => num_by h e r hr
  | .bin _ a b, r, hr => (List.mem_append.mp hr).elim (num_by h a r) (num_by h b r)

theorem cmp_by (h : Homes.By ro vs) (c : Cmp) : ∀ r ∈ (c.low vs).regs, ro r = .num := by
  have ha := num_by h c.a
  have hb := num_by h c.b
  intro r hr
  rw [Cmp.low] at hr
  cases ho : c.op <;> simp only [ho, KExpr.isZero, KExpr.regs, List.append_nil, List.mem_append] at hr <;>
    rcases hr with hr | hr <;> first | exact ha r hr | exact hb r hr

/-- A line that sets a number. -/
theorem by_set {r : Nat} {e : KExpr} (hr : ro r = .num) (he : ∀ x ∈ e.regs, ro x = .num) (hk : By ro .no k) :
    By ro .no (.set r e k) := .inl ⟨rfl, he, .no, .inl ⟨rfl, hr⟩, hk⟩

theorem test_by {r : Nat} (h : Homes.By ro vs) (hr : ro r = .num) (hk : By ro .no k) (c : Cond) :
    By ro .no (c.test vs r k) := by
  have more : ∀ cs : List Cmp, By ro .no (testMore vs r k cs) := fun cs => by
    induction cs with
    | nil => exact hk
    | cons c cs ih => exact ⟨rfl, hr, by_set hr (cmp_by h c) rfl, ih⟩
  exact by_set hr (cmp_by h _) (more _)

theorem assertAll_by (h : Homes.By ro vs) (hk : By ro .no k) : ∀ (cs : List Cond) (m : Nat),
    (∀ i, i < cs.length → ro (m + i) = .num) → By ro .no (assertAll vs m cs k)
  | [], _, _ => hk
  | c :: cs, m, hm => by
    have hr : ro m = .num := hm 0 (Nat.succ_pos _)
    have hs := assertAll_by h hk cs (m + 1) fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact hm (i + 1) (Nat.succ_lt_succ hi)
    exact test_by h hr (by exact ⟨.no, ⟨rfl, rfl, hr⟩, hs⟩) c

theorem measureStart_by {y : Nat} (h : Homes.By ro vs) (hk : By ro .no k) (m : Num)
    (hy : ∀ i, i < m.measureRegs → ro (y + i) = .num) : By ro .no (measureStart vs m y k) := by
  rw [Num.measureRegs] at hy
  rw [measureStart]
  split
  · rename_i he
    rw [he] at hy
    exact by_set (hy 0 Nat.one_pos) (num_by h _) hk
  · rename_i he
    rw [he] at hy
    exact by_set (hy 0 Nat.two_pos) (num_by h _) (by_set (hy 1 Nat.one_lt_two) (num_by h _) hk)

theorem one_by {q : Nat} (hq : ro q = .num) : ∀ r ∈ [q], ro r = .num := fun r hr => by
  rw [List.mem_singleton.mp hr]; exact hq

theorem two_by {q q' : Nat} (hq : ro q = .num) (hq' : ro q' = .num) : ∀ r ∈ [q, q'], ro r = .num := fun r hr => by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hq
  · exact one_by hq' r hr

theorem both_by {a b : List Nat} (ha : ∀ r ∈ a, ro r = .num) (hb : ∀ r ∈ b, ro r = .num) : ∀ r ∈ a ++ b, ro r = .num :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem measureEnd_by {y z : Nat} (h : Homes.By ro vs) (hk : By ro .no k) (m : Num)
    (hy : ∀ i, i < m.measureRegs → ro (y + i) = .num) (hz : ∀ i, i < m.measureRegs → ro (z + i) = .num) :
    By ro .no (measureEnd vs m y z k) := by
  have ha := num_by h m.measure.1
  rw [Num.measureRegs] at hy hz
  rw [measureEnd]
  split
  · rename_i he
    rw [he] at hy hz
    have h1 := hz 0 Nat.one_pos
    exact by_set h1 (both_by ha (one_by (hy 0 Nat.one_pos))) ⟨.no, ⟨rfl, rfl, h1⟩, hk⟩
  · rename_i b he
    rw [he] at hy hz
    have h1 := hz 0 Nat.two_pos
    have h2 := hz 1 Nat.one_lt_two
    exact by_set h1 (both_by (both_by ha (num_by h b)) nofun) ⟨.no, ⟨rfl, rfl, h1⟩, by_set h2 (both_by (both_by ha
      (num_by h b)) (two_by (hy 0 Nat.two_pos) (hy 1 Nat.one_lt_two))) ⟨.no, ⟨rfl, rfl, h2⟩, hk⟩⟩

/-- New registers that hold numbers. -/
def nums : Nat → Role := fun _ => .num

theorem Same.new {f : Nat → Role} {i : Nat} (h : Same m (grow ro n f) ro') (hi : n + i < m) : ro' (n + i) = f i :=
  (h.1 _ (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))).trans (grow_at f i)

/-- The registers of a block have roles that extend those of the registers before it. -/
theorem typed_low (num : Numbers) : ∀ b : Body, b.NoLock num → ∀ (vs : Homes) (n : Nat) (ro : Nat → Role), vs.Below n →
    Homes.By ro vs → ∃ ro', Same n ro ro' ∧ By ro' .no (b.low num vs n).1
  | .done, _, _, _, ro, _, _ => ⟨ro, ⟨fun _ _ => rfl, id⟩, rfl⟩
  | .ret, l0, _, n, ro, _, _ => ⟨ro, ⟨fun _ _ => rfl, id⟩, by
    show By ro .no (num.close n)
    rw [l0.2.close]
    exact ⟨.no, ⟨rfl, rfl⟩, rfl⟩⟩
  | .letNum x _ _ e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_low num k l0 ((x, .word n) :: vs) (n + 1) (grow ro n nums)
      ((h.mono (Nat.le_succ n)).cons (one_cell (Nat.lt_succ_self n))) ((s1.by h hb).cons fun r hr => by
        cases List.mem_singleton.mp hr; exact grow_at nums 0)
    have s3 := s1.trans s2 (Nat.le_succ n)
    exact ⟨ro', s3, by_set (s2.new (i := 0) (Nat.lt_succ_self n)) (num_by (s3.by h hb) e) h2⟩
  | .setNum x e k, l0, vs, n, ro, h, hb => by
    obtain ⟨ro', s1, h1⟩ := typed_low num k l0 vs n ro h hb
    exact ⟨ro', s1, by_set (word_by (s1.by h hb) x) (num_by (s1.by h hb) e) h1⟩
  | .letLoad x _ a e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_low num k l0 ((x, .word (n + 1)) :: vs) (n + 2) (grow ro n nums)
      ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _))) ((s1.by h hb).cons fun r hr => by
        cases List.mem_singleton.mp hr; exact grow_at nums 1)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h hb) e) ⟨.no, ⟨rfl, rfl, s2.new (i := 1) (Nat.lt_succ_self _), e0⟩, h2⟩⟩
  | .setLoad x a e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_low num k l0 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h hb)
    have s3 := s1.trans s2 (Nat.le_succ n)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_succ_self n)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h hb) e) ⟨.no, ⟨rfl, rfl, word_by (s3.by h hb) x, e0⟩, h2⟩⟩
  | .store a e f k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_low num k l0 vs (n + 2) (grow ro n nums) (h.mono (Nat.le_add_right n 2)) (s1.by h hb)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    have e1 : ro' (n + 1) = .num := s2.new (i := 1) (Nat.lt_succ_self _)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h hb) e) (by_set e1 (num_by (s3.by h hb) f)
      ⟨.no, ⟨rfl, rfl, e0, e1⟩, h2⟩)⟩
  | .alloc a _ e b k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    let f : Nat → Role := fun i => if i = 1 then .size else if i = 2 then .hand else .num
    have s1 : Same n ro (grow ro n f) := grow_same (n := n) f hb.zero rfl fun i => by
      dsimp only [f]
      repeat' split
      all_goals exact nofun
    obtain ⟨ro1, s2, h2⟩ := typed_low num b l1 vs (n + 5) (grow ro n f) (h.mono (Nat.le_add_right n 5))
      (s1.by h hb)
    have hl := low_le num b vs (n + 5)
    have hn : ∀ i, i < 5 → ro1 (n + i) = f i := fun i hi => s2.new (Nat.add_lt_add_left hi n)
    have hbb : vs.Below (b.low num vs (n + 5)).2 := h.mono (Nat.le_trans (Nat.le_add_right n 5) hl)
    have s3 := s1.trans s2 (Nat.le_add_right n 5)
    obtain ⟨ro', s4, h4⟩ := typed_low num k l2 ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2 ro1
      (hbb.cons fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) n) hl
        · rw [List.mem_singleton.mp hc]
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 4)) hl)
      ((s3.by h hb).cons fun r hr => by
        rcases List.mem_cons.mp hr with hr | hr
        · cases hr
        · cases List.mem_singleton.mp hr; exact hn 0 (Nat.succ_pos 4))
    have s5 := s3.trans s4 (Nat.le_trans (Nat.le_add_right n 5) hl)
    have hn' : ∀ i, i < 5 → ro' (n + i) = f i := fun i hi =>
      (s4.1 _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi n) hl) (Nat.le_max_right _ _))).trans
        (hn i hi)
    have e0 : ro' n = .num := hn' 0 (Nat.succ_pos 4)
    have e1 : ro' (n + 1) = .size := hn' 1 (Nat.lt_add_of_pos_right (Nat.succ_pos 3))
    have e2 : ro' (n + 2) = .hand := hn' 2 (Nat.lt_add_of_pos_right (Nat.succ_pos 2))
    have e3 : ro' (n + 3) = .num := hn' 3 (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    have e4 : ro' (n + 4) = .num := hn' 4 (Nat.lt_succ_self 4)
    refine ⟨ro', s5, by_set e0 (num_by (s5.by h hb) e) (Or.inl
      ⟨rfl, both_by (one_by e0) (both_by (one_by e0) nofun), .size (n + 1), .inr (.inl ⟨rfl, e1⟩), .no,
      ⟨rfl, rfl, rfl, e2, e3⟩,
      by_set e4 (both_by (one_by e3) nofun) ⟨rfl, e4, h2.same s4 (low_inside num b l1 vs (n + 5)
        (h.mono (Nat.le_add_right n 5))), h4⟩⟩)⟩
  | .free a k, l0, vs, n, ro, h, hb => by
    obtain ⟨ro', s1, h1⟩ := typed_low num k l0 vs n ro h hb
    exact ⟨ro', s1, .no, ⟨rfl, rfl⟩, h1⟩
  | .send _ e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_low num k l0 vs (n + 2) (grow ro n nums) (h.mono (Nat.le_add_right n 2)) (s1.by h hb)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    have e1 : ro' (n + 1) = .num := s2.new (i := 1) (Nat.lt_succ_self _)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h hb) e) (by_set e1 nofun ⟨.no, ⟨rfl, rfl, e1, e0⟩, h2⟩)⟩
  | .ask p _ e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_low num k l0 ((p, .ans (n + 1)) :: vs) (n + 2) (grow ro n nums)
      ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _))) ((s1.by h hb).cons fun r hr => by
        cases List.mem_singleton.mp hr; exact grow_at nums 1)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    have e1 : ro' (n + 1) = .num := s2.new (i := 1) (Nat.lt_succ_self _)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h hb) e) (by_set e1 nofun ⟨.no, ⟨rfl, rfl, e1, e0⟩, .no, ⟨rfl, rfl, e1⟩,
      h2⟩)⟩
  | .poll x _ p _ b k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    let f : Nat → Role := fun i => if i = 3 then .msg else .num
    have s1 : Same n ro (grow ro n f) := grow_same (n := n) f hb.zero rfl fun i => by
      dsimp only [f]
      repeat' split
      all_goals exact nofun
    obtain ⟨ro1, s2, h2⟩ := typed_low num b l1 vs (n + 5) (grow ro n f) (h.mono (Nat.le_add_right n 5))
      (s1.by h hb)
    have hl := low_le num b vs (n + 5)
    have hln : n ≤ (b.low num vs (n + 5)).2 := Nat.le_trans (Nat.le_add_right n 5) hl
    have s3 := s1.trans s2 (Nat.le_add_right n 5)
    have hz := (s3.by h hb).zero
    have s4 := grow_same (n := (b.low num vs (n + 5)).2) nums hz rfl fun _ => nofun
    have s5 := s3.trans s4 hln
    obtain ⟨ro', s6, h6⟩ := typed_low num k l2 ((x, .word (b.low num vs (n + 5)).2) :: vs)
      ((b.low num vs (n + 5)).2 + 1)
      (grow ro1 (b.low num vs (n + 5)).2 nums) ((h.mono (Nat.le_succ_of_le hln)).cons (one_cell (Nat.lt_succ_self _)))
      ((s5.by h hb).cons fun r hr => by cases List.mem_singleton.mp hr; exact grow_at nums 0)
    have s7 := s4.trans s6 (Nat.le_succ _)
    have s8 := s3.trans s7 hln
    have hn' : ∀ i, i < 5 → ro' (n + i) = f i := fun i hi =>
      (s7.1 _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi n) hl) (Nat.le_max_right _ _))).trans
        (s2.new (Nat.add_lt_add_left hi n))
    have e0 : ro' n = .num := hn' 0 (Nat.succ_pos 4)
    have e1 : ro' (n + 1) = .num := hn' 1 (Nat.lt_add_of_pos_right (Nat.succ_pos 3))
    have e2 : ro' (n + 2) = .num := hn' 2 (Nat.lt_add_of_pos_right (Nat.succ_pos 2))
    have e3 : ro' (n + 3) = .msg := hn' 3 (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    have e4 : ro' (n + 4) = .num := hn' 4 (Nat.lt_succ_self 4)
    have e5 : ro' (b.low num vs (n + 5)).2 = .num := s6.new (i := 0) (Nat.lt_succ_self _)
    refine ⟨ro', s8, by_set e0 nofun (by_set e1 nofun (by_set e2 nofun ⟨rfl, e2, ⟨.took (n + 3),
      .inl ⟨rfl, rfl, e3, quest_by (s8.by h hb) p⟩, .no, .inl ⟨rfl, rfl, e1⟩, by_set e0 (both_by (one_by e0) nofun)
        (by_set e2 (both_by (both_by (one_by e1) nofun) (both_by nofun (one_by e0))) rfl)⟩,
      by_set e4 (both_by (one_by e1) nofun) ⟨rfl, e4, h2.same s7 (low_inside num b l1 vs (n + 5)
        (h.mono (Nat.le_add_right n 5))), .no, .inl ⟨rfl, rfl, e5, e3⟩, h6⟩⟩))⟩
  | .ite c t k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := t) (k := k)
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro1, s2, h2⟩ := typed_low num t l1 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h hb)
    have hl := low_le num t vs (n + 1)
    have hln := Nat.le_trans (Nat.le_succ n) hl
    have s3 := s1.trans s2 (Nat.le_succ n)
    obtain ⟨ro', s4, h4⟩ := typed_low num k l2 vs (t.low num vs (n + 1)).2 ro1 (h.mono hln) (s3.by h hb)
    have s5 := s3.trans s4 hln
    have e0 : ro' n = .num := (s4.1 n (Nat.lt_of_lt_of_le hl (Nat.le_max_right _ _))).trans
      (s2.new (i := 0) (Nat.lt_succ_self n))
    exact ⟨ro', s5, test_by (s5.by h hb) e0 (by exact ⟨rfl, e0, h2.same s4 (low_inside num t l1 vs (n + 1)
      (h.mono (Nat.le_succ n))), h4⟩) c⟩
  | .alt c t e k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2, l3⟩ := l0.three (t := t) (e := e) (k := k)
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro1, s2, h2⟩ := typed_low num t l1 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h hb)
    have hl := low_le num t vs (n + 1)
    have hln := Nat.le_trans (Nat.le_succ n) hl
    have s3 := s1.trans s2 (Nat.le_succ n)
    obtain ⟨ro2, s4, h4⟩ := typed_low num e l2 vs (t.low num vs (n + 1)).2 ro1 (h.mono hln) (s3.by h hb)
    have hl2 := low_le num e vs (t.low num vs (n + 1)).2
    have s5 := s3.trans s4 hln
    obtain ⟨ro', s6, h6⟩ := typed_low num k l3 vs (e.low num vs (t.low num vs (n + 1)).2).2 ro2
      (h.mono (Nat.le_trans hln hl2)) (s5.by h hb)
    have s7 := s5.trans s6 (Nat.le_trans hln hl2)
    have s8 := s4.trans s6 hl2
    have e0 : ro' n = .num := (s8.1 n (Nat.lt_of_lt_of_le hl (Nat.le_max_right _ _))).trans
      (s2.new (i := 0) (Nat.lt_succ_self n))
    exact ⟨ro', s7, test_by (s7.by h hb) e0 (by exact ⟨rfl, e0, h2.same s8 (low_inside num t l1 vs (n + 1)
      (h.mono (Nat.le_succ n))), h4.same s6 (low_inside num e l2 vs _ (h.mono hln)), h6⟩) c⟩
  | .loop c invs m b k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    have hnb : n ≤ n + invs.length + 1 + m.measureRegs := by omega
    obtain ⟨ro1, s2, h2⟩ := typed_low num b l1 vs (n + invs.length + 1 + m.measureRegs) (grow ro n nums) (h.mono hnb)
      (s1.by h hb)
    have hl := low_le num b vs (n + invs.length + 1 + m.measureRegs)
    have hib := low_inside num b l1 vs (n + invs.length + 1 + m.measureRegs) (h.mono hnb)
    rw [Body.low]
    dsimp only
    generalize b.low num vs (n + invs.length + 1 + m.measureRegs) = s at h2 hl hib ⊢
    have hln := Nat.le_trans hnb hl
    have s3 := s1.trans s2 hnb
    have s4 := grow_same (n := s.2) nums (s3.by h hb).zero rfl fun _ => nofun
    have s5 := s3.trans s4 hln
    have hm : 1 ≤ m.measureRegs := by rw [Num.measureRegs]; split <;> omega
    obtain ⟨u, hu⟩ : ∃ u, (if b.ends then (KCode.done, s.2) else (assertAll vs s.2 invs (measureEnd vs m
        (n + invs.length + 1) (s.2 + invs.length) (c.test vs (n + invs.length) .done)),
        s.2 + invs.length + m.measureRegs)) = u := ⟨_, rfl⟩
    have hu2 : s.2 ≤ u.2 := by
      rw [← hu]; split
      · exact Nat.le_refl _
      · dsimp only; omega
    obtain ⟨ro', s6, h6⟩ := typed_low num k l2 vs u.2 (grow ro1 s.2 nums) (h.mono (Nat.le_trans hln hu2)) (s5.by h hb)
    have s7 := s4.trans s6 hu2
    have s8 := s3.trans s7 hln
    have hbv := s8.by h hb
    have old : ∀ i, n + i < s.2 → n + i < n + invs.length + 1 + m.measureRegs → ro' (n + i) = .num := fun i hi hj =>
      (s7.1 _ (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))).trans (s2.new hj)
    have new : ∀ i, s.2 + i < u.2 → ro' (s.2 + i) = .num := fun i hi => s6.new hi
    have e0 : ro' (n + invs.length) = .num := old invs.length (by omega) (by omega)
    have h7 : By ro' .no u.1 := by
      rw [← hu] at new ⊢
      split
      · rfl
      · rename_i hbe
        rw [if_neg hbe] at new
        dsimp only at new
        refine assertAll_by hbv (measureEnd_by hbv (test_by hbv e0 (by exact rfl) c) m (fun i hi => ?_) fun i hi => ?_)
          invs s.2
          fun i hi => new i (by omega)
        · rw [Nat.add_assoc n, Nat.add_assoc n]
          exact old _ (by omega) (by omega)
        · rw [Nat.add_assoc]
          exact new _ (by omega)
    have h8 : By ro' .no (measureStart vs m (n + invs.length + 1) (s.1.app u.1)) :=
      measureStart_by hbv (Typed.app h7 (h2.same s7 hib)) m fun i hi => by
        rw [Nat.add_assoc n, Nat.add_assoc n]
        exact old _ (by omega) (by omega)
    subst hu
    exact ⟨ro', s8, assertAll_by hbv (test_by hbv e0 (by exact ⟨rfl, e0, h8, h6⟩) c) invs n
      fun i hi => old i (by omega) (by omega)⟩
  | .more f on xs p i e k, l0, vs, n, ro, h, hb => by
    obtain ⟨m1, l4⟩ := l0
    obtain ⟨m2, l2⟩ := List.append_eq_nil_iff.mp m1
    obtain ⟨m3, l1⟩ := List.append_eq_nil_iff.mp m2
    have l1 : e.NoLock num := ⟨l1, l4⟩
    have l2 : k.NoLock num := ⟨l2, l4⟩
    have other : ∃ ro', Same n ro ro' ∧ By ro' .no (.atom .stop .done) :=
      ⟨ro, ⟨fun _ _ => rfl, id⟩, .no, ⟨rfl, rfl⟩, rfl⟩
    cases f with
    | start =>
      rcases xs with _ | ⟨j, _ | ⟨x, _ | ⟨y, xs⟩⟩⟩
      · exact other
      · exact other
      swap
      · exact other
      rw [Body.low]
      dsimp only
      rw [spawnLines_bare (l4.gifts _)]
      have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
      obtain ⟨ro1, s2, h2⟩ := typed_low num e l1 vs (n + 3) (grow ro n nums) (h.mono (Nat.le_add_right n 3))
        (s1.by h hb)
      have hl := low_le num e vs (n + 3)
      have hln := Nat.le_trans (Nat.le_add_right n 3) hl
      have s3 := s1.trans s2 (Nat.le_add_right n 3)
      obtain ⟨ro', s4, h4⟩ := typed_low num k l2 ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2 ro1
        ((h.mono hln).cons (one_cell (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) hl)))
        ((s3.by h hb).cons fun r hr => by cases List.mem_singleton.mp hr; exact s2.new (i := 0) (Nat.lt_add_of_pos_right
          (Nat.succ_pos 2)))
      have s5 := s3.trans s4 hln
      have hn' : ∀ i, i < 3 → ro' (n + i) = .num := fun i hi =>
        (s4.1 _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi n) hl) (Nat.le_max_right _ _))).trans
          (s2.new (Nat.add_lt_add_left hi n))
      have e0 : ro' n = .num := hn' 0 (Nat.succ_pos 2)
      have e1 : ro' (n + 1) = .num := hn' 1 (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
      have e2 : ro' (n + 2) = .num := hn' 2 (Nat.lt_succ_self 2)
      exact ⟨ro', s5, by_set e0 nofun ⟨.no, ⟨rfl, rfl, e1, e0⟩, by_set e2 (both_by (one_by e1) nofun) ⟨rfl, e2,
        h2.same s4 (low_inside num e l1 vs (n + 3) (h.mono (Nat.le_add_right n 3))), h4⟩⟩⟩
    | wait =>
      rcases xs with _ | ⟨j, _ | ⟨x, xs⟩⟩
      · exact other
      swap
      · exact other
      rw [Body.low]
      obtain ⟨ro', s1, h1⟩ := typed_low num k l2 vs n ro h hb
      exact ⟨ro', s1, .no, ⟨rfl, rfl, context_by (s1.by h hb) j⟩, h1⟩
    | lock =>
      rcases xs with _ | ⟨j, _ | ⟨x, _ | ⟨y, xs⟩⟩⟩
      · exact other
      · exact other
      · cases (List.append_eq_nil_iff.mp m3).1
      · exact other
    | _ => exact other
  | .assert c k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_low num k l0 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h hb)
    have s3 := s1.trans s2 (Nat.le_succ n)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_succ_self n)
    exact ⟨ro', s3, test_by (s3.by h hb) e0 (by exact ⟨.no, ⟨rfl, rfl, e0⟩, h2⟩) c⟩

end Gabbro.Core.Lang.M0a.OnS
