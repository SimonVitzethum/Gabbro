module

public import Core.Lang.M0a.Proofs.Image.Sim.Blocks

/-
  The registers of every block have roles.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.Ref

variable {ro ro' : Nat → Role} {vs : Homes} {n m : Nat} {k : KCode}

/-- The registers of a block have roles that extend those of the registers before it. -/
theorem typed_names (num : Numbers) {K : Nat} : ∀ b : Body, b.Names num K → ∀ (vs : Homes) (n : Nat)
    (ro : Nat → Role), Homes.Low K vs n → Homes.By ro vs → ∃ ro', Same n ro ro' ∧ By ro' .no (b.low num vs n).1
  | .done, _, _, _, ro, _, _ => ⟨ro, ⟨fun _ _ => rfl, id⟩, rfl⟩
  | .ret, _, _, n, ro, _, hb => ⟨grow ro n nums, grow_same nums hb.zero rfl fun _ => nofun,
      close_by fun _ => grow_at nums 0⟩
  | .letNum x _ _ e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_names num k l0 ((x, .word n) :: vs) (n + 1) (grow ro n nums)
      ((h.mono (Nat.le_succ n)).cons (one_cell (Nat.lt_succ_self n))) ((s1.by h.1 hb).cons fun r hr => by
        cases List.mem_singleton.mp hr; exact grow_at nums 0)
    have s3 := s1.trans s2 (Nat.le_succ n)
    exact ⟨ro', s3, by_set (s2.new (i := 0) (Nat.lt_succ_self n)) (num_by (s3.by h.1 hb) e) h2⟩
  | .setNum x e k, l0, vs, n, ro, h, hb => by
    obtain ⟨ro', s1, h1⟩ := typed_names num k l0 vs n ro h hb
    exact ⟨ro', s1, by_set (word_by (s1.by h.1 hb) x) (num_by (s1.by h.1 hb) e) h1⟩
  | .letLoad x _ a e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_names num k l0 ((x, .word (n + 1)) :: vs) (n + 2) (grow ro n nums)
      ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _))) ((s1.by h.1 hb).cons fun r hr => by
        cases List.mem_singleton.mp hr; exact grow_at nums 1)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h.1 hb) e) ⟨.no, ⟨rfl, rfl, s2.new (i := 1) (Nat.lt_succ_self _), e0⟩, h2⟩⟩
  | .setLoad x a e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_names num k l0 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h.1 hb)
    have s3 := s1.trans s2 (Nat.le_succ n)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_succ_self n)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h.1 hb) e) ⟨.no, ⟨rfl, rfl, word_by (s3.by h.1 hb) x, e0⟩, h2⟩⟩
  | .store a e f k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_names num k l0 vs (n + 2) (grow ro n nums) (h.mono (Nat.le_add_right n 2))
        (s1.by h.1 hb)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    have e1 : ro' (n + 1) = .num := s2.new (i := 1) (Nat.lt_succ_self _)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h.1 hb) e) (by_set e1 (num_by (s3.by h.1 hb) f)
      ⟨.no, ⟨rfl, rfl, e0, e1⟩, h2⟩)⟩
  | .alloc a _ e b k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    let f : Nat → Role := fun i => if i = 1 then .size else if i = 2 then .hand else .num
    have s1 : Same n ro (grow ro n f) := grow_same (n := n) f hb.zero rfl fun i => by
      dsimp only [f]
      repeat' split
      all_goals exact nofun
    obtain ⟨ro1, s2, h2⟩ := typed_names num b l1 vs (n + 5) (grow ro n f) (h.mono (Nat.le_add_right n 5))
      (s1.by h.1 hb)
    have hl := low_le num b vs (n + 5)
    have hn : ∀ i, i < 5 → ro1 (n + i) = f i := fun i hi => s2.new (Nat.add_lt_add_left hi n)
    have hbb : Homes.Low K vs (b.low num vs (n + 5)).2 := h.mono (Nat.le_trans (Nat.le_add_right n 5) hl)
    have s3 := s1.trans s2 (Nat.le_add_right n 5)
    obtain ⟨ro', s4, h4⟩ := typed_names num k l2 ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2 ro1
      (hbb.cons fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) n) hl
        · rw [List.mem_singleton.mp hc]
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 4)) hl)
      ((s3.by h.1 hb).cons fun r hr => by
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
    refine ⟨ro', s5, by_set e0 (num_by (s5.by h.1 hb) e) (Or.inl
      ⟨rfl, both_by (one_by e0) (both_by (one_by e0) nofun), .size (n + 1), .inr (.inl ⟨rfl, e1⟩), .no,
      ⟨rfl, rfl, rfl, e2, e3⟩,
      by_set e4 (both_by (one_by e3) nofun) ⟨rfl, e4, h2.same s4 (low_under l1 (h.mono (Nat.le_add_right n 5))), h4⟩⟩)⟩
  | .free a k, l0, vs, n, ro, h, hb => by
    obtain ⟨ro', s1, h1⟩ := typed_names num k l0 vs n ro h hb
    exact ⟨ro', s1, .no, ⟨rfl, rfl⟩, h1⟩
  | .send _ e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_names num k l0 vs (n + 2) (grow ro n nums) (h.mono (Nat.le_add_right n 2))
        (s1.by h.1 hb)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    have e1 : ro' (n + 1) = .num := s2.new (i := 1) (Nat.lt_succ_self _)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h.1 hb) e) (by_set e1 nofun ⟨.no, ⟨rfl, rfl, e1, e0⟩, h2⟩)⟩
  | .ask p _ e k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_names num k l0 ((p, .ans (n + 1)) :: vs) (n + 2) (grow ro n nums)
      ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _))) ((s1.by h.1 hb).cons fun r hr => by
        cases List.mem_singleton.mp hr; exact grow_at nums 1)
    have s3 := s1.trans s2 (Nat.le_add_right n 2)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_add_of_pos_right Nat.two_pos)
    have e1 : ro' (n + 1) = .num := s2.new (i := 1) (Nat.lt_succ_self _)
    exact ⟨ro', s3, by_set e0 (num_by (s3.by h.1 hb) e) (by_set e1 nofun ⟨.no, ⟨rfl, rfl, e1, e0⟩, .no, ⟨rfl, rfl, e1⟩,
      h2⟩)⟩
  | .poll x _ p _ b k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    let f : Nat → Role := fun i => if i = 3 then .msg else .num
    have s1 : Same n ro (grow ro n f) := grow_same (n := n) f hb.zero rfl fun i => by
      dsimp only [f]
      repeat' split
      all_goals exact nofun
    obtain ⟨ro1, s2, h2⟩ := typed_names num b l1 vs (n + 5) (grow ro n f) (h.mono (Nat.le_add_right n 5))
      (s1.by h.1 hb)
    have hl := low_le num b vs (n + 5)
    have hln : n ≤ (b.low num vs (n + 5)).2 := Nat.le_trans (Nat.le_add_right n 5) hl
    have s3 := s1.trans s2 (Nat.le_add_right n 5)
    have hz := (s3.by h.1 hb).zero
    have s4 := grow_same (n := (b.low num vs (n + 5)).2) nums hz rfl fun _ => nofun
    have s5 := s3.trans s4 hln
    obtain ⟨ro', s6, h6⟩ := typed_names num k l2 ((x, .word (b.low num vs (n + 5)).2) :: vs)
      ((b.low num vs (n + 5)).2 + 1)
      (grow ro1 (b.low num vs (n + 5)).2 nums) ((h.mono (Nat.le_succ_of_le hln)).cons (one_cell (Nat.lt_succ_self _)))
      ((s5.by h.1 hb).cons fun r hr => by cases List.mem_singleton.mp hr; exact grow_at nums 0)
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
      .inl ⟨rfl, rfl, e3, quest_by (s8.by h.1 hb) p⟩, .no, .inl ⟨rfl, rfl, e1⟩, by_set e0 (both_by (one_by e0) nofun)
        (by_set e2 (both_by (both_by (one_by e1) nofun) (both_by nofun (one_by e0))) rfl)⟩,
      by_set e4 (both_by (one_by e1) nofun) ⟨rfl, e4, h2.same s7 (low_under l1 (h.mono (Nat.le_add_right n 5))), .no,
          .inl ⟨rfl, rfl, e5, e3⟩, h6⟩⟩))⟩
  | .ite c t k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := t) (k := k)
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro1, s2, h2⟩ := typed_names num t l1 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h.1 hb)
    have hl := low_le num t vs (n + 1)
    have hln := Nat.le_trans (Nat.le_succ n) hl
    have s3 := s1.trans s2 (Nat.le_succ n)
    obtain ⟨ro', s4, h4⟩ := typed_names num k l2 vs (t.low num vs (n + 1)).2 ro1 (h.mono hln) (s3.by h.1 hb)
    have s5 := s3.trans s4 hln
    have e0 : ro' n = .num := (s4.1 n (Nat.lt_of_lt_of_le hl (Nat.le_max_right _ _))).trans
      (s2.new (i := 0) (Nat.lt_succ_self n))
    exact ⟨ro', s5, test_by (s5.by h.1 hb) e0 (by exact ⟨rfl, e0, h2.same s4 (low_under l1 (h.mono (Nat.le_succ n))),
        h4⟩) c⟩
  | .alt c t e k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2, l3⟩ := l0.three (t := t) (e := e) (k := k)
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro1, s2, h2⟩ := typed_names num t l1 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h.1 hb)
    have hl := low_le num t vs (n + 1)
    have hln := Nat.le_trans (Nat.le_succ n) hl
    have s3 := s1.trans s2 (Nat.le_succ n)
    obtain ⟨ro2, s4, h4⟩ := typed_names num e l2 vs (t.low num vs (n + 1)).2 ro1 (h.mono hln) (s3.by h.1 hb)
    have hl2 := low_le num e vs (t.low num vs (n + 1)).2
    have s5 := s3.trans s4 hln
    obtain ⟨ro', s6, h6⟩ := typed_names num k l3 vs (e.low num vs (t.low num vs (n + 1)).2).2 ro2
      (h.mono (Nat.le_trans hln hl2)) (s5.by h.1 hb)
    have s7 := s5.trans s6 (Nat.le_trans hln hl2)
    have s8 := s4.trans s6 hl2
    have e0 : ro' n = .num := (s8.1 n (Nat.lt_of_lt_of_le hl (Nat.le_max_right _ _))).trans
      (s2.new (i := 0) (Nat.lt_succ_self n))
    exact ⟨ro', s7, test_by (s7.by h.1 hb) e0 (by exact ⟨rfl, e0, h2.same s8 (low_under l1 (h.mono (Nat.le_succ n))),
        h4.same s6 (low_under l2 (h.mono hln)), h6⟩) c⟩
  | .loop c invs m b k, l0, vs, n, ro, h, hb => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    have hnb : n ≤ n + invs.length + 1 + m.measureRegs := by omega
    obtain ⟨ro1, s2, h2⟩ := typed_names num b l1 vs (n + invs.length + 1 + m.measureRegs) (grow ro n nums) (h.mono hnb)
      (s1.by h.1 hb)
    have hl := low_le num b vs (n + invs.length + 1 + m.measureRegs)
    have hib := low_under l1 (h.mono hnb)
    rw [Body.low]
    dsimp only
    generalize b.low num vs (n + invs.length + 1 + m.measureRegs) = s at h2 hl hib ⊢
    have hln := Nat.le_trans hnb hl
    have s3 := s1.trans s2 hnb
    have s4 := grow_same (n := s.2) nums (s3.by h.1 hb).zero rfl fun _ => nofun
    have s5 := s3.trans s4 hln
    have hm : 1 ≤ m.measureRegs := by rw [Num.measureRegs]; split <;> omega
    obtain ⟨u, hu⟩ : ∃ u, (if b.ends then (KCode.done, s.2) else (assertAll vs s.2 invs (measureEnd vs m
        (n + invs.length + 1) (s.2 + invs.length) (c.test vs (n + invs.length) .done)),
        s.2 + invs.length + m.measureRegs)) = u := ⟨_, rfl⟩
    have hu2 : s.2 ≤ u.2 := by
      rw [← hu]; split
      · exact Nat.le_refl _
      · dsimp only; omega
    obtain ⟨ro', s6, h6⟩ := typed_names num k l2 vs u.2 (grow ro1 s.2 nums) (h.mono (Nat.le_trans hln hu2))
        (s5.by h.1 hb)
    have s7 := s4.trans s6 hu2
    have s8 := s3.trans s7 hln
    have hbv := s8.by h.1 hb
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
  | .more f on xs p b e k, l0, vs, n, ro, h, hb => by
    obtain ⟨m1, l4⟩ := l0
    have l1 : e.Names num K := ⟨fun x hx => m1 x (List.mem_append_left _ (List.mem_append_right _ hx)), l4⟩
    have l2 : k.Names num K := ⟨fun x hx => m1 x (List.mem_append_right _ hx), l4⟩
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
      have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
      obtain ⟨ro1, s2, h2⟩ := typed_names num e l1 vs (n + 3) (grow ro n nums) (h.mono (Nat.le_add_right n 3))
        (s1.by h.1 hb)
      have hl := low_le num e vs (n + 3)
      have hln := Nat.le_trans (Nat.le_add_right n 3) hl
      have s3 := s1.trans s2 (Nat.le_add_right n 3)
      obtain ⟨ro', s4, h4⟩ := typed_names num k l2 ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2 ro1
        ((h.mono hln).cons (one_cell (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) hl)))
        ((s3.by h.1 hb).cons fun r hr => by
          cases List.mem_singleton.mp hr
          exact s2.new (i := 0) (Nat.lt_add_of_pos_right (Nat.succ_pos 2)))
      have s5 := s3.trans s4 hln
      have hn' : ∀ i, i < 3 → ro' (n + i) = .num := fun i hi =>
        (s4.1 _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi n) hl) (Nat.le_max_right _ _))).trans
          (s2.new (Nat.add_lt_add_left hi n))
      have e0 : ro' n = .num := hn' 0 (Nat.succ_pos 2)
      have e1 : ro' (n + 1) = .num := hn' 1 (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
      have e2 : ro' (n + 2) = .num := hn' 2 (Nat.lt_succ_self 2)
      exact ⟨ro', s5, by_set e0 nofun (spawnLines_by e0 e1 (by_set e2 (both_by (one_by e1) nofun) ⟨rfl, e2,
        h2.same s4 (low_under l1 (h.mono (Nat.le_add_right n 3))), h4⟩))⟩
    | wait =>
      rcases xs with _ | ⟨j, _ | ⟨x, xs⟩⟩
      · exact other
      swap
      · exact other
      rw [Body.low]
      obtain ⟨ro', s1, h1⟩ := typed_names num k l2 vs n ro h hb
      exact ⟨ro', s1, .no, ⟨rfl, rfl, context_by (s1.by h.1 hb) j⟩, h1⟩
    | lock =>
      rcases xs with _ | ⟨j, _ | ⟨x, _ | ⟨y, xs⟩⟩⟩
      · exact other
      · exact other
      swap
      · exact other
      have l3 : b.Names num K :=
        ⟨fun x hx => m1 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))), l4⟩
      rw [Body.low]
      dsimp only
      have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
      have hv : Homes.Low K ((guarded j, .word (n + 1)) :: (j, .cell (num x)) :: vs) (n + 2) :=
        ((h.mono (Nat.le_add_right n 2)).cons fun _ hc => by cases hc).cons (one_cell (Nat.lt_succ_self _))
      obtain ⟨ro1, s2, h2⟩ := typed_names num b l3 _ (n + 2) (grow ro n nums) hv
        (((s1.by h.1 hb).cons fun _ hr => by cases hr).cons fun r hr => by
          cases List.mem_singleton.mp hr; exact grow_at nums 1)
      have hi := low_under l3 hv
      have hl := low_le num b ((guarded j, .word (n + 1)) :: (j, .cell (num x)) :: vs) (n + 2)
      generalize b.low num ((guarded j, .word (n + 1)) :: (j, .cell (num x)) :: vs) (n + 2) = s at h2 hi hl ⊢
      have hln : n ≤ s.2 := Nat.le_trans (Nat.le_add_right n 2) hl
      have s3 := s1.trans s2 (Nat.le_add_right n 2)
      have s4 := grow_same (n := s.2) nums (s3.by h.1 hb).zero rfl fun _ => nofun
      have s5 := s3.trans s4 hln
      obtain ⟨ro', s6, h6⟩ := typed_names num k l2 vs (s.2 + 1) (grow ro1 s.2 nums) (h.mono (Nat.le_succ_of_le hln))
        (s5.by h.1 hb)
      have s7 := s4.trans s6 (Nat.le_succ _)
      have hn' : ∀ i, i < 2 → ro' (n + i) = .num := fun i hi =>
        (s7.1 _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi n) hl) (Nat.le_max_right _ _))).trans
          (s2.new (Nat.add_lt_add_left hi n))
      have e0 : ro' n = .num := hn' 0 Nat.two_pos
      have e1 : ro' (n + 1) = .num := hn' 1 Nat.one_lt_two
      have e2 : ro' s.2 = .num := s6.new (i := 0) (Nat.lt_succ_self _)
      exact ⟨ro', s3.trans s7 hln, .no, ⟨rfl, rfl, trivial⟩, by_set e0 nofun ⟨.no, ⟨rfl, rfl, e1, e0⟩,
        Typed.app (by exact by_set e2 nofun ⟨.no, ⟨rfl, rfl, e2, e1⟩, .no, ⟨rfl, rfl, trivial⟩, h6⟩)
          (h2.same s7 hi)⟩⟩
    | _ => exact other
  | .assert c k, l0, vs, n, ro, h, hb => by
    have s1 := grow_same (n := n) nums hb.zero rfl fun _ => nofun
    obtain ⟨ro', s2, h2⟩ := typed_names num k l0 vs (n + 1) (grow ro n nums) (h.mono (Nat.le_succ n)) (s1.by h.1 hb)
    have s3 := s1.trans s2 (Nat.le_succ n)
    have e0 : ro' n = .num := s2.new (i := 0) (Nat.lt_succ_self n)
    exact ⟨ro', s3, test_by (s3.by h.1 hb) e0 (by exact ⟨.no, ⟨rfl, rfl, e0⟩, h2⟩) c⟩

/-- Those of a block without locks. -/
theorem typed_low (num : Numbers) (b : Body) (h : b.NoLock num) (vs : Homes) (n : Nat) (ro : Nat → Role)
    (hv : vs.Below n) (hb : Homes.By ro vs) : ∃ ro', Same n ro ro' ∧ By ro' .no (b.low num vs n).1 :=
  typed_names num (K := 0) b ⟨fun x hx => (by rw [h.1] at hx; cases hx),
    fun c l hl => (by rw [h.2.gifts c] at hl; cases hl), fun l hl => (by rw [h.2.drops] at hl; cases hl),
    fun l hl => (by rw [h.2.backs] at hl; cases hl)⟩ vs n ro ⟨hv, Nat.zero_le _⟩ hb

end Gabbro.Core.Lang.M0a.OnS
