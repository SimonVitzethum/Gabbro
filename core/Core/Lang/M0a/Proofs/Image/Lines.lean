module

public import Core.Lang.M0a.Proofs.Image.Inside

/-
  The lines of a body name only registers below its count of registers, and there are at least as many lines as
  registers.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {vs : Homes} {n N : Nat}

theorem below_nil : ∀ r ∈ ([] : List Nat), r < N := nofun
theorem below_cons {q : Nat} {l : List Nat} (hq : q < N) (h : ∀ r ∈ l, r < N) : ∀ r ∈ q :: l, r < N :=
  fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ hq) (h r)

/-- The lines of a block name no register from the next free one on. -/
theorem low_inside (num : Numbers) : ∀ b : Body, b.NoLock num → ∀ (vs : Homes) (n : Nat), vs.Below n →
    (b.low num vs n).1.Inside (max 1 (b.low num vs n).2)
  | .done, _, _, _, _ => trivial
  | .ret, l0, _, n, _ => by
    show (num.close n).Inside _
    rw [l0.2.close]
    exact ⟨nofun, trivial⟩
  | .letNum x _ _ e k, l0, vs, n, h => by
    have h1 := low_inside num k l0 ((x, .word n) :: vs) (n + 1)
      ((h.mono (Nat.le_succ n)).cons (one_cell (Nat.lt_succ_self n)))
    have h2 := low_le num k ((x, .word n) :: vs) (n + 1)
    exact ⟨by dsimp only [Body.low]; omega, num_below h (by dsimp only [Body.low]; omega) e, h1⟩
  | .setNum x e k, l0, vs, n, h => by
    have h2 := low_le num k vs n
    have h3 := word_within h x
    exact ⟨by dsimp only [Body.low]; omega, num_below h (by dsimp only [Body.low]; omega) e, low_inside num k l0 vs n h⟩
  | .letLoad x _ a e k, l0, vs, n, h => by
    have h1 := low_inside num k l0 ((x, .word (n + 1)) :: vs) (n + 2)
      ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _)))
    have h2 := low_le num k ((x, .word (n + 1)) :: vs) (n + 2)
    have h3 := handle_inside h a
    refine ⟨?_, num_below h ?_ e, below_cons ?_ (below_cons ?_ (below_cons ?_ below_nil)), h1⟩ <;>
      dsimp only [Body.low] <;> omega
  | .setLoad x a e k, l0, vs, n, h => by
    have h1 := low_inside num k l0 vs (n + 1) (h.mono (Nat.le_succ n))
    have h2 := low_le num k vs (n + 1)
    have h3 := handle_inside h a
    have h4 := word_within h x
    refine ⟨?_, num_below h ?_ e, below_cons ?_ (below_cons ?_ (below_cons ?_ below_nil)), h1⟩ <;>
      dsimp only [Body.low] <;> omega
  | .store a e f k, l0, vs, n, h => by
    have h1 := low_inside num k l0 vs (n + 2) (h.mono (Nat.le_add_right n 2))
    have h2 := low_le num k vs (n + 2)
    have h3 := handle_inside h a
    refine ⟨?_, num_below h ?_ e, ?_, num_below h ?_ f,
      below_cons ?_ (below_cons ?_ (below_cons ?_ below_nil)), h1⟩ <;> dsimp only [Body.low] <;> omega
  | .alloc a _ e b k, l0, vs, n, h => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    have h1 := low_inside num b l1 vs (n + 5) (h.mono (Nat.le_add_right n 5))
    have h2 := low_le num b vs (n + 5)
    have h3 : Homes.Below ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2 :=
      (h.mono (by omega)).cons fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · dsimp only
          omega
        · rw [List.mem_singleton.mp hc]
          dsimp only
          omega
    have h4 := low_inside num k l2 _ _ h3
    have h5 := low_le num k ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2
    refine ⟨?_, num_below h ?_ e, ?_, below_cons ?_ (below_cons ?_ below_nil),
      below_cons ?_ (below_cons ?_ (below_cons ?_ below_nil)), ?_, below_cons ?_ below_nil, ?_, h1.mono ?_, h4⟩ <;>
      dsimp only [Body.low] <;> omega
  | .free a k, l0, vs, n, h => by
    have h2 := low_le num k vs n
    have h3 := handle_inside h a
    exact ⟨below_cons (by dsimp only [Body.low]; omega) below_nil, low_inside num k l0 vs n h⟩
  | .send _ e k, l0, vs, n, h => by
    have h1 := low_inside num k l0 vs (n + 2) (h.mono (Nat.le_add_right n 2))
    have h2 := low_le num k vs (n + 2)
    refine ⟨?_, num_below h ?_ e, ?_, below_nil, below_cons ?_ (below_cons ?_ below_nil), h1⟩ <;>
      dsimp only [Body.low] <;> omega
  | .ask p _ e k, l0, vs, n, h => by
    have h1 := low_inside num k l0 ((p, .ans (n + 1)) :: vs) (n + 2)
      ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _)))
    have h2 := low_le num k ((p, .ans (n + 1)) :: vs) (n + 2)
    refine ⟨?_, num_below h ?_ e, ?_, below_nil, below_cons ?_ (below_cons ?_ below_nil), below_cons ?_ below_nil,
      h1⟩ <;> dsimp only [Body.low] <;> omega
  | .poll x _ p _ b k, l0, vs, n, h => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    have h1 := low_inside num b l1 vs (n + 5) (h.mono (Nat.le_add_right n 5))
    have h2 := low_le num b vs (n + 5)
    have h4 := low_inside num k l2 ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)
      ((h.mono (by omega)).cons (one_cell (Nat.lt_succ_self _)))
    have h5 := low_le num k ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)
    have h3 := quest_inside h p
    refine ⟨?_, below_nil, ?_, below_nil, ?_, below_nil, ?_, ⟨below_cons ?_ (below_cons ?_ below_nil),
      below_cons ?_ (below_cons ?_ below_nil), ?_, below_cons ?_ below_nil, ?_, below_cons ?_ (below_cons ?_ below_nil),
      trivial⟩, ?_, below_cons ?_ below_nil, ?_, h1.mono ?_, below_cons ?_ (below_cons ?_ below_nil), h4⟩ <;>
      dsimp only [Body.low] <;> omega
  | .ite c t k, l0, vs, n, h => by
    obtain ⟨l1, l2⟩ := l0.two (b := t) (k := k)
    have h1 := low_inside num t l1 vs (n + 1) (h.mono (Nat.le_succ n))
    have h2 := low_le num t vs (n + 1)
    have h3 := low_inside num k l2 vs (t.low num vs (n + 1)).2 (h.mono (by omega))
    have h4 := low_le num k vs (t.low num vs (n + 1)).2
    exact test_inside h (by dsimp only [Body.low]; omega) (by dsimp only [Body.low]; omega)
      (by exact ⟨by dsimp only [Body.low]; omega, h1.mono (by dsimp only [Body.low]; omega), h3⟩) c
  | .alt c t e k, l0, vs, n, h => by
    obtain ⟨l1, l2, l3⟩ := l0.three (t := t) (e := e) (k := k)
    have h1 := low_inside num t l1 vs (n + 1) (h.mono (Nat.le_succ n))
    have h2 := low_le num t vs (n + 1)
    have h3 := low_inside num e l2 vs (t.low num vs (n + 1)).2 (h.mono (by omega))
    have h4 := low_le num e vs (t.low num vs (n + 1)).2
    have h5 := low_inside num k l3 vs (e.low num vs (t.low num vs (n + 1)).2).2 (h.mono (by omega))
    have h6 := low_le num k vs (e.low num vs (t.low num vs (n + 1)).2).2
    exact test_inside h (by dsimp only [Body.low]; omega) (by dsimp only [Body.low]; omega)
      (by exact ⟨by dsimp only [Body.low]; omega, h1.mono (by dsimp only [Body.low]; omega),
        h3.mono (by dsimp only [Body.low]; omega), h5⟩) c
  | .loop c invs m b k, l0, vs, n, h => by
    obtain ⟨l1, l2⟩ := l0.two (b := b) (k := k)
    have h1 := low_inside num b l1 vs (n + invs.length + 1 + m.measureRegs) (h.mono (by omega))
    have h2 := low_le num b vs (n + invs.length + 1 + m.measureRegs)
    rw [Body.low]
    dsimp only
    generalize b.low num vs (n + invs.length + 1 + m.measureRegs) = s at h1 h2 ⊢
    have h5 : ∃ u, (if b.ends then (KCode.done, s.2) else (assertAll vs s.2 invs (measureEnd vs m (n + invs.length + 1)
        (s.2 + invs.length) (c.test vs (n + invs.length) .done)), s.2 + invs.length + m.measureRegs)) = u ∧
        s.2 ≤ u.2 ∧ ∀ N, max 1 u.2 ≤ N → u.1.Inside N := by
      refine ⟨_, rfl, ?_⟩
      split
      · exact ⟨Nat.le_refl _, fun _ _ => trivial⟩
      · refine ⟨by dsimp only; omega, fun N hN => ?_⟩
        dsimp only at hN
        have h4 : (c.test vs (n + invs.length) .done).Inside N :=
          test_inside h (by omega) (by omega) (by exact trivial) c
        exact assertAll_inside h (by omega) (measureEnd_inside h (by omega) h4 m (by omega) (by omega)) invs s.2
          (by omega)
    obtain ⟨u, hu, h6, h7⟩ := h5
    rw [hu]
    have h8 := low_inside num k l2 vs u.2 (h.mono (by omega))
    have h9 := low_le num k vs u.2
    have h10 := (h7 (max 1 (k.low num vs u.2).2) (by omega)).app (h1.mono (by omega))
    exact assertAll_inside h (by omega) (test_inside h (by omega) (by omega)
      (by exact ⟨by omega, measureStart_inside h (by omega) h10 m (by omega), h8⟩) c) invs n (by omega)
  | .more f on xs _ _ e k, l0, vs, n, h => by
    obtain ⟨m1, l4⟩ := l0
    obtain ⟨m2, l2⟩ := List.append_eq_nil_iff.mp m1
    obtain ⟨m3, l1⟩ := List.append_eq_nil_iff.mp m2
    have l1 : e.NoLock num := ⟨l1, l4⟩
    have l2 : k.NoLock num := ⟨l2, l4⟩
    clear m1 m2
    unfold Body.low
    split
    · rename_i j _ _
      have h1 := low_inside num e l1 vs (n + 3) (h.mono (Nat.le_add_right n 3))
      have h2 := low_le num e vs (n + 3)
      have h3 := low_inside num k l2 ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2
        ((h.mono (by omega)).cons (one_cell (by omega)))
      have h4 := low_le num k ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2
      dsimp only
      rw [spawnLines_bare (l4.gifts _)]
      refine ⟨?_, below_nil, below_cons ?_ (below_cons ?_ below_nil), ?_, below_cons ?_ below_nil, ?_, h1.mono ?_, h3⟩
          <;>
        first | omega | (dsimp only; omega)
    · rename_i j _
      have h1 := low_le num k vs n
      have h2 := context_inside h j
      exact ⟨below_cons (by dsimp only; omega) below_nil, low_inside num k l2 vs n h⟩
    · cases (List.append_eq_nil_iff.mp m3).1
    · exact ⟨below_nil, trivial⟩
  | .assert c k, l0, vs, n, h => by
    have h1 := low_inside num k l0 vs (n + 1) (h.mono (Nat.le_succ n))
    have h2 := low_le num k vs (n + 1)
    exact test_inside h (by dsimp only [Body.low]; omega) (by dsimp only [Body.low]; omega)
      (by exact ⟨below_cons (by dsimp only [Body.low]; omega) below_nil, h1⟩) c

/-- The number of lines of the end of a pass. -/
theorem test_lines (r : Nat) (k : KCode) (c : Cond) : k.lines.length < (c.test vs r k).lines.length := by
  have more : ∀ cs : List Cmp, k.lines.length ≤ (testMore vs r k cs).lines.length := fun cs => by
    induction cs with
    | nil => exact Nat.le_refl _
    | cons c cs ih =>
      simp only [testMore, KCode.lines, List.length_cons, List.length_append]
      omega
  exact Nat.lt_succ_of_le (more _)

theorem assertAll_lines (k : KCode) : ∀ (cs : List Cond) (m : Nat),
    cs.length + k.lines.length ≤ (assertAll vs m cs k).lines.length
  | [], _ => by rw [List.length_nil, Nat.zero_add]; exact Nat.le_refl _
  | c :: cs, m => by
    have h1 := assertAll_lines k cs (m + 1)
    have h2 := test_lines (vs := vs) m (.atom (.assert m) (assertAll vs (m + 1) cs k)) c
    simp only [KCode.lines, List.length_cons] at h2
    rw [assertAll, List.length_cons]
    omega

theorem measureStart_lines (m : Num) (y : Nat) (k : KCode) :
    m.measureRegs + k.lines.length ≤ (measureStart vs m y k).lines.length := by
  rw [measureStart, Num.measureRegs]
  split <;> rename_i he <;> rw [he] <;> simp only [KCode.lines, List.length_cons] <;> omega

theorem measureEnd_lines (m : Num) (y z : Nat) (k : KCode) :
    m.measureRegs + k.lines.length ≤ (measureEnd vs m y z k).lines.length := by
  rw [measureEnd, Num.measureRegs]
  split <;> rename_i he <;> rw [he] <;> simp only [KCode.lines, List.length_cons] <;> omega

theorem app_lines (b : KCode) : ∀ a : KCode, (a.app b).lines = a.lines ++ b.lines
  | .done => rfl
  | .set _ _ k | .atom _ k => congrArg (_ :: ·) (app_lines b k)
  | .cond _ _ k | .loop _ _ k => by
    simp only [KCode.app, KCode.lines, app_lines b k, List.append_assoc, List.cons_append]
  | .alt _ _ _ k => by
    simp only [KCode.app, KCode.lines, app_lines b k, List.append_assoc, List.cons_append]

theorem spawnLines_lines (num : Numbers) (c n : Nat) (h : (Extra.spawn (n + 1) n 0).on = true) (k : KCode) :
    k.lines.length < (spawnLines num c n h k).lines.length := by
  unfold spawnLines
  split <;> simp only [KCode.lines, List.length_cons, List.length_append] <;> omega

/-- There are at least as many lines as registers. -/
theorem low_lines (num : Numbers) : ∀ (b : Body) (vs : Homes) (n : Nat),
    (b.low num vs n).2 ≤ n + (b.low num vs n).1.lines.length
  | .done, _, n => Nat.le_add_right n _
  | .ret, _, n => by
    show num.past n ≤ n + (num.close n).lines.length
    have h : 0 < (num.close n).lines.length := close_ind (Q := fun k => 0 < k.lines.length) (Nat.succ_pos _)
      (fun _ _ _ => Nat.succ_pos _) (fun _ _ _ _ => Nat.succ_pos _) fun _ _ _ _ => Nat.succ_pos _
    rw [Numbers.past]
    split <;> omega
  | .letNum x _ _ _ k, vs, n => by
    have := low_lines num k ((x, .word n) :: vs) (n + 1)
    simp only [Body.low, KCode.lines, List.length_cons]
    omega
  | .setNum _ _ k, vs, n | .free _ k, vs, n => by
    have := low_lines num k vs n
    simp only [Body.low, KCode.lines, List.length_cons]
    omega
  | .letLoad x _ _ _ k, vs, n => by
    have := low_lines num k ((x, .word (n + 1)) :: vs) (n + 2)
    simp only [Body.low, KCode.lines, List.length_cons]
    omega
  | .setLoad _ _ _ k, vs, n => by
    have := low_lines num k vs (n + 1)
    simp only [Body.low, KCode.lines, List.length_cons]
    omega
  | .store _ _ _ k, vs, n | .send _ _ k, vs, n => by
    have := low_lines num k vs (n + 2)
    simp only [Body.low, KCode.lines, List.length_cons]
    omega
  | .ask p _ _ k, vs, n => by
    have := low_lines num k ((p, .ans (n + 1)) :: vs) (n + 2)
    simp only [Body.low, KCode.lines, List.length_cons]
    omega
  | .alloc a _ _ b k, vs, n => by
    have h1 := low_lines num b vs (n + 5)
    have h2 := low_lines num k ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2
    simp only [Body.low, KCode.lines, List.length_cons, List.length_append, List.cons_append]
    omega
  | .poll x _ p i b k, vs, n => by
    have h1 := low_lines num b vs (n + 5)
    have h2 := low_lines num k ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)
    simp only [Body.low, looks, KCode.lines, List.length_cons, List.length_append, List.cons_append, List.length_nil]
    omega
  | .ite c t k, vs, n => by
    have h1 := low_lines num t vs (n + 1)
    have h2 := low_lines num k vs (t.low num vs (n + 1)).2
    have h3 := test_lines (vs := vs) n (.cond n (t.low num vs (n + 1)).1 (k.low num vs (t.low num vs (n + 1)).2).1) c
    simp only [KCode.lines, List.length_cons, List.length_append, List.cons_append] at h3
    simp only [Body.low]
    omega
  | .alt c t e k, vs, n => by
    have h1 := low_lines num t vs (n + 1)
    have h2 := low_lines num e vs (t.low num vs (n + 1)).2
    have h4 := low_lines num k vs (e.low num vs (t.low num vs (n + 1)).2).2
    have h3 := test_lines (vs := vs) n (.alt n (t.low num vs (n + 1)).1 (e.low num vs (t.low num vs (n + 1)).2).1
      (k.low num vs (e.low num vs (t.low num vs (n + 1)).2).2).1) c
    simp only [KCode.lines, List.length_cons, List.length_append, List.cons_append] at h3
    simp only [Body.low]
    omega
  | .more f on xs _ b e k, vs, n => by
    unfold Body.low
    split
    · rename_i j _ _
      have h1 := low_lines num e vs (n + 3)
      have h2 := low_lines num k ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2
      have h3 := spawnLines_lines num (num j) n (by assumption) (.set (n + 2) (KExpr.reg (n + 1)).isZero (.cond (n + 2)
        (e.low num vs (n + 3)).1 (k.low num ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2).1))
      simp only [KCode.lines, List.length_cons, List.length_append, List.cons_append] at h3 ⊢
      omega
    · have h1 := low_lines num k vs n
      simp only [KCode.lines, List.length_cons]
      omega
    · rename_i z x _
      have h1 := low_lines num b ((guarded z, .word (n + 1)) :: (z, .cell (num x)) :: vs) (n + 2)
      have h2 := low_lines num k vs ((b.low num ((guarded z, .word (n + 1)) :: (z, .cell (num x)) :: vs) (n + 2)).2 + 1)
      simp only [KCode.lines, app_lines, List.length_cons, List.length_append]
      omega
    · exact Nat.le_add_right n _
  | .assert c k, vs, n => by
    have h1 := low_lines num k vs (n + 1)
    have h3 := test_lines (vs := vs) n (.atom (.assert n) (k.low num vs (n + 1)).1) c
    simp only [KCode.lines, List.length_cons] at h3
    simp only [Body.low]
    omega
  | .loop c invs m b k, vs, n => by
    have h1 := low_lines num b vs (n + invs.length + 1 + m.measureRegs)
    rw [Body.low]
    dsimp only
    generalize b.low num vs (n + invs.length + 1 + m.measureRegs) = s at h1 ⊢
    have h5 : ∃ u, (if b.ends then (KCode.done, s.2) else (assertAll vs s.2 invs (measureEnd vs m (n + invs.length + 1)
        (s.2 + invs.length) (c.test vs (n + invs.length) .done)), s.2 + invs.length + m.measureRegs)) = u ∧
        u.2 ≤ s.2 + u.1.lines.length := by
      refine ⟨_, rfl, ?_⟩
      split
      · exact Nat.le_add_right _ _
      · have h2 := assertAll_lines (vs := vs) (measureEnd vs m (n + invs.length + 1)
          (s.2 + invs.length) (c.test vs (n + invs.length) .done)) invs s.2
        have h3 := measureEnd_lines (vs := vs) m (n + invs.length + 1) (s.2 + invs.length)
          (c.test vs (n + invs.length) .done)
        dsimp only
        omega
    obtain ⟨u, hu, h6⟩ := h5
    rw [hu]
    have h7 := low_lines num k vs u.2
    generalize k.low num vs u.2 = q at h7 ⊢
    have h8 := measureStart_lines (vs := vs) m (n + invs.length + 1) (s.1.app u.1)
    have h9 := test_lines (vs := vs) (n + invs.length) (.loop (n + invs.length)
      (measureStart vs m (n + invs.length + 1) (s.1.app u.1)) q.1) c
    have h10 := assertAll_lines (vs := vs) (c.test vs (n + invs.length) (.loop (n + invs.length)
      (measureStart vs m (n + invs.length + 1) (s.1.app u.1)) q.1)) invs n
    rw [app_lines, List.length_append] at h8
    simp only [KCode.lines, List.length_cons, List.length_append, List.cons_append] at h9
    omega

end Gabbro.Core.Lang.M0a
