module

public import Core.Lang.M0a.Proofs.Sound.Loop

/-
  The memory limit of a program counts a word for every register of its text and one for every `(` open at one place:
  the text writes no register behind the counted ones, and no line opens more. That the arrays keep within the `memory`
  of the domain is `Prog.Ok.within`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The registers a line writes, those for messages too. -/
def Atom.targets : Atom → List Nat
  | .load x _ _ | .present x _ | .payload x _ | .take x _ => [x]
  | .allocS a s _ => [a, s]
  | .store .. | .free _ | .send .. | .ask _ | .assert _ | .stop => []
  | .more x h => absurd h x.off

/-- Every register the lines write lies below `N`. -/
def KCode.Within (N : Nat) : KCode → Prop
  | .done => True
  | .set r _ k => r < N ∧ k.Within N
  | .atom a k => (∀ r ∈ a.targets, r < N) ∧ k.Within N
  | .cond _ t k | .loop _ t k => t.Within N ∧ k.Within N
  | .alt _ t e k => t.Within N ∧ e.Within N ∧ k.Within N

variable {N M n : Nat} {vs : Homes} {k t : KCode} {x : Name}

theorem KCode.Within.mono (hn : N ≤ M) : ∀ {k : KCode}, k.Within N → k.Within M
  | .done, _ => trivial
  | .set _ _ _, h => ⟨Nat.lt_of_lt_of_le h.1 hn, h.2.mono hn⟩
  | .atom _ _, h => ⟨fun r hr => Nat.lt_of_lt_of_le (h.1 r hr) hn, h.2.mono hn⟩
  | .cond _ _ _, h | .loop _ _ _, h => ⟨h.1.mono hn, h.2.mono hn⟩
  | .alt _ _ _ _, h => ⟨h.1.mono hn, h.2.1.mono hn, h.2.2.mono hn⟩

theorem KCode.Within.app (ht : t.Within N) : ∀ {k : KCode}, k.Within N → (k.app t).Within N
  | .done, _ => ht
  | .set _ _ _, h | .atom _ _, h | .cond _ _ _, h | .loop _ _ _, h => ⟨h.1, KCode.Within.app ht h.2⟩
  | .alt _ _ _ _, h => ⟨h.1, h.2.1, KCode.Within.app ht h.2.2⟩

theorem test_within {r : Nat} (hr : r < N) (hk : k.Within N) (c : Cond) : (c.test vs r k).Within N := by
  have more : ∀ cs : List Cmp, (testMore vs r k cs).Within N := fun cs => by
    induction cs with
    | nil => exact hk
    | cons c cs ih => exact ⟨⟨hr, trivial⟩, ih⟩
  exact ⟨hr, more _⟩

theorem assertAll_within (hk : k.Within N) : ∀ (cs : List Cond) (n : Nat), n + cs.length ≤ N →
    (assertAll vs n cs k).Within N
  | [], _, _ => hk
  | c :: cs, n, h => by
    rw [List.length_cons] at h
    exact test_within (by omega) (by exact ⟨nofun, assertAll_within hk cs (n + 1) (by omega)⟩) c

theorem word_within (h : vs.Below n) (x : Name) : vs.word x < max 1 n := by
  rw [Homes.word]
  split
  · rename_i r hr
    rw [Homes.find, Option.map_eq_some_iff] at hr
    obtain ⟨v, hv, he⟩ := hr
    have := h v (List.mem_of_find?_eq_some hv) (false, r) (by rw [he]; exact List.mem_cons_self)
    exact Nat.lt_of_lt_of_le this (Nat.le_max_right _ _)
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

theorem Homes.Below.cons {o : Home} (h : vs.Below n) (ho : ∀ c ∈ o.cells, c.2 < n) : Homes.Below ((x, o) :: vs) n :=
  fun v hv => (List.mem_cons.mp hv).elim (fun he => he ▸ ho) (h v)

theorem one_cell {b : Bool} {r : Nat} (h : r < n) : ∀ c ∈ [(b, r)], c.2 < n := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact h

/-- The lines of a block write no register from the next free one on. -/
theorem low_within (num : Name → Nat) : ∀ (b : Body) (vs : Homes) (n : Nat), vs.Below n →
    (b.low num vs n).1.Within (max 1 (b.low num vs n).2)
  | .done, _, _, _ => trivial
  | .ret, _, _, _ => ⟨nofun, trivial⟩
  | .letNum x _ _ _ k, vs, n, h => by
    have h1 := low_within num k ((x, .word n) :: vs) (n + 1) ((h.mono (Nat.le_succ n)).cons (one_cell (Nat.lt_succ_self n)))
    have h2 := low_le num k ((x, .word n) :: vs) (n + 1)
    exact ⟨by dsimp only [Body.low]; omega, h1⟩
  | .setNum x _ k, vs, n, h => by
    have h2 := low_le num k vs n
    have h3 := word_within h x
    exact ⟨by dsimp only [Body.low]; omega, low_within num k vs n h⟩
  | .letLoad x _ _ _ k, vs, n, h => by
    have h1 := low_within num k ((x, .word (n + 1)) :: vs) (n + 2)
      ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _)))
    have h2 := low_le num k ((x, .word (n + 1)) :: vs) (n + 2)
    exact ⟨by dsimp only [Body.low]; omega, fun r hr => by
      rw [List.mem_singleton.mp hr]
      dsimp only [Body.low]
      omega, h1⟩
  | .setLoad x _ _ k, vs, n, h => by
    have h2 := low_le num k vs (n + 1)
    have h3 := word_within h x
    exact ⟨by dsimp only [Body.low]; omega, fun r hr => by
      rw [List.mem_singleton.mp hr]
      dsimp only [Body.low]
      omega, low_within num k vs (n + 1) (h.mono (Nat.le_succ n))⟩
  | .store _ _ _ k, vs, n, h => by
    have h2 := low_le num k vs (n + 2)
    exact ⟨by dsimp only [Body.low]; omega, by dsimp only [Body.low]; omega, nofun,
      low_within num k vs (n + 2) (h.mono (Nat.le_add_right n 2))⟩
  | .alloc a _ _ b k, vs, n, h => by
    have h1 := low_within num b vs (n + 5) (h.mono (Nat.le_add_right n 5))
    have h2 := low_le num b vs (n + 5)
    have h3 : Homes.Below ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2 :=
      (h.mono (by omega)).cons fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · dsimp only
          omega
        · rw [List.mem_singleton.mp hc]
          dsimp only
          omega
    have h4 := low_within num k _ _ h3
    have h5 := low_le num k ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2
    refine ⟨by dsimp only [Body.low]; omega, by dsimp only [Body.low]; omega, fun r hr => ?_,
      by dsimp only [Body.low]; omega, h1.mono (by dsimp only [Body.low]; omega), h4⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · dsimp only [Body.low]
      omega
    · rw [List.mem_singleton.mp hr]
      dsimp only [Body.low]
      omega
  | .free _ k, vs, n, h => ⟨nofun, low_within num k vs n h⟩
  | .send _ _ k, vs, n, h => by
    have h2 := low_le num k vs (n + 2)
    exact ⟨by dsimp only [Body.low]; omega, by dsimp only [Body.low]; omega, nofun,
      low_within num k vs (n + 2) (h.mono (Nat.le_add_right n 2))⟩
  | .ask p _ _ k, vs, n, h => by
    have h2 := low_le num k ((p, .ans (n + 1)) :: vs) (n + 2)
    exact ⟨by dsimp only [Body.low]; omega, by dsimp only [Body.low]; omega, nofun, nofun,
      low_within num k _ (n + 2) ((h.mono (Nat.le_add_right n 2)).cons (one_cell (Nat.lt_succ_self _)))⟩
  | .poll x _ _ _ b k, vs, n, h => by
    have h1 := low_within num b vs (n + 5) (h.mono (Nat.le_add_right n 5))
    have h2 := low_le num b vs (n + 5)
    have h4 := low_within num k ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)
      ((h.mono (by omega)).cons (one_cell (Nat.lt_succ_self _)))
    have h5 := low_le num k ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)
    have h6 : ∀ {q r : Nat}, q < n + 5 ∨ q = (b.low num vs (n + 5)).2 → r ∈ [q] →
        r < max 1 (k.low num ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)).2 :=
      fun hq hr => by
        rw [List.mem_singleton.mp hr]
        omega
    have h7 : ∀ {q : Nat}, q < n + 5 →
        q < max 1 (k.low num ((x, .word (b.low num vs (n + 5)).2) :: vs) ((b.low num vs (n + 5)).2 + 1)).2 :=
      fun hq => h6 (.inl hq) List.mem_cons_self
    exact ⟨h7 (by omega), h7 (by omega), h7 (by omega),
      ⟨fun _ => h6 (.inl (by omega)), fun _ => h6 (.inl (by omega)), h7 (by omega), h7 (by omega), trivial⟩,
      h7 (by omega), h1.mono (by dsimp only [Body.low]; omega), fun _ => h6 (.inr rfl), h4⟩
  | .ite c t k, vs, n, h => by
    have h1 := low_within num t vs (n + 1) (h.mono (Nat.le_succ n))
    have h2 := low_le num t vs (n + 1)
    have h3 := low_within num k vs (t.low num vs (n + 1)).2 (h.mono (by omega))
    have h4 := low_le num k vs (t.low num vs (n + 1)).2
    exact test_within (by dsimp only [Body.low]; omega) (by exact ⟨h1.mono (by dsimp only [Body.low]; omega), h3⟩) c
  | .alt c t e k, vs, n, h => by
    have h1 := low_within num t vs (n + 1) (h.mono (Nat.le_succ n))
    have h2 := low_le num t vs (n + 1)
    have h3 := low_within num e vs (t.low num vs (n + 1)).2 (h.mono (by omega))
    have h4 := low_le num e vs (t.low num vs (n + 1)).2
    have h5 := low_within num k vs (e.low num vs (t.low num vs (n + 1)).2).2 (h.mono (by omega))
    have h6 := low_le num k vs (e.low num vs (t.low num vs (n + 1)).2).2
    exact test_within (by dsimp only [Body.low]; omega)
      (by exact ⟨h1.mono (by dsimp only [Body.low]; omega), h3.mono (by dsimp only [Body.low]; omega), h5⟩) c
  | .loop c invs m b k, vs, n, h => by
    have h1 := low_within num b vs (n + invs.length + 1 + m.measureRegs) (h.mono (by omega))
    have h2 := low_le num b vs (n + invs.length + 1 + m.measureRegs)
    have hm : 1 ≤ m.measureRegs ∧ (m.measure.2 ≠ none → m.measureRegs = 2) := by
      rw [Num.measureRegs]
      cases m.measure.2 with
      | none => exact ⟨Nat.le_refl 1, fun h => absurd rfl h⟩
      | some => exact ⟨Nat.le_succ 1, fun _ => rfl⟩
    rw [Body.low]
    dsimp only
    generalize b.low num vs (n + invs.length + 1 + m.measureRegs) = s at h1 h2 ⊢
    -- the end of a pass
    have h3 : ∀ N, s.2 + invs.length + m.measureRegs ≤ N → (assertAll vs s.2 invs (measureEnd vs m (n + invs.length + 1)
        (s.2 + invs.length) (c.test vs (n + invs.length) .done))).Within N := fun N hN => by
      have h4 : (c.test vs (n + invs.length) .done).Within N := test_within (by omega) (by exact trivial) c
      refine assertAll_within ?_ invs s.2 (by omega)
      rw [measureEnd]
      split
      · exact ⟨by omega, nofun, h4⟩
      · rename_i he
        have := hm.2 (by rw [he]; exact nofun)
        exact ⟨by omega, nofun, by omega, nofun, h4⟩
    have h5 : ∃ u, (if b.ends then (KCode.done, s.2) else (assertAll vs s.2 invs (measureEnd vs m (n + invs.length + 1)
        (s.2 + invs.length) (c.test vs (n + invs.length) .done)), s.2 + invs.length + m.measureRegs)) = u ∧
        s.2 ≤ u.2 ∧ ∀ N, u.2 ≤ N → u.1.Within N := by
      refine ⟨_, rfl, ?_⟩
      split
      · exact ⟨Nat.le_refl _, fun _ _ => trivial⟩
      · exact ⟨by dsimp only; omega, h3⟩
    obtain ⟨u, hu, h6, h7⟩ := h5
    rw [hu]
    have h8 := low_within num k vs u.2 (h.mono (by omega))
    have h9 := low_le num k vs u.2
    have h10 := (h7 (max 1 (k.low num vs u.2).2) (by omega)).app (h1.mono (by omega))
    have h11 : (measureStart vs m (n + invs.length + 1) (s.1.app u.1)).Within (max 1 (k.low num vs u.2).2) := by
      rw [measureStart]
      refine ⟨by omega, ?_⟩
      split
      · exact h10
      · rename_i he
        have := hm.2 (by rw [he]; exact nofun)
        exact ⟨by omega, h10⟩
    exact assertAll_within (test_within (by omega) (by exact ⟨h11, h8⟩) c) invs n (by omega)
  | .more f on _ _ _ _ _, _, _, _ => (f.off on).elim
  | .assert c k, vs, n, h => by
    have h2 := low_le num k vs (n + 1)
    exact test_within (by dsimp only [Body.low]; omega)
      (by exact ⟨nofun, low_within num k vs (n + 1) (h.mono (Nat.le_succ n))⟩) c

theorem foldl_max : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨Nat.le_refl a, nofun⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_max l (max a y)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

/-- The memory limit is right: it is a word, and there is room in it for the pages of the living arrays at every
    moment of every run, and for pages with a word for every register the text writes and one for every `(` open at a
    place of any line. -/
theorem Prog.Ok.limitRight {p : Prog} (hp : p.Ok) :
    p.limit < 2 ^ 64 ∧ p.limit = p.decls.memory + wholePages (p.lowBody.2 + p.code.depth) ∧
      (∀ tr s, p.Runs p.number tr (.cut s) → s.held ≤ p.decls.memory) ∧
      p.code.Within (max 1 p.lowBody.2) ∧ ∀ l ∈ p.code.lines, l.depth ≤ p.code.depth :=
  ⟨hp.limit, rfl, fun _ _ h => hp.within h,
    KCode.Within.app (by exact ⟨nofun, trivial⟩) (low_within p.number p.body [] 0 nofun),
    fun l hl => (foldl_max _ 0).2 _ (List.mem_map_of_mem hl)⟩

end Gabbro.Core.Lang.M0a
