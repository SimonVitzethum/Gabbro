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
  | .more x _ => x.puts.map Prod.snd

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

theorem spawnLines_within {num : Numbers} {c : Nat} {h : (Extra.spawn (n + 1) n 0).on = true} (hn : n + 1 < N)
    (hk : k.Within N) : (spawnLines num c n h k).Within N := by
  have shares : ∀ ls : List Nat, (shareAll n ls).Within N := by
    intro ls
    induction ls with
    | nil => exact trivial
    | cons l ls ih => exact ⟨nofun, ih⟩
  have h1 : ∀ r ∈ (Atom.more (.spawn (n + 1) n 0) h).targets, r < N := fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact hn
  unfold spawnLines
  split
  · exact ⟨h1, hk⟩
  · exact ⟨nofun, h1, shares _, nofun, hk⟩

/-- The lines of a block write no register from the next free one on. -/
theorem low_within (num : Numbers) : ∀ (b : Body) (vs : Homes) (n : Nat), vs.Below n →
    (b.low num vs n).1.Within (max 1 (b.low num vs n).2)
  | .done, _, _, _ => trivial
  | .ret, _, n, _ => close_ind (Q := KCode.Within _) ⟨nofun, trivial⟩
    (fun h _ hk => ⟨Nat.lt_of_lt_of_le (past_lt h n) (Nat.le_max_right _ _), hk⟩)
    (fun _ _ _ hk => ⟨nofun, nofun, nofun, hk⟩) fun _ _ _ hk => ⟨nofun, hk⟩
  | .letNum x _ _ _ k, vs, n, h => by
    have h1 := low_within num k ((x, .word n) :: vs) (n + 1) ((h.mono (Nat.le_succ n)).cons
        (one_cell (Nat.lt_succ_self n)))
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
  | .more f on xs es b e k, vs, n, h => by
    unfold Body.low
    split
    · rename_i j _ _
      have h1 := low_within num e vs (n + 3) (h.mono (Nat.le_add_right n 3))
      have h2 := low_le num e vs (n + 3)
      have h3 := low_within num k ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2 ((h.mono (by omega)).cons fun c hc => by
        rw [List.mem_singleton.mp hc]
        dsimp only
        omega)
      have h4 := low_le num k ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2
      exact ⟨by dsimp only; omega, spawnLines_within (by dsimp only; omega) (by
        exact ⟨by dsimp only; omega, h1.mono (by dsimp only; omega), h3⟩)⟩
    · exact ⟨nofun, low_within num k vs n h⟩
    · rename_i z x _
      have h1 := low_within num b ((guarded z, .word (n + 1)) :: (z, .cell (num x)) :: vs) (n + 2)
        (((h.mono (Nat.le_add_right n 2)).cons fun _ hc => by cases hc).cons (one_cell (Nat.lt_succ_self _)))
      have h2 := low_le num b ((guarded z, .word (n + 1)) :: (z, .cell (num x)) :: vs) (n + 2)
      generalize b.low num ((guarded z, .word (n + 1)) :: (z, .cell (num x)) :: vs) (n + 2) = s at h1 h2 ⊢
      have h3 := low_within num k vs (s.2 + 1) (h.mono (by omega))
      have h4 := low_le num k vs (s.2 + 1)
      exact ⟨nofun, by dsimp only; omega, fun r hr => by rw [List.mem_singleton.mp hr]; dsimp only; omega,
        KCode.Within.app (by exact ⟨by dsimp only; omega, nofun, nofun, h3⟩) (h1.mono (by dsimp only; omega))⟩
    · exact ⟨nofun, trivial⟩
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

theorem sum_scale {α : Type} (m : Nat) (f : α → Nat) : ∀ l : List α, (l.map fun a => m * f a).sum = m * (l.map f).sum
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, sum_scale m f l, Nat.mul_add]

section lead

variable {ls : List Nat}

theorem lineOf_within {x : Extra} (h : ∀ r ∈ x.puts.map Prod.snd, r < N) (hk : k.Within N) : (lineOf x k).Within N := by
  unfold lineOf
  split
  · exact ⟨h, hk⟩
  · exact hk

theorem requireAll_within (hk : k.Within N) : ∀ {ls : List Nat}, (requireAll ls k).Within N
  | [] => hk
  | n :: _ => lineOf_within (x := .require n) (fun _ h => by cases h) (requireAll_within hk)

theorem openLines_within {point : Name → Nat} (hk : k.Within N) : ∀ {l : List Static} {n : Nat},
    (openLines point n l k).Within N
  | [], _ => hk
  | _ :: _, n => requireAll_within (lineOf_within (x := .mark n) (fun _ h => by cases h) (openLines_within hk))

theorem placeAll_within (hk : k.Within N) : ∀ {ls : List (Nat × Nat)} {d : List Nat}, (ls ≠ [] → n + 2 < N) →
    (∀ x ∈ ls, x.1 < N) → (placeAll n ls d k).Within N
  | [], _, _, _ => hk
  | (l, v) :: ls, d, h, hl => by
    have h1 := h (List.cons_ne_nil _ _)
    have h2 := hl _ List.mem_cons_self
    have h3 : n < N := by omega
    have h4 : n + 1 < N := by omega
    refine ⟨nofun, h3, lineOf_within (fun r hr => ?_) ⟨h1, ⟨nofun, ?_⟩, h3, h1, nofun, nofun,
      placeAll_within hk (fun _ => h1) fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact h4
      · rw [List.mem_singleton.mp hr]
        exact h2
    · exact close_ind (Q := KCode.Within N) ⟨nofun, trivial⟩ (fun h => absurd rfl h)
        (fun _ _ _ hk => ⟨nofun, nofun, nofun, hk⟩) fun _ h => (nomatch h)

theorem pickAll_within (hk : k.Within N) (hn : n < N) : ∀ {ls : List Nat} {i : Nat}, (∀ l ∈ ls, l < N) →
    (pickAll n i ls k).Within N
  | [], _, _ => hk
  | l :: ls, _, h => ⟨hn, fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact h l List.mem_cons_self, pickAll_within hk hn fun i hi => h i (List.mem_cons_of_mem _ hi)⟩

end lead

/-- The memory limit is right: it is a word, and it is the sum over the contexts of the words of each, of a page for the
    place of each of its locks, and of pages with a word for every register its text writes, one for every `(` open at
    a place of any line, one for the thread of each context it starts, and six for each lock its lines take; those of a
    started context are `workerWords`, and its registers, its expressions and the words of its locks fit into them. A
    word for each lock comes on top. A context has room in its words for the pages of its living arrays at every moment
    of every run. -/
theorem Prog.Ok.limitRight {p : Prog} (hp : p.Ok) :
    p.limit < 2 ^ 64 ∧ p.limit = (p.contexts.map fun c => p.roomAt c + wholePages 1 * (p.numberAt c).locks.length +
        p.frameAt c).sum + p.locks.length ∧
      ∀ c ∈ p.contexts, (∀ tr s, Run (p.numberAt c) [] (p.bodyOf c) tr (.cut s) → s.held ≤ p.roomAt c) ∧
        (c = 0 → p.frameAt c = wholePages (((p.bodyOf c).low (p.numberAt c) [] p.base).2 + (p.codeOf c).depth +
          (p.codeOf c).starts.length + 6 * (p.codeOf c).latchEnd)) ∧
        (c ≠ 0 → p.frameAt c = workerWords ∧ (p.codeOf c).filled ≤ workerWords) ∧
        (p.codeOf c).Within (max 1 ((p.bodyOf c).low (p.numberAt c) [] p.base).2) ∧
        ∀ l ∈ (p.codeOf c).lines, l.depth ≤ (p.codeOf c).depth := by
  refine ⟨hp.limit, ?_, fun c hc => ⟨fun _ _ h => hp.within hc h, ?_, fun h0 => ⟨if_neg h0, ?_⟩,
    ?_, fun l hl => (foldl_max _ 0).2 _ (List.mem_map_of_mem hl)⟩⟩
  · have h1 : (p.contexts.map fun c => wholePages 1 * (p.numberAt c).locks.length).sum =
        wholePages 1 * (p.latches.length + (p.crew.map fun b => (p.heldBy b).length).sum) := by
      rw [Prog.contexts, List.map_cons, List.sum_cons, sum_offset (h := fun b => wholePages 1 * (p.heldBy b).length) _ _
        fun i b hb => by
          rw [p.numberAt_started hb]
          exact congrArg _ (List.length_map _), p.numberAt_zero, Nat.mul_add, sum_scale]
      exact congrArg (wholePages 1 * · + _) (List.length_map _)
    have h2 : (p.contexts.map fun c => p.roomAt c + wholePages 1 * (p.numberAt c).locks.length + p.frameAt c).sum =
        (p.contexts.map fun c => p.roomAt c + p.frameAt c).sum +
          (p.contexts.map fun c => wholePages 1 * (p.numberAt c).locks.length).sum := by
      rw [← sum_add]
      exact congrArg List.sum (List.map_congr_left fun _ _ => Nat.add_right_comm _ _ _)
    have h3 : p.latches.length = p.locks.length := by
      rw [← congrArg List.length (numbered_fst 1 p.locks), List.length_map]
      rfl
    rw [h2, h1, p.sum_contexts, Prog.limit, h3]
    have := hp.crewRoom_le
    omega
  · rintro rfl
    rw [p.bodyOf_zero, p.numberAt_zero, p.codeOf_zero]
    rfl
  · rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
    · exact absurd rfl h0
    · rw [p.codeOf_started hb]
      exact (hp.fitsWorker (List.mem_of_getElem? hb)).2
  · have hb := low_le (p.numberAt c) (p.bodyOf c) [] p.base
    have h1 : (p.linesOf (p.numberAt c) (p.bodyOf c)).Within (max 1 ((p.bodyOf c).low (p.numberAt c) [] p.base).2) :=
      KCode.Within.app (by exact ⟨nofun, trivial⟩) (low_within _ _ [] p.base nofun)
    have h2 : p.locks ≠ [] → p.base = p.locks.length + 4 := fun h => by
      rw [Prog.base, if_neg fun hn => h (List.isEmpty_iff.mp hn)]
    have h3 : ∀ l ∈ p.latches.map Prod.snd, l < max 1 ((p.bodyOf c).low (p.numberAt c) [] p.base).2 := fun l hl => by
      have h4 := Prog.lock_bounds hl
      have := h2 fun h => by rw [h] at h4; exact Nat.not_succ_le_zero 0 (Nat.le_trans h4.1 h4.2)
      omega
    have h4 : p.locks ≠ [] → p.locks.length + 1 + 2 < max 1 ((p.bodyOf c).low (p.numberAt c) [] p.base).2 := fun h => by
      have := h2 h
      omega
    generalize max 1 ((p.bodyOf c).low (p.numberAt c) [] p.base).2 = N at h1 h3 h4 ⊢
    by_cases h0 : c = 0
    · subst h0
      rw [p.numberAt_zero, p.bodyOf_zero] at h1
      rw [p.codeOf_zero]
      refine openLines_within (placeAll_within h1 (fun h => h4 fun hn => h (p.places_none hn)) fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact h3 _ (List.mem_map_of_mem hy)
    · rw [Prog.codeOf, if_neg h0, Prog.crewCode]
      rw [Prog.numberAt, if_neg h0] at h1
      unfold pickLines
      split
      · exact requireAll_within h1
      · rename_i hg
        refine ⟨nofun, pickAll_within (by exact ⟨nofun, requireAll_within h1⟩) ?_ fun l hl => h3 l (p.gifts_sub _ hl)⟩
        have := h4 fun hn => hg (by rw [p.gifts_none hn]; rfl)
        omega

end Gabbro.Core.Lang.M0a
