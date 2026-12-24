module

public import Core.Trusted.Proofs.Solo.Events

/-
  The cells of a solo execution: a cell the program context created and has not freed overlaps no other cell of its
  start, and only the program context writes it (`Solo.touched`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw}

/-- Event `k` is a crash. -/
def Execution.Down (x : Execution) (k : Nat) : Prop := x.event k = some .crash ∨ x.event k = some .crashWarm

/-- Event `a` is the creation of the cell `(b, g)` of `n` words by the program context. -/
def Execution.Mine (x : Execution) (a b n g : Nat) : Prop :=
  ∃ o d sh, x.event a = some (.alloc 0 b n g o 0 .data 0 d (fun _ => some (0, 1)) sh)

/-- Event `a` is the creation of the cell `(b, g)` of `n` words by an outside party, in whole pages. -/
def Execution.Theirs (x : Execution) (hw : Hw) (a b n g : Nat) : Prop :=
  ∃ c kd pu, (kd = .data ∨ kd = .device) ∧ c ≠ 0 ∧
    x.event a = some (.alloc c b n g (x.domain0 c) 0 kd pu 0 (rawLayout n) 0) ∧ b % hw.pageWords = 0 ∧
    n % hw.pageWords = 0

/-- The cell `(b, g)` created at `a` is in use before event `N`: no crash and no free of it since. -/
structure Execution.Alive (x : Execution) (a b g N : Nat) : Prop where
  lt : a < N
  up : ∀ k, a < k → k < N → ¬ x.Down k
  kept : ∀ f, f < N → ¬ x.Frees f b g

/-- What the program context frees before event `N` is a cell it created and has not freed yet. -/
def Execution.Tidy (x : Execution) (N : Nat) : Prop :=
  ∀ f, f < N → ∀ h d sh, x.event f = some (.free 0 h d sh) →
    ∃ a n, a < f ∧ x.Mine a h.base n h.gen ∧ x.Alive a h.base h.gen f

/-- The program context writes `v` to the word `l` at event `w`. -/
def Execution.Puts (x : Execution) (w l v : Nat) : Prop :=
  ∃ h lb d, x.event w = some (.access h ⟨0, .write, l, .na, v, none, 1, 0, lb, {}, none, none⟩ none d)

variable (S : Solo x hw)
include S

theorem Solo.created {a b n g o l pu : Nat} {k : CellKind} (h : x.Created a b n g o l k pu) :
    x.Mine a b n g ∨ x.Theirs hw a b n g := by
  rcases h with ⟨c, d, ly, sh, h⟩ | ⟨c, d, ly, sh, w, h⟩
  · rcases S.ev _ _ h with h' | h' | h'
    · cases h'; exact .inl ⟨_, _, _, h⟩
    · cases h' with
      | alloc _ _ _ _ _ _ h1 _ h2 h3 _ hk => exact .inr ⟨_, _, _, hk, h1, h, h2, h3⟩
    · cases h'
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'

theorem Solo.frees {f b g : Nat} (h : x.Frees f b g) :
    ∃ h d sh, x.event f = some (.free 0 h d sh) ∧ h.base = b ∧ h.gen = g := by
  obtain ⟨c, h, d, sh, he, h1, h2⟩ := h
  rcases S.ev _ _ he with h' | h' | h' <;> cases h'
  exact ⟨_, _, _, he, h1, h2⟩

theorem Solo.not_down {i : Nat} {e : Ev} (he : x.event i = some e) (h : e.ofHw = false) : ¬ x.Down i := by
  rintro (h' | h') <;> cases he.symm.trans h' <;> cases h

theorem Execution.Mine.created {a b n g : Nat} (h : x.Mine a b n g) : ∃ o, x.Created a b n g o 0 .data 0 := by
  obtain ⟨o, d, sh, h⟩ := h
  exact ⟨o, .inl ⟨_, _, _, _, h⟩⟩

omit S in
theorem Execution.Mine.lt {a b n g : Nat} (h : x.Mine a b n g) (hw : x.WellFormed) : a < x.size := by
  obtain ⟨_, _, _, h⟩ := h
  exact hw.lt_size h

theorem Solo.same {a a' b n n' g o o' l l' pu pu' : Nat} {k k' : CellKind} (h : x.Created a b n g o l k pu)
    (h' : x.Created a' b n' g o' l' k' pu') : a = a' := by
  refine Classical.byContradiction fun hn => ?_
  rcases h with ⟨c, d, ly, sh, h⟩ | ⟨c, d, ly, sh, w, h⟩
  · rcases h' with ⟨c', d', ly', sh', h'⟩ | ⟨c', d', ly', sh', w', h'⟩
    · exact S.rt.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn h h'
    · rcases S.ev _ _ h' with h1 | h1 | h1 <;> cases h1
  · rcases S.ev _ _ h with h1 | h1 | h1 <;> cases h1

omit S in
theorem Execution.Mine.not_theirs {a b b' n n' g g' : Nat} (h : x.Mine a b n g) (h' : x.Theirs hw a b' n' g') :
    False := by
  obtain ⟨o, d, sh, h⟩ := h
  obtain ⟨c, _, pu, -, hc, h', -⟩ := h'
  injection Option.some.inj (h.symm.trans h') with h1
  exact hc h1.symm

theorem Solo.mine_theirs {a a' b n n' g : Nat} (h : x.Mine a b n g) (h' : x.Theirs hw a' b n' g) : False := by
  obtain ⟨o, d, sh, h⟩ := h
  obtain ⟨c, _, pu, -, hc, h', -⟩ := h'
  cases S.same (.inl ⟨_, _, _, _, h⟩) (.inl ⟨_, _, _, _, h'⟩)
  injection Option.some.inj (h.symm.trans h') with h1
  exact hc h1.symm

/-- A handle an outside party holds is one of a cell an outside party created in the same start. -/
theorem Solo.born {c : Ctx} {h : Handle} : ∀ {i : Nat} {e : Ev}, x.event i = some e → x.Holds c h i → c ≠ 0 →
    ∃ a n, x.Theirs hw a h.base n h.gen ∧ Hb x a i ∧ ∀ k, a < k → k < i → ¬ x.Down k := by
  intro i
  induction i using Nat.strongRecOn generalizing c with
  | ind i ih =>
  intro e hi ⟨s, hsi, hg, hl⟩ hc
  have hlt := S.wf.hbForward _ _ hsi
  have up : ∀ {e'}, x.event s = some e' → ∀ k, s < k → k < i → ¬ x.Down k := fun hs k h1 h2 hk => by
    refine hl k (S.wf.hbDown hk h1) (S.wf.downHb hk hi h2) ?_
    rcases hk with hk | hk
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hk))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hk)))))))
  have pass : ∀ {d e'}, x.event s = some e' → e'.ofHw = false → d ≠ 0 → x.Holds d h s →
      ∃ a n, x.Theirs hw a h.base n h.gen ∧ Hb x a i ∧ ∀ k, a < k → k < i → ¬ x.Down k := fun {d e'} hs hh hd h' => by
    obtain ⟨a, n, h1, h2, h3⟩ := ih s hlt hs h' hd
    refine ⟨a, n, h1, .trans h2 hsi, fun k hk hk' => ?_⟩
    rcases Nat.lt_trichotomy k s with h4 | rfl | h4
    · exact h3 k hk h4
    · exact S.not_down hs hh
    · exact up hs k h4 hk'
  rcases hg with ⟨_, _, _, _, _, _, _, _, hs, -⟩ | ⟨_, _, _, _, _, _, _, _, _, hs, -⟩ | ⟨d, _, _, hs⟩ | ⟨d, _, hs⟩ |
    ⟨_, _, hs, -⟩ | ⟨_, _, _, hs, -⟩
  · rcases S.created (.inl ⟨_, _, _, _, hs⟩) with ⟨_, _, _, h'⟩ | h'
    · cases hs.symm.trans h'; exact absurd rfl hc
    · exact ⟨s, _, h', hsi, up hs⟩
  · rcases S.ev _ _ hs with h' | h' | h' <;> cases h'
  · rcases S.ev _ _ hs with h' | h' | h'
    · cases h'
    · cases h' with
      | grant _ _ _ h1 h2 => exact pass hs rfl h1 h2
    · cases h'
  · rcases S.ev _ _ hs with h' | h' | h'
    · cases h'
    · cases h' with
      | share _ _ _ h1 h2 => exact pass hs rfl h1 h2
    · cases h'
  · rcases S.ev _ _ hs with h' | h' | h' <;> cases h'
  · rcases S.ev _ _ hs with h' | h' | h' <;> cases h'

/-- No free of the program context ends a cell of an outside party. -/
theorem Solo.theirs_kept {N f u b n g : Nat} (ht : x.Tidy N) (hf : f < N) (h : x.Theirs hw u b n g) :
    ¬ x.Frees f b g := fun h' => by
  obtain ⟨h1, d, sh, he, rfl, rfl⟩ := S.frees h'
  obtain ⟨a, m, -, ha, -⟩ := ht f hf _ _ _ he
  exact S.mine_theirs ha h

/-- Another cell that overlaps a live cell of the program context was created before it, and has ended. -/
theorem Solo.apart {a b n g u b' n' g' o' l' pu' N : Nat} {k' : CellKind} (ht : x.Tidy N) (hm : x.Mine a b n g)
    (ha : x.Alive a b g N) (hu : u < N) (hc : x.Created u b' n' g' o' l' k' pu') (hne : u ≠ a) (h1 : b < b' + n')
    (h2 : b' < b + n) : (∃ f, f < a ∧ x.Mine u b' n' g' ∧ u < f ∧ x.Frees f b' g') ∨ ∃ k, u < k ∧ k < a ∧ x.Down k := by
  obtain ⟨o, hm'⟩ := hm.created S
  obtain ⟨-, -, h⟩ := S.rt.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm' hc (Ne.symm hne) h1 h2
  have ord := S.wf.hbForward
  rcases h with ⟨f, hf, h⟩ | ⟨f, hf, h⟩ | ⟨k, hk, h3, h4⟩ | ⟨k, hk, h3, h4⟩
  · exact (ha.kept f (Nat.lt_trans (ord _ _ h) hu) hf).elim
  · have hfa := ord _ _ h
    have hfN := Nat.lt_trans hfa ha.lt
    refine .inl ⟨f, hfa, ?_⟩
    obtain ⟨h1, d, sh, he, rfl, rfl⟩ := S.frees hf
    obtain ⟨a', m, hlt, ha', -⟩ := ht f hfN _ _ _ he
    obtain ⟨_, hc'⟩ := ha'.created S
    cases S.same hc hc'
    rcases S.created hc with h' | h'
    · exact ⟨h', hlt, hf⟩
    · exact (S.mine_theirs ha' h').elim
  · exact (ha.up k (ord _ _ h3) (Nat.lt_trans (ord _ _ h4) hu) hk).elim
  · exact .inr ⟨k, ord _ _ h3, ord _ _ h4, hk⟩

end Gabbro.Core.Axiomatic
