module

public import Core.Trusted.Proofs.Solo.Cells

/-
  What the program context reads in a solo execution: the last value it stored to the word since it created the cell,
  or the zero of the creation (`Solo.reads`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw}

/-- Whole pages hold no word beside the cell. -/
theorem onPages_inside {b n l : Nat} (hp : hw.pageWords ≠ 0) (h1 : b % hw.pageWords = 0) (h2 : n % hw.pageWords = 0)
    (h : OnPages hw b n l) : b ≤ l ∧ l < b + n := by
  have hp' := Nat.pos_of_ne_zero hp
  have h3 : b / hw.pageWords * hw.pageWords = b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h1)
  have h4 : hw.pageWords ∣ b + n := Nat.dvd_add (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
  obtain ⟨t, h4⟩ := h4
  refine ⟨h3 ▸ h.1, ?_⟩
  have h5 := h.2
  have h6 : (b + n + hw.pageWords - 1) / hw.pageWords = t := by
    rw [h4, Nat.add_sub_assoc hp', Nat.mul_add_div hp', Nat.div_eq_of_lt (Nat.sub_lt hp' Nat.one_pos), Nat.add_zero]
  rw [h6, Nat.mul_comm] at h5
  rw [h4]
  exact h5

/-- The last update of the word `l` by the program context since it created its cell at `a`, before event `N`: at `w`,
    with the value `v`. -/
structure Execution.Newest (x : Execution) (a l N w v : Nat) : Prop where
  is : (w = a ∧ v = 0 ∧ a < N) ∨ (a < w ∧ w < N ∧ x.Puts w l v)
  last : ∀ u v', w < u → u < N → ¬ x.Puts u l v'

variable (S : Solo x hw)
include S

/-- An outside party that reaches a cell holds a handle of it: an outside party created it. -/
theorem Solo.reach {N i : Nat} {e : Event} {h : Handle} (ht : x.Tidy N) (hi : i ≤ N)
    (he : x.event i = some (.access h e none 0)) (hc : e.ctx ≠ 0) :
    ∃ a n, x.Theirs hw a h.base n h.gen ∧ Hb x a i ∧ (∀ k, a < k → k < i → ¬ x.Down k) ∧ x.Holds e.ctx h i ∧
      h.base ≤ e.loc ∧ e.loc < h.base + n := by
  rcases S.ev _ _ he with h' | h' | h'
  · cases h' <;> exact absurd rfl hc
  · cases h' with
    | access _ _ _ _ _ _ _ _ _ h1 h2 =>
      obtain ⟨h', hb, hg, h3, h4⟩ := h1
      obtain ⟨a, n, h5, h6, h7⟩ := S.born he h3 hc
      rw [hb, hg] at h5
      refine ⟨a, n, h5, h6, h7, ?_, ?_⟩
      · rcases h4 with rfl | ⟨r, hr, h4⟩
        · exact h3
        · refine (S.theirs_kept ht (Nat.lt_of_lt_of_le hr hi) h5 ?_).elim
          rcases h4 with ⟨c, h, d, sh, h8, h9, h10, -⟩ | ⟨_, _, _, h8, -⟩ | ⟨_, _, _, h8, -⟩
          · exact ⟨c, h, d, sh, h8, h9, h10⟩
          · rcases S.ev _ _ h8 with h' | h' | h' <;> cases h'
          · rcases S.ev _ _ h8 with h' | h' | h' <;> cases h'
      · obtain ⟨m, c', size, o, lb, k, pu, du, ly, shp, h8, h9, -⟩ := h2
        obtain ⟨c, _, pu', -, h10, h11, h12, h13⟩ := h5
        cases S.same (.inl ⟨_, _, _, _, h8⟩) (.inl ⟨_, _, _, _, h11⟩)
        injection Option.some.inj (h8.symm.trans h11) with _ _ h14
        subst h14
        exact onPages_inside S.pages h12 h13 h9
  · cases h'

/-- Who updates a word of a live cell of the program context: an event before the creation, the creation, or a store of
    the program context. -/
theorem Solo.touched {a b n g l u N : Nat} (ht : x.Tidy N) (hm : x.Mine a b n g) (ha : x.Alive a b g N) (hu : u < N)
    (h1 : b ≤ l) (h2 : l < b + n) (h : x.Updates u l) : Hb x u a ∨ u = a ∨ a < u ∧ ∃ v, x.Puts u l v := by
  have hm' := hm
  obtain ⟨o, d, sh, hae⟩ := hm'
  have po : ∀ {e : Ev}, x.event u = some e → e.ctx = 0 → e.ofHw = false → u < a → Hb x u a := fun h1 h2 h3 h4 =>
    S.wf.hbSame h1 hae h2 h3 rfl h4
  rcases h with (⟨h, e, au, dd, h, h3, h4⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩) |
    (⟨c, b', n', g', o', l', k', pu, dd, ly, shp, h, h3, h4, -⟩ | ⟨_, _, h, -⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩
  · by_cases hc : e.ctx = 0
    · rcases S.ev _ _ h with h' | h' | h'
      · cases h' with
        | load => cases h3
        | store _ l' v lb _ =>
          rcases Nat.lt_trichotomy u a with h5 | h5 | h5
          · exact .inl (po h rfl rfl h5)
          · exact .inr (.inl h5)
          · exact .inr (.inr ⟨h5, v, _, lb, _, by cases h4; exact h⟩)
      · cases h' with
        | access _ _ h5 => exact absurd hc h5
      · cases h'
    · have hq : au = none ∧ dd = 0 := by
        rcases S.ev _ _ h with h' | h' | h'
        · cases h' <;> exact absurd rfl hc
        · cases h'; exact ⟨rfl, rfl⟩
        · cases h'
      obtain ⟨rfl, rfl⟩ := hq
      obtain ⟨a', n', h5, h6, h7, -, h8, h9⟩ := S.reach ht (Nat.le_of_lt hu) h hc
      rw [h4] at h8 h9
      have hlt := S.wf.hbForward _ _ h6
      obtain ⟨c, _, pu, -, _, h10, -⟩ := id h5
      rcases S.apart ht hm ha (Nat.lt_trans hlt hu) (.inl ⟨_, _, _, _, h10⟩)
        (fun he => hm.not_theirs (he ▸ h5)) (Nat.lt_of_le_of_lt h1 h9) (Nat.lt_of_le_of_lt h8 h2) with
        ⟨_, _, h11, -⟩ | ⟨k, h11, h12, h13⟩
      · exact (S.mine_theirs h11 h5).elim
      · refine .inl (.trans (S.wf.hbDown h13 ?_) (S.wf.downHb h13 hae h12))
        rcases Nat.lt_trichotomy k u with h14 | rfl | h14
        · exact (h7 k h11 h14 h13).elim
        · exact (S.not_down h rfl h13).elim
        · exact h14
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
  · by_cases hne : u = a
    · exact .inr (.inl hne)
    · refine .inl ?_
      rcases S.apart ht hm ha hu (.inl ⟨_, _, _, _, h⟩) hne (Nat.lt_of_le_of_lt h1 h4) (Nat.lt_of_le_of_lt h3 h2) with
        ⟨f, h5, ⟨_, _, _, h6⟩, h7, -⟩ | ⟨k, h5, h6, h7⟩
      · exact S.wf.hbSame h6 hae rfl rfl rfl (Nat.lt_trans h7 h5)
      · exact .trans (S.wf.hbDown h7 h5) (S.wf.downHb h7 hae h6)
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'
  · rcases S.ev _ _ h with h' | h' | h' <;> cases h'

/-- No cell keeps earlier contents. -/
theorem Solo.no_keep {u : Nat} : ¬ x.KeepsAt u := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩
  cases S.dur.symm.trans h

/-- A load of the program context returns the last value it stored, or zero if it stored none. -/
theorem Solo.reads {a b n g l j w v : Nat} {h : Handle} {e : Event} {d : Nat} (ht : x.Tidy j) (hm : x.Mine a b n g)
    (ha : x.Alive a b g j) (h1 : b ≤ l) (h2 : l < b + n) (hw' : x.Newest a l j w v)
    (hj : x.event j = some (.access h e none d)) (hk : e.kind = .read) (hp : e.part = {}) (hc : e.ctx = 0) (hl : e.loc
        = l)
    (hv : ReadValue x l e.rf e.value) (hr : ∀ i, e.rf = some i → i < j) : e.value = v ∧ e.rf = some w := by
  subst hl
  obtain ⟨o, da, sh, hae⟩ := id hm
  have hwj : w < j := by rcases hw'.is with ⟨rfl, -, h⟩ | ⟨-, h, -⟩ <;> exact h
  have haw : a ≤ w := by rcases hw'.is with ⟨rfl, -, h⟩ | ⟨h, -⟩ <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt h
  have hup : x.Updates w e.loc := by
    rcases hw'.is with ⟨rfl, -, -⟩ | ⟨-, -, _, _, _, h3⟩
    · exact .inr (.inl (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, hae, h1, h2, S.no_keep⟩))
    · exact .inl (.inl ⟨_, _, _, _, h3, rfl, rfl⟩)
  have main : ∃ e', x.event w = some e' ∧ e'.ctx = 0 ∧ e'.ofHw = false := by
    rcases hw'.is with ⟨rfl, -, -⟩ | ⟨-, -, _, _, _, h3⟩
    · exact ⟨_, hae, rfl, rfl⟩
    · exact ⟨_, h3, rfl, rfl⟩
  obtain ⟨e', he', hc', hh'⟩ := main
  have hwjb : Hb x w j := S.wf.hbSame he' hj (hc'.trans hc.symm) hh' rfl hwj
  have hmt : x.Meets w e.part := by
    rw [hp]
    intro _ _ _ _ h4
    rcases hw'.is with ⟨rfl, -, -⟩ | ⟨-, -, _, _, _, h3⟩
    · cases hae.symm.trans h4
    · cases h3.symm.trans h4
      rfl
  have sure : x.SurelySurvives w e.loc j := fun k hk' h3 h4 =>
    (ha.up k (Nat.lt_of_le_of_lt haw (S.wf.hbForward _ _ h3)) (S.wf.hbForward _ _ h4) hk').elim
  cases hrf : e.rf with
  | none => exact (S.rt.fresh _ _ _ _ _ hj (by rw [hk]; exact fun h => by cases h) hrf w hup hmt hwjb sure).elim
  | some r =>
    have hrj := hr r hrf
    have hco := (S.rt.coherent _ _ _ _ _ _ hj hrf).2 w hup
    rw [hrf] at hv
    have hru : x.Updates r e.loc := by
      rcases S.rt.readsFrom _ _ _ _ _ _ hj hrf with ⟨_, _, _, _, h3, h4, h5, -, -⟩ | ⟨h3, -⟩ | ⟨v, h3, -⟩ |
        ⟨_, _, _, _, h3, -⟩ | ⟨_, _, _, _, h3, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h3, -⟩ | ⟨h3, -⟩
      · exact .inl (.inl ⟨_, _, _, _, h3, h4, h5⟩)
      · exact .inr (.inl h3)
      · exact .inr (.inr (.inr (.inr ⟨v, h3⟩)))
      · rcases S.ev _ _ h3 with h' | h' | h' <;> cases h'
      · rcases S.ev _ _ h3 with h' | h' | h' <;> cases h'
      · rcases S.ev _ _ h3 with h' | h' | h' <;> cases h'
      · exact .inr (.inr (.inr (.inl h3)))
    have hrw : r = w := by
      refine Classical.byContradiction fun hne => hco hmt ?_ hwjb sure
      have haw' : a = w ∨ Hb x a w := by
        rcases Nat.lt_or_eq_of_le haw with h3 | h3
        · exact .inr (S.wf.hbSame hae he' hc'.symm rfl hh' h3)
        · exact .inl h3
      rcases S.touched ht hm ha hrj h1 h2 hru with h3 | rfl | ⟨h3, v', _, _, _, h4⟩
      · rcases haw' with rfl | h4
        · exact h3
        · exact .trans h3 h4
      · exact haw'.resolve_left hne
      · refine S.wf.hbSame h4 he' hc'.symm rfl hh' ?_
        rcases Nat.lt_trichotomy r w with h5 | h5 | h5
        · exact h5
        · exact absurd h5 hne
        · exact (hw'.last r v' h5 hrj ⟨_, _, _, h4⟩).elim
    subst hrw
    refine ⟨?_, rfl⟩
    rcases hw'.is with ⟨rfl, rfl, -⟩ | ⟨-, -, _, _, _, h3⟩
    · rcases hv with ⟨_, _, _, _, h4, -⟩ | ⟨-, h4⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h4, -⟩ | ⟨_, h4⟩ | ⟨_, h4⟩ |
        ⟨_, _, _, _, h4, -⟩ | ⟨_, _, _, _, h4, -⟩ | ⟨_, _, h4, -⟩
      · cases hae.symm.trans h4
      · exact h4
      · cases hae.symm.trans h4
      · exact h4.2
      · cases hae.symm.trans h4
      · cases hae.symm.trans h4
      · cases hae.symm.trans h4
      · cases hae.symm.trans h4
    · rcases hv with ⟨_, _, _, _, h4, h5⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h4⟩ | ⟨_, _, h4⟩, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, h4, -⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h4, -⟩, -⟩ | ⟨_, h4⟩ |
        ⟨_, _, _, _, h4, -⟩ | ⟨_, _, _, _, h4, -⟩ | ⟨_, _, h4, -⟩
      · cases h3.symm.trans h4
        exact h5.symm
      all_goals cases h3.symm.trans h4

end Gabbro.Core.Axiomatic
