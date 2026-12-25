module

public import Core.Lang.M0a.Proofs.B.Lock.Shelf
public import Core.Lang.M0a.Proofs.A.Races
public import Core.Trusted.Proofs.AB.Several.Goal

/-
  The place of a lock on machine B. In an execution beside which a run of the stage stands, step for event, the word a
  lock was given as its place is touched only by contexts that hold the lock, from the event that makes the place to
  the one that gives it up. So the word lies under the lock, and a read shows the value last left.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

variable {outside : Ctx → Bool} {cs qs : List Nat} {init : State} {run : Ref.Run} {x : Execution} {ix : List Nat}
  {l w u₀ j k₀ n₀ : Nat}

/-- Who holds a lock took it, and did not give it back since. -/
theorem Mildly.taken (h : Mildly outside cs qs init run) (h0 : ∀ l, init.locks l = none)
    (hn : ∀ k : Nat, run[k]? ≠ some Step.crash) {l : Lock} {c : Ctx} {r : Nat} : ∀ n,
    (init.after (run.take n)).locks l = some (c, r) → ∃ k q : Nat, k < n ∧ run[k]? = some (.lockAcquire c l q) ∧
      ∀ m : Nat, k < m → m < n → run[m]? ≠ some (.lockRelease c l)
  | 0, hl => by
    have hl : init.locks l = some (c, r) := hl
    rw [h0] at hl
    cases hl
  | n + 1, hl => by
    have more : run[n]? ≠ some (.lockRelease c l) → (init.after (run.take n)).locks l = some (c, r) →
        ∃ k q : Nat, k < n + 1 ∧ run[k]? = some (.lockAcquire c l q) ∧
          ∀ m : Nat, k < m → m < n + 1 → run[m]? ≠ some (.lockRelease c l) := fun g1 g2 => by
      obtain ⟨k, q, k1, k2, k3⟩ := h.taken h0 hn n g2
      refine ⟨k, q, Nat.lt_succ_of_lt k1, k2, fun m m1 m2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp m2 with m2 | rfl
      · exact k3 m m1 m2
      · exact g1
    cases hr : run[n]? with
    | none =>
      rw [after_stay hr] at hl
      exact more (by rw [hr]; exact nofun) hl
    | some r' =>
      rw [← after_take_succ hr] at hl
      rcases (h.steps n r' hr).lock l with ⟨c', q, rfl, _, g⟩ | ⟨_, _, _, _, g⟩ | rfl | ⟨g1, g2, _⟩
      · rw [g] at hl
        cases hl
        exact ⟨n, r, Nat.lt_succ_self n, hr, fun m m1 m2 => absurd (Nat.lt_of_lt_of_le m1 (Nat.le_of_lt_succ m2))
          (Nat.lt_irrefl _)⟩
      · rw [g] at hl
        cases hl
      · exact absurd hr (hn n)
      · rw [g1] at hl
        exact more (by rw [hr]; exact fun h => g2 c (Option.some.inj h)) hl

/-- What a context does on A while it holds a lock it does on B under the lock. -/
theorem underLock (T : Track x k₀ n₀ run ix) (hw : x.WellFormed) (hU : x.Up k₀ n₀)
    {u i c : Nat} {e : Ev} (he : x.event u = some e) (hc : e.ctx = c) (hh : e.ofHw = false) (hi : ix[i]? = some u)
    (hna : ∀ q, e ≠ .lockAcquire c l q) (hnr : e ≠ .lockRelease c l)
    (hr : ∃ k q : Nat, k < i ∧ run[k]? = some (.lockAcquire c l q) ∧
      ∀ m : Nat, k < m → m < i → run[m]? ≠ some (.lockRelease c l)) : UnderLock x l u := by
  obtain ⟨k, q, k1, k2, k3⟩ := hr
  obtain ⟨a, ha⟩ := T.at k2
  obtain ⟨e', g1, g2⟩ := T.does k2 ha id
  cases g2
  have hne : a ≠ u := by
    rintro rfl
    cases he.symm.trans g1
    exact hna _ rfl
  have hpo : x.po a u := (hw.poTotal a u _ _ hne g1 he hc.symm rfl hh).resolve_right fun h =>
    Nat.lt_asymm k1 (T.lt hi ha (hw.hbForward _ _ (.po h)))
  have hka := T.above a (List.mem_of_getElem? ha)
  have hun := T.below u (List.mem_of_getElem? hi)
  refine ⟨c, e, a, q, he, hc, hh, g1, .po hpo, hU.none hw hka (Nat.le_of_lt hun), fun t ht hat => ?_⟩
  · have htu : t ≠ u := by
      rintro rfl
      cases he.symm.trans ht
      exact hnr rfl
    refine .po ((hw.poTotal u t _ _ htu.symm he ht hc hh rfl).resolve_right fun h => ?_)
    obtain ⟨m, st, m1, m2, m3⟩ := T.event t _ (Nat.le_trans hka (Nat.le_of_lt (hw.hbForward _ _ hat)))
      (Nat.lt_trans (hw.hbForward _ _ (.po h)) hun) ht rfl
    cases m3
    exact k3 m (T.lt ha m2 (hw.hbForward _ _ hat)) (T.lt m2 hi (hw.hbForward _ _ (.po h))) m1

/-- The word `w` is the place of the lock `l`: the event `u₀` made it, and neither a free nor a
    crash gave it up before the event `j`. -/
structure Placed (x : Execution) (l w u₀ j : Nat) : Prop where
  made : ∃ s g o lb k d ly shp, x.event u₀ = some (.alloc 0 w s g o lb k l d ly shp)
  lock : l ≠ 0
  before : u₀ < j
  kept : ∀ f c h d shp, u₀ < f → f < j → x.event f = some (.free c h d shp) → h.base ≠ w
  up : ¬ x.CrashBetween u₀ j

/-- What an update of a word is, where nothing befalls the memory: a write of the whole word, or a new cell. -/
theorem updates_plain (hP : ∀ i e, x.event i = some e → e.Shared) {u : Nat} (h : x.Updates u w) :
    (∃ h e a d, x.event u = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = w ∧ e.part = {}) ∨
      ∃ c b s g o lb k p d ly shp, x.event u = some (.alloc c b s g o lb k p d ly shp) ∧ b ≤ w ∧ w < b + s := by
  rcases h with (⟨h, e, a, d, h1, h2, h3⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩) |
    (⟨c, b, s, g, o, lb, k, p, d, ly, shp, h1, h2, h3, _⟩ | ⟨_, _, h1, _⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, h1⟩
  · exact .inl ⟨h, e, a, d, h1, h2, h3, (hP _ _ h1).2.2.2.1⟩
  all_goals first | exact .inr ⟨c, b, s, g, o, lb, k, p, d, ly, shp, h1, h2, h3⟩ | exact (hP _ _ h1).elim

/-- The place of a lock lies under the lock, up to any access of it. -/
theorem Mildly.lockedWord (h : Mildly outside cs qs init run) (h0 : ∀ l, init.locks l = none)
    (T : Track x k₀ n₀ run ix) (hU : x.Up k₀ n₀) (hk₀ : k₀ ≤ u₀) (hj₀ : j < n₀) (hw : x.WellFormed)
        (hP : ∀ i e, x.event i = some e → e.Shared)
    (hO : x.Ordered x.size) (hdr : x.durRegion = none) (hna : ∀ i hd ev a d, x.event i = some (.access hd ev a d) →
      outside ev.ctx = false → ev.order = .na) (hp : Placed x l w u₀ j) {hd : Handle} {e : Ref.Event} {a : Option Nat}
    {d : Nat} (hj : x.event j = some (.access hd e a d)) (hl : e.loc = w) : LockedWord x l w u₀ j := by
  obtain ⟨⟨s, g, o, lb, k, d0, ly, shp, hm⟩, hl0, hlt, hkept, -⟩ := hp
  have hn : ∀ k : Nat, run[k]? ≠ some Step.crash := fun k hk => by
    obtain ⟨a, ha⟩ := T.at hk
    obtain ⟨e', _, g2⟩ := T.does hk ha id
    cases g2
  obtain ⟨i₀, st, r1, r2, r3⟩ := T.event u₀ _ hk₀ (Nat.lt_trans hlt hj₀) hm rfl
  obtain ⟨jj, sj, j1, j2, j3⟩ := T.event j _ (Nat.le_trans hk₀ (Nat.le_of_lt hlt)) hj₀ hj rfl
  have hij := T.lt r2 j2 hlt
  cases r3 with
  | @alloc _ _ _ _ _ dd _ _ _ kd _ _ ex _ =>
  have hm0 := h.steps i₀ _ r1
  have hs : 0 < s := hm0.2.2.1
  have hold : UnderLock x l u₀ := by
    obtain ⟨q, hq⟩ := hm0.2.2.2.2.2.2.2.2.2.2 rfl hl0
    exact underLock T hw hU hm rfl rfl r2 nofun nofun (h.taken h0 hn i₀ hq)
  -- the cell of the place stays
  obtain ⟨X, hX, hXl, hXs, hXo⟩ : ∃ X, (init.after (run.take (i₀ + 1))).cells w = some X ∧ X.state = .live ∧
      X.size = s ∧ lockOf (init.after (run.take (i₀ + 1))) w X = some l := by
    rw [← after_take_succ r1]
    refine ⟨_, if_pos rfl, rfl, rfl, ?_⟩
    exact if_pos ⟨hl0, if_pos ⟨rfl, rfl⟩⟩
  have stay : ∀ m, i₀ + 1 ≤ m → m ≤ jj → (init.after (run.take m)).cells w = some X := by
    rcases h.until hX hXl hij with h1 | ⟨f, f1, f2, _, f3 | ⟨c, via, k, sh, f3, f4, _⟩⟩
    · exact h1
    · exact absurd f3 (hn f)
    · obtain ⟨φ, p1⟩ := T.at f3
      obtain ⟨e', p2, p3⟩ := T.does f3 p1 id
      cases p3
      refine absurd f4 (hkept φ _ _ _ _ ?_ ?_ p2)
      · rcases Nat.lt_trichotomy u₀ φ with q | rfl | q
        · exact q
        · cases hm.symm.trans p2
        · exact absurd (T.lt p1 r2 q) (Nat.lt_asymm f1)
      · rcases Nat.lt_trichotomy φ j with q | rfl | q
        · exact q
        · cases hj.symm.trans p2
        · exact absurd (T.lt j2 p1 q) (Nat.lt_asymm f2)
  have place : ∀ m, i₀ + 1 ≤ m → m ≤ jj → lockOf (init.after (run.take m)) w X = some l := fun m m1 m2 => by
    obtain ⟨_, _, _, h2⟩ := h.lasts hX m1
    rw [lockOf_eq (h2 X.gen (Nat.le_refl _))]
    exact hXo
  -- who touches the word holds the lock
  have touch : ∀ u hd e a d i si, x.event u = some (.access hd e a d) → e.loc = w → u₀ < u → run[i]? = some si →
      ix[i]? = some u → Does si (.access hd e a d) → i ≤ jj → UnderLock x l u ∧ outside e.ctx = false := by
    intro u hd e a d i si hu hlw u1 i1 i2 i3 hi2
    have hi1 : i₀ + 1 ≤ i := T.lt r2 i2 u1
    cases i3 with
    | @access c via ev _ au _ _ _ _ c1 c2 _ c4 =>
      obtain ⟨y, y1, y2, _, y3, _, _, y4⟩ := h.touched i1
      obtain ⟨y5, rfl⟩ := h.one_cell y1 (stay i hi1 hi2) y2 hXl (l := w) (by rw [← hlw, c4]; exact y3)
        ⟨Nat.le_refl _, by rw [hXs]; exact Nat.lt_add_of_pos_right hs⟩
      have y6 := place i hi1 hi2
      rcases y4 with ⟨y7, y8⟩ | ⟨_, y8, _⟩
      · rw [y5] at y8
        rcases owner_ctx y8 with ⟨y9, _⟩ | ⟨l', r, y9, y10⟩
        · rw [y6] at y9
          cases y9
        · cases y6.symm.trans y9
          exact ⟨underLock T hw hU hu c2 rfl i2 nofun nofun (h.taken h0 hn i y10),
            by rw [show e.ctx = c from c2]; exact y7⟩
      · rw [y5, (lockOf_some y6).2.2, h.first.own] at y8
        cases y8
  obtain ⟨hju, hjo⟩ := touch j hd e a d jj sj hj hl hlt j1 j2 j3 (Nat.le_refl _)
  have hon : (Ev.alloc 0 w s g o lb k l d0 ly shp).On w := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right hs⟩
  refine ⟨⟨.inr (.inl (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, hm, hon.1, hon.2,
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ => ?_⟩)), hold⟩, ?_, hju,
    fun u hu => ?_, fun u hu => ?_, fun u hu => (hP _ _ hu).elim, fun u _ _ _ _ _ _ _ _ _ _ _ _ hu => (hP _ _ hu).elim⟩
  · rw [hdr] at h1
    cases h1
  · exact hO u₀ j _ _ w (Nat.zero_le _) hlt (hw.lt_size hj) hm hj hon hl (.inl trivial) (.inl ⟨0, hon, rfl⟩)
  · rcases Nat.lt_trichotomy u u₀ with h1 | rfl | h1
    · refine .inl ?_
      rcases updates_plain hP hu with ⟨_, _, _, _, k1, _, k2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, k1, k2⟩
      · exact hO u u₀ _ _ w (Nat.zero_le _) h1 (hw.lt_size hm) k1 hm k2 hon (.inr trivial) (.inr ⟨0, hon, rfl⟩)
      · exact hO u u₀ _ _ w (Nat.zero_le _) h1 (hw.lt_size hm) k1 hm k2 hon (.inr trivial) (.inr ⟨0, hon, rfl⟩)
    · exact .inr (.inr hold)
    · rcases Nat.lt_or_ge j u with h2 | h2
      · refine .inr (.inl ?_)
        have hn := hna j _ _ _ _ hj hjo
        rcases updates_plain hP hu with ⟨_, e', _, _, k1, k3, k2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, k1, k2⟩
        · exact hO j u _ _ w (Nat.zero_le _) h2 (hw.lt_size k1) hj k1 hl k2 (.inl hn) (.inr ⟨e'.value, k3, k2, rfl⟩)
        · exact hO j u _ _ w (Nat.zero_le _) h2 (hw.lt_size k1) hj k1 hl k2 (.inl hn) (.inr ⟨0, k2, rfl⟩)
      · refine .inr (.inr ?_)
        rcases updates_plain hP hu with ⟨_, _, _, _, k1, _, k2, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, k1, k2⟩
        · rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
          · obtain ⟨i, si, i1, i2, i3⟩ := T.event u _ (Nat.le_trans hk₀ (Nat.le_of_lt h1)) (Nat.lt_trans h2 hj₀) k1 rfl
            exact (touch u _ _ _ _ i si k1 k2 h1 i1 i2 i3 (Nat.le_of_lt (T.lt i2 j2 h2))).1
          · exact hju
        · exfalso
          have h2 : u < j := Nat.lt_of_le_of_ne h2 (by rintro rfl; cases hj.symm.trans k1)
          obtain ⟨i, si, i1, i2, i3⟩ := T.event u _ (Nat.le_trans hk₀ (Nat.le_of_lt h1)) (Nat.lt_trans h2 hj₀) k1 rfl
          cases i3
          exact (h.steps i _ i1).clash (stay i (T.lt r2 i2 h1) (Nat.le_of_lt (T.lt i2 j2 h2))) hXl rfl
            ⟨Nat.le_refl _, by rw [hXs]; exact hon.2⟩ k2
  · rcases updates_plain hP hu with k1 | ⟨_, _, _, _, _, _, _, _, _, _, _, k1, k2, k3⟩
    · exact .inl k1
    · refine .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, k1, k2, k3, fun ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩ =>
      ?_⟩)
      rw [hdr] at h1
      cases h1

end Gabbro.Core.Lang.M0a
