module

public import Core.Trusted.Proofs.Ideal.MoveB.Seen

/-
  The words after the exchange of a quiet event with its neighbour: the same events update a word, give it the same
  values, and what surely survives to an event survived there before.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

namespace Level

theorem inside (L : Level x y f m o c) {a b k : Nat} (ha : f a ≠ m) (hb : b ≠ m) (hk : k ≠ m) (h1 : f a < k)
    (h2 : k < b) : a < f k ∧ f k < f b := by
  have h3 := (L.lt_iff ha hk).mpr h1
  rw [L.inv] at h3
  exact ⟨h3, (L.lt_iff hk hb).mpr h2⟩

theorem keepsAt (L : Level x y f m o c) {u : Nat} (h : x.KeepsAt u) : y.KeepsAt (f u) ∧ u ≠ m := by
  obtain ⟨d, b, n, g, ow, lb, k, p, du, ly, sh, h1, h2, h3⟩ := h
  have hu : u ≠ m := h2.elim (fun h => L.ne h rfl) fun ⟨_, h⟩ => L.ne h rfl
  refine ⟨⟨d, b, n, g, ow, lb, k, p, du, ly, sh, L.dur.trans h1, h2.imp (L.same rfl) fun ⟨n, h⟩ => ⟨n, L.same rfl h⟩,
    fun a c' s' g' o' l' k' p' d' y' q' h4 h5 h6 => ?_⟩, hu⟩
  have h7 : (x.event (f a) = some (.alloc c' b s' g' o' l' k' p' d' y' q') ∨
      ∃ content, x.event (f a) = some (.allocFresh c' b s' g' o' l' k' p' d' y' q' content)) ∧ f a ≠ m := by
    rcases h5 with h5 | ⟨n, h5⟩
    · exact ⟨Or.inl (L.back h5 rfl rfl).1, (L.back h5 rfl rfl).2⟩
    · exact ⟨Or.inr ⟨n, (L.back h5 rfl rfl).1⟩, (L.back h5 rfl rfl).2⟩
  rw [← L.inv a] at h4
  refine h3 _ _ _ _ _ _ _ _ _ _ _ ((L.lt_iff h7.2 hu).mp h4) h7.1 fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h8 h9
      =>
    ⟨fun h10 => ?_, fun n h10 => ?_⟩
  · obtain ⟨b1, b2⟩ := L.inside h7.2 hu (L.ne h10 rfl) h8 h9
    exact (h6 (f a') _ _ _ _ _ _ _ _ _ _ b1 b2).1 (L.same rfl h10)
  · obtain ⟨b1, b2⟩ := L.inside h7.2 hu (L.ne h10 rfl) h8 h9
    exact (h6 (f a') _ _ _ _ _ _ _ _ _ _ b1 b2).2 n (L.same rfl h10)

theorem keepsAt_back (L : Level x y f m o c) {u : Nat} (h : y.KeepsAt (f u)) : x.KeepsAt u := by
  have h1 := (L.symm.keepsAt h).1
  rw [L.inv] at h1
  exact h1

theorem writesAt (L : Level x y f m o c) {u l : Nat} (h : x.WritesAt u l) : y.WritesAt (f u) l := by
  rcases h with ⟨h, e, a, d, h1, h2⟩ | ⟨l', w, h, e, h1, h2, h3⟩ | ⟨h, e, v, w, h1, h2, h3⟩ | ⟨l', v, h1, h2⟩
  · exact Or.inl ⟨h, _, _, d, L.some_ h1, h2⟩
  · exact Or.inr (Or.inl ⟨l', f w, h, e, L.same rfl h1, h2, L.newest (L.ne h1 rfl) h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, e, v, f w, L.same rfl h1, h2, L.pending (L.ne h1 rfl) h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨l', v, L.same rfl h1, h2⟩))

theorem meets (L : Level x y f m o c) {u : Nat} {p : Bytes} (h : x.Meets u p) : y.Meets (f u) p := by
  intro h' e a d h1
  obtain ⟨_, _, h2, -⟩ := L.based h1
  rw [L.inv] at h2
  have h3 := h _ _ _ _ h2
  exact h3

theorem zeroes (L : Level x y f m o c) {u l : Nat} (h : x.Zeroes u l) : y.Zeroes (f u) l := by
  rcases h with ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, h1, h2, h3, h4⟩ | ⟨d, h, h1, h2⟩
  · exact Or.inl ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, L.same rfl h1, h2, h3, fun h5 => h4 (L.keepsAt_back h5)⟩
  · exact Or.inr ⟨d, h, L.same rfl h1, L.covers h2⟩

theorem freshAt (L : Level x y f m o c) {u l : Nat} (h : x.FreshAt u l) : y.FreshAt (f u) l ∧ u ≠ m := by
  obtain ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, n, h1, h2, h3, h4⟩ := h
  exact ⟨⟨d, b, s, g, ow, lb, k, p, du, ly, sh, n, L.same rfl h1, h2, h3, fun h5 => h4 (L.keepsAt_back h5)⟩, L.ne h1
      rfl⟩

theorem resetsAt (L : Level x y f m o c) {u l : Nat} (h : x.ResetsAt u l) : y.ResetsAt (f u) l ∧ u ≠ m := by
  obtain ⟨d, a, d', b, s, g, ow, lb, k, p, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hu := L.ne h1 rfl
  have ha : a ≠ m := h5.elim (fun ⟨_, _, _, h⟩ => L.ne h rfl) fun ⟨_, _, _, _, h⟩ => L.ne h rfl
  refine ⟨⟨d, f a, d', b, s, g, ow, lb, k, p, L.same rfl h1, h2, h3, h4, h5.imp
    (fun ⟨du, ly, sh, h⟩ => ⟨du, ly, sh, L.same rfl h⟩) fun ⟨du, ly, sh, n, h⟩ => ⟨du, ly, sh, n, L.same rfl h⟩,
    (L.lt_iff ha hu).mpr h6, fun a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h8 h9 => ⟨fun h10 => ?_, fun n h10 =>
        ?_⟩⟩, hu⟩
  · obtain ⟨b1, b2⟩ := L.back h10 rfl rfl
    obtain ⟨b3, b4⟩ := L.between ha hu b2 h8 h9
    exact (h7 _ _ _ _ _ _ _ _ _ _ _ b3 b4).1 b1
  · obtain ⟨b1, b2⟩ := L.back h10 rfl rfl
    obtain ⟨b3, b4⟩ := L.between ha hu b2 h8 h9
    exact (h7 _ _ _ _ _ _ _ _ _ _ _ b3 b4).2 n b1

theorem updates (L : Level x y f m o c) {u l : Nat} (h : x.Updates u l) : y.Updates (f u) l := by
  rcases h with h | h | h | h | ⟨v, h⟩
  · exact Or.inl (L.writesAt h)
  · exact Or.inr (Or.inl (L.zeroes h))
  · exact Or.inr (Or.inr (Or.inl (L.freshAt h).1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (L.resetsAt h).1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, L.same rfl h⟩)))

theorem updates_back (L : Level x y f m o c) {u l : Nat} (h : y.Updates u l) : x.Updates (f u) l := L.symm.updates h

theorem updateValue (L : Level x y f m o c) {u l v : Nat} (h : x.UpdateValue u l v) : y.UpdateValue (f u) l v := by
  rcases h with ⟨h, e, a, d, h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, n, h1, h2⟩ | ⟨n, h1, h2⟩ |
    ⟨n, h1⟩ | ⟨l', w, h, e, h1, h2, h3⟩ | ⟨h, e, v', w, h1, h2, h3⟩ | ⟨l', v', h1, h2⟩
  · exact Or.inl ⟨h, _, _, d, L.some_ h1, h2⟩
  · refine Or.inr (Or.inl ⟨?_, h2⟩)
    rcases h1 with ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, h1⟩ | ⟨d, h, h1⟩
    · exact Or.inl ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, L.same rfl h1⟩
    · exact Or.inr ⟨d, h, L.same rfl h1⟩
  · exact Or.inr (Or.inr (Or.inl ⟨d, b, s, g, ow, lb, k, p, du, ly, sh, n, L.same rfl h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, (L.resetsAt h1).1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, L.same rfl h1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l', f w, h, e, L.same rfl h1, h2,
      L.newest (L.ne h1 rfl) h3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, e, v', f w, L.same rfl h1, h2,
      L.pending (L.ne h1 rfl) h3⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l', v', L.same rfl h1, h2⟩))))))

theorem seedVal (L : Level x y f m o c) (l : Nat) : y.seedVal l = x.seedVal l := by
  unfold Execution.seedVal
  rw [L.dur, L.img]

/-- A value read from an update stays its value, and the update keeps its place before the reader. -/
theorem readValue (L : Level x y f m o c) {l v j : Nat} {rf : Option Nat} (hr : ∀ w, rf = some w → w < j)
    (h : ReadValue x l rf v) : ReadValue y l (rf.map (cite f j)) v := by
  cases rf with
  | none => exact h.trans (L.seedVal l).symm
  | some w =>
      show y.UpdateValue (cite f j w) l v
      rw [Swapped.cite_lt f (hr w rfl)]
      exact L.updateValue h

theorem persists (L : Level x y f m o c) {p l : Nat} (h : x.Persists p l) : y.Persists (f p) l ∧ p ≠ m := by
  rcases h with ⟨d, h, h1, h2⟩ | h1
  · exact ⟨Or.inl ⟨d, h, L.same rfl h1, L.covers h2⟩, L.ne h1 rfl⟩
  · exact ⟨Or.inr (L.same rfl h1), L.ne h1 rfl⟩

theorem mustPersist (L : Level x y f m o c) {u l k : Nat} (hk : k ≠ m) (h : x.MustPersist u l k) :
    y.MustPersist (f u) l (f k) := by
  obtain ⟨p, d, h, h1, h2, h3, h4, h5⟩ := h
  have hp := L.ne h1 rfl
  exact ⟨f p, d, h, L.same rfl h1, L.covers h2, (L.hb _ _ hp).mpr h3, (L.hb _ _ hk).mpr h4, L.unfallen hp h5⟩

end Level

namespace Exchanged

/-- Where the neighbours stand. -/
theorem places (K : Exchanged x y f m o c) : m = o + 1 ∧ f m = o ∧ f o = m ∧ ∀ k, k ≠ m → k ≠ o → f k = k :=
  ⟨K.loose.after, K.at_m, K.at_o, K.else_⟩

/-- An event the quiet one passes, or one it does not. -/
theorem before (K : Exchanged x y f m o c) {k : Nat} (h : k < m) (ho : k ≠ o) : f k = k ∧ k < o := by
  have h1 := K.loose.after
  exact ⟨K.else_ k (Nat.ne_of_lt h) ho, by omega⟩

theorem lt_of (K : Exchanged x y f m o c) {a b : Nat} (h : ¬ (a = o ∧ b = m)) (h1 : a < b) : f a < f b :=
  (K.lt a b (fun ⟨h2, h3⟩ => by have := K.loose.after; omega) h).mpr h1

/-- What may survive a crash may survive it after the exchange. -/
theorem mayPersist (K : Exchanged x y f m o c) {u l k : Nat} (hk : k ≠ m) (h : x.MayPersist u l k) :
    y.MayPersist (f u) l (f k) := by
  have L := K.level
  rcases h with h | h | h | ⟨v, h⟩ | ⟨p, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩ | ⟨p, h1, h2, h3, h4⟩ | ⟨l', v, h1, h2⟩
  · exact Or.inl (L.zeroes h)
  · exact Or.inr (Or.inl (L.freshAt h).1)
  · exact Or.inr (Or.inr (Or.inl (L.resetsAt h).1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, L.same rfl h⟩)))
  · obtain ⟨h6, h7⟩ := L.persists h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f p, h6, fun h8 => h2 (K.hb_bwd h8), (L.hb _ _ hk).mpr h3,
      L.unfallen h7 h4, K.lt_of (fun h8 => h7 h8.2) h5⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨L.writesAt h1, L.unfallen hk h2⟩)))))
  · obtain ⟨h6, h7⟩ := L.persists h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f p, h6, (L.hb _ _ h7).mpr h2, (L.hb _ _ hk).mpr h3,
      L.unfallen h7 h4⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l', v, L.same rfl h1, h2⟩))))))

theorem survives (K : Exchanged x y f m o c) {u l j : Nat} (h : x.Survives u l j) : y.Survives (f u) l (f j) := by
  intro k h1 h2 h3
  obtain ⟨h4, h5⟩ := K.level.symm.fell h1
  have h6 : f k ≠ m := fun h => h5 (by rw [← h, K.inv])
  have h7 := K.mayPersist h6 (h (f k) h4 (K.hb_bwd (by rw [K.inv]; exact h2)) (K.hb_bwd (by rw [K.inv]; exact h3)))
  rw [K.inv] at h7
  exact h7

/-- A crash before an event stays before it. -/
theorem crash_keeps (K : Exchanged x y f m o c) {k j : Nat} (hk : Fell x k) (hj : ∃ e, x.event j = some e) (h : k < j) :
    Hb y (f k) (f j) := by
  obtain ⟨e, he⟩ := hj
  refine K.crash_out (K.level.fell hk).1 ⟨_, K.some_ he⟩ (K.lt_of (fun ⟨h1, _⟩ => ?_) h)
  rw [h1] at hk
  exact hk.elim K.noCrash.1 K.noCrash.2

theorem crashBetween (K : Exchanged x y f m o c) {a j : Nat} (hj : ∃ e, x.event j = some e) (h : x.CrashBetween a j) :
    y.CrashBetween (f a) (f j) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  exact ⟨f k, (K.level.fell h1).1, (K.level.hb _ _ (K.level.fell h1).2).mpr h2,
    K.crash_keeps h1 hj (K.wf.hbForward _ _ h3)⟩

theorem crashBetween_back (K : Exchanged x y f m o c) {a j : Nat} (h : y.CrashBetween (f a) (f j)) :
    x.CrashBetween a j := by
  obtain ⟨k, h1, h2, h3⟩ := h
  exact ⟨f k, (K.level.symm.fell h1).1, K.hb_bwd (by rw [K.inv]; exact h2), K.hb_bwd (by rw [K.inv]; exact h3)⟩

/-- What surely survives to an event after the exchange did so before. -/
theorem surely_back (K : Exchanged x y f m o c) {u l j : Nat} (hj : ∃ e, x.event j = some e)
    (h : y.SurelySurvives (f u) l (f j)) : x.SurelySurvives u l j := by
  intro k h1 h2 h3
  have h4 := K.level.fell h1
  have h5 := h (f k) h4.1 ((K.level.hb _ _ h4.2).mpr h2) (K.crash_keeps h1 hj (K.wf.hbForward _ _ h3))
  have h6 := K.level.symm.mustPersist (K.level.fm h4.2) h5
  rw [K.inv, K.inv] at h6
  exact h6

/-- No update that surely holds comes between: read back. -/
theorem overwritten (K : Exchanged x y f m o c) {l j : Nat} (hj : ∃ e, x.event j = some e) {w : Nat} {M : Nat → Prop}
    (h : ∀ u, x.Updates u l → M u → Hb x w u → Hb x u j → ¬ x.SurelySurvives u l j) :
    ∀ u, y.Updates u l → M (f u) → Hb y (f w) u → Hb y u (f j) → ¬ y.SurelySurvives u l (f j) := by
  intro u h1 h0 h2 h3 h4
  rw [← K.inv u] at h2 h3 h4
  exact h _ (K.level.updates_back h1) h0 (K.hb_bwd h2) (K.hb_bwd h3) (K.surely_back hj h4)

theorem unwritten (K : Exchanged x y f m o c) {l j : Nat} (hj : ∃ e, x.event j = some e) {M : Nat → Prop}
    (h : ∀ u, x.Updates u l → M u → Hb x u j → ¬ x.SurelySurvives u l j) :
    ∀ u, y.Updates u l → M (f u) → Hb y u (f j) → ¬ y.SurelySurvives u l (f j) := by
  intro u h1 h0 h3 h4
  rw [← K.inv u] at h3 h4
  exact h _ (K.level.updates_back h1) h0 (K.hb_bwd h3) (K.surely_back hj h4)

/-- A word read at an event is read there after the exchange, if its update stays before the reader. -/
theorem readsAt_named (K : Exchanged x y f m o c) {l j v : Nat} {rf : Option Nat} (hj : ∃ e, x.event j = some e)
    (ho : ∀ w, rf = some w → w < j → f w < f j) (h : ReadsAt x j l rf v) : ReadsAt y (f j) l (rf.map (cite f j)) v := by
  cases rf with
  | none =>
      exact ⟨h.1.trans (K.level.seedVal l).symm, fun u h1 => K.unwritten hj (M := fun _ => True) (fun u h2 _ => h.2 u
          h2) u h1 trivial⟩
  | some w =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      show y.Updates (cite f j w) l ∧ y.UpdateValue (cite f j w) l v ∧ cite f j w < f j ∧ ¬ Hb y (f j) (cite f j w) ∧
        y.Survives (cite f j w) l (f j) ∧
        ∀ u, y.Updates u l → Hb y (cite f j w) u → Hb y u (f j) → ¬ y.SurelySurvives u l (f j)
      rw [Swapped.cite_lt f h3]
      exact ⟨K.level.updates h1, K.level.updateValue h2, ho w rfl h3,
        fun h7 => h4 (K.hb_bwd h7), K.survives h5,
        fun u h7 => K.overwritten hj (M := fun _ => True) (fun u h8 _ => h6 u h8) u h7 trivial⟩

/-- A word read at an event is read there after the exchange, if the neighbour the reader passes updates it not. -/
theorem readsAt (K : Exchanged x y f m o c) {l j v : Nat} {rf : Option Nat} (hj : ∃ e, x.event j = some e)
    (ho : j = m → ¬ x.Updates o l) (h : ReadsAt x j l rf v) : ReadsAt y (f j) l (rf.map (cite f j)) v :=
  K.readsAt_named hj (fun w h1 h2 => K.lt_of (fun h7 => ho h7.2 (by subst h1; exact h7.1 ▸ h.1)) h2) h

theorem authIdx (K : Exchanged x y f m o c) {d : Ctx} {j : Nat} (hj : j ≠ m) {t t' : TCtl} (ht : t'.reg = t.reg)
    {a : Option Reg} {ai : Option Nat} (h : AuthIdx x d j t a ai) : AuthIdx y d (f j) t' a (ai.map (cite f j)) := by
  cases a with
  | none => rw [show ai = none from h]; rfl
  | some q =>
      have L := K.level
      rcases h with ⟨k, msg, rfl, h1, h2, h3, h4, h5⟩ | ⟨rfl, h1⟩
      · have hk := L.ne h1 rfl
        refine Or.inl ⟨f k, msg, congrArg some (Swapped.cite_lt f (K.wf.hbForward _ _ h3)), L.same rfl h1,
          by rw [ht]; exact h2, (L.hb _ _ hj).mpr h3, fun h6 => h4 (L.crashBetween_back hj h6), fun k' msg' h6 h7 h8
              h9 => ?_⟩
        obtain ⟨b1, b2⟩ := L.back h6 rfl rfl
        rw [ht] at h7
        refine (h5 (f k') msg' b1 h7 ((L.hb _ _ hj).mp (by rw [L.inv]; exact h8)) fun h10 => h9 ?_).imp
          (fun h10 => by rw [← h10, L.inv]) fun h10 => ?_
        · have h11 := L.crashBetween hj h10
          rw [L.inv] at h11
          exact h11
        · have h11 := (L.hb _ _ hk).mpr h10
          rw [L.inv] at h11
          exact h11
      · refine Or.inr ⟨congrArg some (if_pos rfl), fun k' msg h6 h7 h8 => ?_⟩
        obtain ⟨b1, b2⟩ := L.back h6 rfl rfl
        rw [ht] at h7
        have h11 := L.crashBetween hj (h1 (f k') msg b1 h7 ((L.hb _ _ hj).mp (by rw [L.inv]; exact h8)))
        rw [L.inv] at h11
        exact h11

end Exchanged

end Gabbro.Core.Axiomatic
