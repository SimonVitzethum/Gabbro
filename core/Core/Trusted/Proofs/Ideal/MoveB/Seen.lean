module

public import Core.Trusted.Proofs.Ideal.MoveB.Order

/-
  What a step reads at an event other than the quiet one is the same before and after the exchange: creations, ends,
  handles held, domains, updates of a word and what of them survives (`Level`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- Two exchanged executions with the same order before every event but the quiet one: the relation goes both ways. -/
structure Level (x y : Execution) (f : Nat → Nat) (m o : Nat) (c : Ctx) : Prop extends Swapped x y f m o c where
  hb : ∀ a b, b ≠ m → (Hb y (f a) (f b) ↔ Hb x a b)

theorem Exchanged.level (K : Exchanged x y f m o c) : Level x y f m o c :=
  ⟨K.toSwapped, fun _ _ hb => ⟨K.hb_bwd, K.hb_fwd hb⟩⟩

/-- A crash at `k`. -/
def Fell (x : Execution) (k : Nat) : Prop := x.event k = some .crash ∨ x.event k = some .crashWarm

namespace Level

theorem symm (L : Level x y f m o c) : Level y x f (f m) (f o) c :=
  ⟨L.toSwapped.symm, fun a b hb => by
    have h := L.hb (f a) (f b) fun h1 => hb (by rw [← h1, L.inv])
    rw [L.inv, L.inv] at h
    exact h.symm⟩

theorem fm (L : Level x y f m o c) {k : Nat} (h : k ≠ m) : f k ≠ f m := fun h1 => h (L.inj h1)

theorem fell (L : Level x y f m o c) {k : Nat} (h : Fell x k) : Fell y (f k) ∧ k ≠ m :=
  ⟨h.imp (L.same rfl) (L.same rfl), h.elim (fun h => L.ne h rfl) fun h => L.ne h rfl⟩

theorem crashBetween (L : Level x y f m o c) {a b : Nat} (hb : b ≠ m) (h : x.CrashBetween a b) :
    y.CrashBetween (f a) (f b) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := L.fell h1
  exact ⟨f k, h4, (L.hb _ _ h5).mpr h2, (L.hb _ _ hb).mpr h3⟩

/-- What holds the other way round, at the old places. -/
theorem crashBetween_back (L : Level x y f m o c) {a b : Nat} (hb : b ≠ m) (h : y.CrashBetween (f a) (f b)) :
    x.CrashBetween a b := by
  have h1 := L.symm.crashBetween (L.fm hb) h
  rw [L.inv, L.inv] at h1
  exact h1

theorem unfallen (L : Level x y f m o c) {a b : Nat} (hb : b ≠ m) (h : x.NoCrashBetween a b) :
    y.NoCrashBetween (f a) (f b) := by
  intro k h1 h2 h3
  obtain ⟨h4, h5⟩ := L.symm.fell h1
  have h6 : f k ≠ m := fun h => h5 (by rw [← h, L.inv])
  refine h (f k) h4 ((L.hb _ _ h6).mp (by rw [L.inv]; exact h2)) ((L.hb _ _ hb).mp (by rw [L.inv]; exact h3))

theorem created (L : Level x y f m o c) {a b s g ow l p : Nat} {k : CellKind} (h : x.Created a b s g ow l k p) :
    y.Created (f a) b s g ow l k p ∧ a ≠ m := by
  rcases h with ⟨d, du, ly, sh, h⟩ | ⟨d, du, ly, sh, n, h⟩
  · exact ⟨Or.inl ⟨d, du, ly, sh, L.same rfl h⟩, L.ne h rfl⟩
  · exact ⟨Or.inr ⟨d, du, ly, sh, n, L.same rfl h⟩, L.ne h rfl⟩

theorem covers (L : Level x y f m o c) {h : Handle} {l : Nat} (hc : x.Covers h l) : y.Covers h l := by
  obtain ⟨n, s, ow, lb, k, p, h1, h2⟩ := hc
  exact ⟨f n, s, ow, lb, k, p, (L.created h1).1, h2⟩

theorem frees (L : Level x y f m o c) {a b g : Nat} (h : x.Frees a b g) : y.Frees (f a) b g ∧ a ≠ m := by
  obtain ⟨d, h', du, sh, h1, h2⟩ := h
  exact ⟨⟨d, h', du, sh, L.same rfl h1, h2⟩, L.ne h1 rfl⟩

theorem revoked (L : Level x y f m o c) {b g j : Nat} (hj : j ≠ m) (h : x.RevokedBefore b g j) :
    y.RevokedBefore b g (f j) := by
  obtain ⟨r, d, h', sh, h1, h2, h3⟩ := h
  exact ⟨f r, d, h', sh, (L.lt_iff (L.ne h2 rfl) hj).mpr h1, L.same rfl h2, h3⟩

theorem revoked_back (L : Level x y f m o c) {b g j : Nat} (hj : j ≠ m) (h : y.RevokedBefore b g (f j)) :
    x.RevokedBefore b g j := by
  have h1 := L.symm.revoked (L.fm hj) h
  rw [L.inv] at h1
  exact h1

theorem ends_ (L : Level x y f m o c) {a b g : Nat} (h : x.Ends a b g) : y.Ends (f a) b g ∧ a ≠ m := by
  rcases h with ⟨d, h', du, sh, h1, h2, h3, h4⟩ | ⟨d, h', sh, h1, h2⟩ | ⟨d, h', sh, h1, h2⟩
  · have h5 := L.ne h1 rfl
    exact ⟨Or.inl ⟨d, h', du, sh, L.same rfl h1, h2, h3, fun h6 => h4 (L.revoked_back h5 h6)⟩, h5⟩
  · exact ⟨Or.inr (Or.inl ⟨d, h', sh, L.same rfl h1, h2⟩), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr ⟨d, h', sh, L.same rfl h1, h2⟩), L.ne h1 rfl⟩

/-- What ends a cell in the exchanged execution ended it before. -/
theorem ends_back (L : Level x y f m o c) {a b g : Nat} (h : y.Ends a b g) : x.Ends (f a) b g ∧ f a ≠ m := by
  obtain ⟨h1, h2⟩ := L.symm.ends_ h
  exact ⟨h1, fun h => h2 (by rw [← h, L.inv])⟩

theorem ended (L : Level x y f m o c) {b g j : Nat} (hj : j ≠ m) (h : x.EndedBefore b g j) :
    y.EndedBefore b g (f j) := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := L.ends_ h2
  exact ⟨f r, (L.lt_iff h4 hj).mpr h1, h3⟩

theorem ended_back (L : Level x y f m o c) {b g j : Nat} (hj : j ≠ m) (h : y.EndedBefore b g (f j)) :
    x.EndedBefore b g j := by
  have h1 := L.symm.ended (L.fm hj) h
  rw [L.inv] at h1
  exact h1

theorem losesSelf (L : Level x y f m o c) {d : Ctx} {h : Handle} {l : Nat} (hl : x.LosesSelf d h l) :
    y.LosesSelf d h (f l) ∧ l ≠ m := by
  rcases hl with ⟨d', a, sh, h', h1, h2⟩ | ⟨sh, h1⟩ | ⟨d', sh, h1⟩
  · exact ⟨Or.inl ⟨d', _, sh, h', L.some_ h1, h2⟩, L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inl ⟨sh, L.same rfl h1⟩), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr ⟨d', sh, L.same rfl h1⟩), L.ne h1 rfl⟩

theorem loses (L : Level x y f m o c) {d : Ctx} {h : Handle} {l : Nat} (hl : x.Loses d h l) :
    y.Loses d h (f l) ∧ l ≠ m := by
  rcases hl with ⟨d', a, sh, h1⟩ | ⟨du, sh, h1⟩ | ⟨sh, h1⟩ | ⟨sh, h1⟩ | ⟨h0, sh, h1, h2⟩ | ⟨sh, h1⟩ | h1 | h1 | h1 |
    ⟨c₀, hs, sh, h1⟩ | ⟨d', sh, h1⟩
  · exact ⟨Or.inl ⟨d', _, sh, L.some_ h1⟩, L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inl ⟨du, sh, L.same rfl h1⟩), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨sh, L.same rfl h1⟩)), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨sh, L.same rfl h1⟩))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, sh, L.same rfl h1, h2⟩)))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sh, L.same rfl h1⟩))))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L.same rfl h1))))))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L.same rfl h1)))))))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L.same rfl h1))))))))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c₀, hs, sh, L.same rfl h1⟩))))))))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨d', sh, L.same rfl h1⟩))))))))), L.ne h1 rfl⟩

theorem gives (L : Level x y f m o c) {d : Ctx} {h : Handle} {l : Nat} (hl : x.Gives d h l) :
    y.Gives d h (f l) ∧ l ≠ m := by
  rcases hl with ⟨s, ow, lb, k, p, du, ly, sh, h1, h2⟩ | ⟨s, ow, lb, k, p, du, ly, sh, n, h1, h2⟩ | ⟨d', a, sh, h1⟩ |
    ⟨d', sh, h1⟩ | ⟨h0, sh, h1, h2⟩ | ⟨c', hs, sh, h1, h2⟩
  · exact ⟨Or.inl ⟨s, ow, lb, k, p, du, ly, sh, L.same rfl h1, h2⟩, L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inl ⟨s, ow, lb, k, p, du, ly, sh, n, L.same rfl h1, h2⟩), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨d', _, sh, L.some_ h1⟩)), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨d', sh, L.same rfl h1⟩))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, sh, L.same rfl h1, h2⟩)))), L.ne h1 rfl⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', hs, sh, L.same rfl h1, h2⟩)))), L.ne h1 rfl⟩

theorem liveAt (L : Level x y f m o c) {b g j : Nat} (hj : j ≠ m) (h : x.LiveAt j b g) : y.LiveAt (f j) b g := by
  obtain ⟨a, s, ow, lb, k, p, h1, h2, h3, h4⟩ := h
  refine ⟨f a, s, ow, lb, k, p, (L.created h1).1, (L.hb _ _ hj).mpr h2, fun h5 => h3 (L.crashBetween_back hj h5),
    fun r hr => ?_⟩
  obtain ⟨h5, h6⟩ := L.ends_back hr
  refine (h4 _ h5).imp (fun h7 => by rw [← h7, L.inv]) fun h7 => ?_
  have h8 := (L.hb _ _ h6).mpr h7
  rw [L.inv] at h8
  exact h8

theorem holds (L : Level x y f m o c) {d : Ctx} {h : Handle} {j : Nat} (hj : j ≠ m) (hh : x.Holds d h j) :
    y.Holds d h (f j) := by
  obtain ⟨s, h1, h2, h3⟩ := hh
  refine ⟨f s, (L.hb _ _ hj).mpr h1, (L.gives h2).1, fun l h4 h5 h6 => ?_⟩
  obtain ⟨h7, h8⟩ := L.symm.loses h6
  have h9 : f l ≠ m := fun h => h8 (by rw [← h, L.inv])
  exact h3 (f l) ((L.hb _ _ h9).mp (by rw [L.inv]; exact h4)) ((L.hb _ _ hj).mp (by rw [L.inv]; exact h5)) h7

theorem staleBefore (L : Level x y f m o c) {hw : Hw} {d : Ctx} {h : Handle} {j : Nat} (hj : j ≠ m)
    (hs : x.StaleBefore hw d h j) : y.StaleBefore hw d h (f j) := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := hs
  have hr : r ≠ m := h2.elim (fun h => (L.ends_ h).2) fun h => (L.losesSelf h).2
  refine ⟨f r, (L.lt_iff hr hj).mpr h1, h2.imp (fun h => (L.ends_ h).1) fun h => (L.losesSelf h).1,
    fun k h6 h7 h8 => ?_, fun k h6 h7 h8 => ?_, h5.imp_right fun ⟨h6, h7, h', h8, h9, h10⟩ =>
      ⟨(L.ends_ h6).1, fun q c' h1' sh h11 h12 => ?_, h', h8, h9, L.holds hj h10⟩⟩
  · obtain ⟨b1, b2⟩ := L.back h8 rfl rfl
    obtain ⟨b3, b4⟩ := L.between hr hj b2 h6 h7
    exact h3 _ b3 b4 b1
  · obtain ⟨b1, b2⟩ := L.back h8 rfl rfl
    obtain ⟨b3, b4⟩ := L.between hr hj b2 h6 h7
    exact h4 _ b3 b4 b1
  · obtain ⟨b1, b2⟩ := L.back h12 rfl rfl
    rw [← L.inv q] at h11
    exact h7 _ c' h1' sh ((L.lt_iff b2 hj).mp h11) b1

theorem startedAt (L : Level x y f m o c) {d : Ctx} {j : Nat} (hj : j ≠ m) (h : x.StartedAt d j) :
    y.StartedAt d (f j) := by
  rcases h with h | ⟨s, c₀, d', h1, h2, h3⟩
  · exact Or.inl h
  · have hs := L.ne h1 rfl
    exact Or.inr ⟨f s, c₀, d', L.same rfl h1, (L.lt_iff hs hj).mpr h2, L.calm hs hj h3⟩

theorem startDomain (L : Level x y f m o c) {d : Ctx} {j dm : Nat} (hj : j ≠ m) (h : x.StartDomainAt d j dm) :
    y.StartDomainAt d (f j) dm := by
  rcases h with ⟨s, c0, h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨f s, c0, L.same rfl h1, (L.hb _ _ hj).mpr h2, fun t c1 d' h4 h5 h6 => ?_⟩
    obtain ⟨b1, b2⟩ := L.back h4 rfl rfl
    exact h3 _ c1 d' b1 ((L.hb _ _ b2).mp (by rw [L.inv]; exact h5)) ((L.hb _ _ hj).mp (by rw [L.inv]; exact h6))
  · refine Or.inr ⟨fun s c0 d' h4 h5 => ?_, by rw [L.dom0]; exact h2⟩
    exact h1 _ c0 d' (L.back h4 rfl rfl).1 ((L.hb _ _ hj).mp (by rw [L.inv]; exact h5))

theorem po_back (L : Level x y f m o c) {a b : Nat} : y.po a b ↔ x.po (f a) (f b) := by rw [← L.po, L.inv, L.inv]

theorem domainAt (L : Level x y f m o c) {d : Ctx} {j dm : Nat} (hj : j ≠ m) (h : x.DomainAt d j dm) :
    y.DomainAt d (f j) dm := by
  rcases h with ⟨s, sh, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨f s, sh, (L.po _ _).mpr h1, L.same rfl h2, fun h5 => h3 (L.crashBetween_back hj h5),
      fun t d' sh' h5 h6 h7 => ?_⟩
    refine h4 (f t) d' sh' ?_ ?_ (L.back h7 rfl rfl).1
    · have h8 := L.po_back.mp h5; rw [L.inv] at h8; exact h8
    · have h8 := L.po_back.mp h6; rw [L.inv] at h8; exact h8
  · refine Or.inr ⟨fun s d' sh h5 h6 => ?_, L.startDomain hj h2⟩
    have h8 := L.po_back.mp h5
    rw [L.inv] at h8
    have h9 := L.crashBetween hj (h1 _ d' sh h8 (L.back h6 rfl rfl).1)
    rw [L.inv] at h9
    exact h9

theorem cellLabel (L : Level x y f m o c) {h : Handle} {j lb : Nat} (hj : j ≠ m) (hc : x.CellLabel j h lb) :
    y.CellLabel (f j) h lb := by
  rcases hc with ⟨a, s, ow, k, p, st, h1, h2, h3⟩ | ⟨h1, h2⟩
  · obtain ⟨h4, h5⟩ := L.created h2
    exact Or.inl ⟨f a, s, ow, k, p, st, (L.lt_iff h5 hj).mpr h1, h4, by rw [L.cells hj]; exact h3⟩
  · refine Or.inr ⟨fun a s ow l k p st ⟨h3, h4, h5⟩ => ?_, h2⟩
    obtain ⟨h6, h7⟩ := L.symm.created h4
    have h8 : f a ≠ m := fun h => h7 (by rw [← h, L.inv])
    rw [L.cells hj] at h5
    exact h1 (f a) s ow l k p st ⟨(L.lt_iff h8 hj).mp (by rw [L.inv]; exact h3), h6, h5⟩

end Level

end Gabbro.Core.Axiomatic
