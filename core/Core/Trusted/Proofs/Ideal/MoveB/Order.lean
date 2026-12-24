module

public import Core.Trusted.Proofs.Ideal.MoveB.Synced

/-
  Happens-before and an exchange of neighbours: no event but the quiet one gains or loses a past.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- What the exchange asks of the two neighbours: the quiet event `m` of `c` stands after `o` in `x`, `o` is no event of
    `c`, no end of `c` and no start of it, and `c` is a context of the program that runs. -/
structure Loose (x : Execution) (m o : Nat) (c : Ctx) : Prop where
  after : m = o + 1
  other : ∀ e, x.event o = some e → e.ctx = c → e.ofHw = true
  goes : ∀ d hs shp, x.event o ≠ some (.preempt d c hs shp)
  begun : ∀ d d', x.event o ≠ some (.spawn d c d')
  known : c = 0 ∨ ∃ s c₀ d, s < m ∧ x.event s = some (.spawn c₀ c d)

/-- An exchange of neighbours with what it asks of them. -/
structure Exchanged (x y : Execution) (f : Nat → Nat) (m o : Nat) (c : Ctx) : Prop extends Swapped x y f m o c where
  loose : Loose x m o c
  wf : x.WellFormed

namespace Exchanged

/-- Program order goes forward in the exchanged execution. -/
theorem po_lt (K : Exchanged x y f m o c) (a b : Nat) (h1 : y.po a b) : a < b := by
  have h2 := (K.toSwapped.symm.po a b).mpr h1
  have h3 := K.wf.hbForward _ _ (.po h2)
  have h4 := K.lt (f a) (f b) (fun ⟨h5, h6⟩ => by have := K.loose.after; omega) fun ⟨h5, h6⟩ => by
    rw [h5, h6] at h2
    obtain ⟨h7, h8⟩ := K.wf.poIn _ _ h2
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((K.wf.domain o).mpr h7)
    obtain ⟨q, hq, hs, hc⟩ := K.quiet
    have h9 := K.loose.other e he ((K.wf.poSameCtx _ _ _ _ h2 he hq).trans hc)
    exact Bool.false_ne_true ((K.wf.poProgram _ _ _ _ h2 he hq).1.symm.trans h9)
  rw [K.inv, K.inv] at h4
  exact h4.mpr h3

/-- Where the neighbour synchronises with the quiet event it synchronises with what the quiet event does. -/
theorem past (K : Exchanged x y f m o c) (h : Edge x o m) {b : Nat} (hb : Edge x m b) : Edge y (f o) (f b) := by
  have hom : m = o + 1 := K.loose.after
  obtain ⟨q, hq, hs, hc⟩ := K.quiet
  have hqh : q.ofHw = false := by cases q <;> first | rfl | cases hs
  have hlt : m < b := K.wf.hbForward _ _ hb.hb
  have hbm : b ≠ m := by omega
  have hob : f o < f b := by rw [K.at_o, K.else_ b hbm (by omega)]; exact hlt
  -- the neighbour passes a handle to `c`
  have given : (∃ d h a shp, x.event o = some (.grant d c h a shp)) ∨ ∃ d h shp, x.event o = some (.share d c h shp)
      := by
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := K.wf.poIn _ _ h
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((K.wf.domain o).mpr h1)
      have h3 := K.wf.poSameCtx _ _ _ _ h he hq
      have h4 := (K.wf.poProgram _ _ _ _ h he hq).1
      rw [K.loose.other e he (h3.trans hc)] at h4
      cases h4
    · rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, k1, k2, k3, k4, k5, k6, k7, k8⟩ | H |
        ⟨c1, c2, d, e, k1, k2, k3, k4, k5⟩ | ⟨c1, c2, shp, k1, k2, k3⟩ |
        ⟨k1, ⟨c1, c2, hs, e, shp, k2, k3, k4⟩ | ⟨c1, c2, hs, c3, shp, k2, k3⟩⟩ |
        ⟨hd, e, a1, d, c1, h2, shp, k1, k2, -⟩ | ⟨hd, e, c1, h2, shp, k1, k2, -⟩ |
        ⟨hd, c1, dd, a1, shp, c2, h2, s2, k1, k2, -⟩ | ⟨hd, c1, dd, shp, c2, h2, s2, k1, k2, -⟩ | ⟨hd, e, l, k1, k2⟩ |
        ⟨hd, e, v, k1, k2, k3⟩ | ⟨c1, c2, hs, hd, shp, s2, k1, k2, -⟩ | H
      · cases hq.symm.trans k2
        exact (Bool.false_ne_true ((plain_order (Bool.and_eq_true_iff.mp hs).1).2.symm.trans k5)).elim
      · rw [K.handx] at H
        rcases H.2 with ⟨c1, c2, l, r, -, h2, -⟩ | ⟨c1, d, hd, au, shp, e, h1, h2, h3, -⟩ | ⟨-, h2⟩ |
          ⟨c1, d, hd, shp, e, h1, h2, h3, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, _, h2, -⟩ |
          ⟨c1, q, msg, h1, h2, h3⟩ | ⟨h1, -⟩ | ⟨c1, c2, l, h1, h2⟩
        · cases hq.symm.trans h2; cases hs
        · cases hq.symm.trans h2; subst h3; rw [hc] at h1; exact Or.inl ⟨_, _, _, _, h1⟩
        · rcases h2 with h2 | h2 <;> (cases hq.symm.trans h2; cases hs)
        · cases hq.symm.trans h2; subst h3; rw [hc] at h1; exact Or.inr ⟨_, _, _, h1⟩
        · rcases h2 with h2 | ⟨_, h2⟩ <;> (cases hq.symm.trans h2; cases hs)
        · cases hq.symm.trans h2; cases hs
        · exact (h1.elim K.noCrash.1 K.noCrash.2).elim
        · cases hq.symm.trans h2; cases hs
      · cases hq.symm.trans k3
        rw [← k4, hc] at k2
        exact (K.loose.begun _ _ k2).elim
      · cases hq.symm.trans k2; cases hs
      · cases hq.symm.trans k2; cases hs
      · cases hq.symm.trans k3; cases hs
      iterate 7 (cases hq.symm.trans k2; cases hs)
      · obtain ⟨-, e, h1, h2⟩ := H.loud
        cases hq.symm.trans h1
        exact (Bool.false_ne_true (h2.symm.trans hs)).elim
  have give : ∀ e, x.event b = some e → e.ctx = c → e.ofHw = false → Edge y (f o) (f b) := by
    intro e he h1 hw
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [K.handy]
    refine ⟨hob, ?_⟩
    rcases given with ⟨d, h, a, shp, h2⟩ | ⟨d, h, shp, h2⟩
    · exact Or.inr (Or.inl ⟨d, c, h, _, shp, _, K.some_ h2, K.some_ he, (Ev.recite_ctx _ _).trans h1,
        (Ev.recite_ofHw _ _).trans hw⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, c, h, shp, _, K.same rfl h2, K.some_ he, (Ev.recite_ctx _ _).trans h1,
        (Ev.recite_ofHw _ _).trans hw⟩)))
  have there : ∃ e, x.event o = some e := by
    rcases given with ⟨d, h, a, shp, h2⟩ | ⟨d, h, shp, h2⟩ <;> exact ⟨_, h2⟩
  have over : (x.event b = some .crash ∨ x.event b = some .crashWarm) → Edge y (f o) (f b) := by
    intro h1
    obtain ⟨e, he⟩ := there
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [K.handy]
    exact ⟨hob, Or.inr (Or.inr (Or.inl ⟨⟨_, K.some_ he⟩, h1.imp (K.same rfl) (K.same rfl)⟩))⟩
  have out : ∀ e : Ev, e.ctx = c → e.ctx ≠ 0 → ¬ (¬ ∃ s c₀ d, s < b ∧ x.event s = some (.spawn c₀ e.ctx d)) := by
    intro e h1 h2 h3
    rw [h1] at h2 h3
    obtain ⟨s, c₀, d, h4, h5⟩ := K.loose.known.resolve_left h2
    exact h3 ⟨s, c₀, d, Nat.lt_trans h4 hlt, h5⟩
  rcases hb with hb | hb
  · obtain ⟨h1, h2⟩ := K.wf.poIn _ _ hb
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((K.wf.domain b).mpr h2)
    exact give e he ((K.wf.poSameCtx _ _ _ _ hb hq he).symm.trans hc) (K.wf.poProgram _ _ _ _ hb hq he).2
  · rcases hb with ⟨h1, e1, a1, d1, h2, e2, a2, d2, k1, k2, k3, k4, k5, k6, k7, k8⟩ | H |
        ⟨c1, c2, d, e, k1, k2, k3, k4, k5⟩ | ⟨c1, c2, shp, k1, k2, k3⟩ |
        ⟨k1, ⟨c1, c2, hs, e, shp, k2, k3, k4⟩ | ⟨c1, c2, hs, c3, shp, k2, k3⟩⟩ |
        ⟨hd, e, a1, d, c1, h2, shp, k1, k2, k3, k4, k5, k6, k7, k8⟩ | ⟨hd, e, c1, h2, shp, k1, k2, -⟩ |
        ⟨hd, c1, dd, a1, shp, c2, h2, s2, k1, k2, -⟩ | ⟨hd, c1, dd, shp, c2, h2, s2, k1, k2, -⟩ | ⟨hd, e, l, k1, k2⟩ |
        ⟨hd, e, v, k1, k2, k3⟩ | ⟨c1, c2, hs, hd, shp, s2, k1, k2, -⟩ | H
    · cases hq.symm.trans k1
      exact (Bool.false_ne_true ((plain_order (Bool.and_eq_true_iff.mp hs).1).1.symm.trans k4)).elim
    · rw [K.handx] at H
      rcases H.2 with ⟨c1, c2, l, r, h2, -⟩ | ⟨c1, d, hd, au, shp, e, h2, -⟩ | ⟨-, h2⟩ |
          ⟨c1, d, hd, shp, e, h2, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2, -⟩ |
          ⟨c1, q, msg, h2, -⟩ | ⟨h2, -⟩ | ⟨c1, c2, l, h2, -⟩
      · cases hq.symm.trans h2; cases hs
      · cases hq.symm.trans h2; cases hs
      · exact over h2
      · cases hq.symm.trans h2; cases hs
      · cases hq.symm.trans h2; cases hs
      · cases hq.symm.trans h2; cases hs
      · rcases h2 with h2 | h2 <;> (cases hq.symm.trans h2; cases hs)
      · cases hq.symm.trans h2; cases hs
    · cases hq.symm.trans k2; cases hs
    · cases hq.symm.trans k1; cases hs
    · cases hq.symm.trans k3
      have h5 : c2 = c := by
        rcases k4 with ⟨k4, -⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact k4.symm.trans hc
        · cases hs
        · cases hs
      subst h5
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hob, Or.inl ?_⟩)))))
      rcases given with ⟨d, h, a, shp', h2⟩ | ⟨d, h, shp', h2⟩
      · exact ⟨c1, c2, hs, _, shp, K.same rfl k2, K.some_ h2, Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)⟩
      · exact ⟨c1, c2, hs, _, shp, K.same rfl k2, K.some_ h2, Or.inr (Or.inr ⟨_, _, _, rfl⟩)⟩
    · cases hq.symm.trans k2; cases hs
    · cases hq.symm.trans k1
      exact (out (.access hd e a1 d) hc k7 k8).elim
    · cases hq.symm.trans k1; cases hs
    · cases hq.symm.trans k1; cases hs
    · cases hq.symm.trans k1; cases hs
    · cases hq.symm.trans k1.1; cases hs
    · cases hq.symm.trans k1; cases hs
    · cases hq.symm.trans k1; cases hs
    · obtain ⟨⟨e, h1, h2⟩, -⟩ := H.loud
      cases hq.symm.trans h1
      exact (Bool.false_ne_true (h2.symm.trans hs)).elim

/-- Every event but the quiet one has the past it had. -/
theorem hb_fwd (K : Exchanged x y f m o c) {a b : Nat} (hb : b ≠ m) (h : Hb x a b) : Hb y (f a) (f b) := by
  have low : ∀ {a k}, Edge x a k → ¬ (a = m ∧ k = o) := by
    rintro a k h1 ⟨rfl, rfl⟩
    have h2 := K.wf.hbForward _ _ (h1.hb)
    have h3 := K.loose.after
    omega
  have keep : ∀ {a k}, Edge x a k → ¬ (a = o ∧ k = m) → Edge y (f a) (f k) := fun h1 h2 =>
    h1.elim (fun h3 => Or.inl ((K.po _ _).mpr h3)) fun h3 => Or.inr (K.sw (low h1) h2 h3)
  have two : ∀ a, Relation.TransGen (Edge x) a b → Hb y (f a) (f b) ∧ (a = m → Edge x o m → Hb y (f o) (f b)) := by
    intro a h1
    induction h1 using Relation.TransGen.head_induction_on with
    | single h2 =>
        exact ⟨(keep h2 fun h3 => hb h3.2).hb, fun h3 h4 => by subst h3; exact (K.past h4 h2).hb⟩
    | head h2 h3 ih =>
        rename_i a k
        refine ⟨?_, fun h4 h5 => by subst h4; exact ((K.past h5 h2).hb).trans ih.1⟩
        by_cases h4 : a = o ∧ k = m
        · obtain ⟨rfl, rfl⟩ := h4
          exact ih.2 rfl h2
        · exact ((keep h2 h4).hb).trans ih.1
  exact (two a (hb_edges.mp h)).1

/-- No pair is ordered that was not. -/
theorem hb_bwd (K : Exchanged x y f m o c) {a b : Nat} (h : Hb y (f a) (f b)) : Hb x a b := by
  have S' := K.toSwapped.symm
  have hom : m = o + 1 := K.loose.after
  obtain ⟨q, hq, hs, hc⟩ := K.quiet
  have noEdge : ¬ Edge y o m := by
    have hq' : y.event o = some (q.recite (cite f m)) := by
      have h1 := K.some_ hq
      rw [K.at_m] at h1
      exact h1
    have hs' : (q.recite (cite f m)).still = true := (Ev.recite_still _ _).trans hs
    have hc' : (q.recite (cite f m)).ctx = c := (Ev.recite_ctx _ _).trans hc
    have hh : (q.recite (cite f m)).ofHw = false := by
      rw [Ev.recite_ofHw]
      cases q <;> first | rfl | cases hs
    revert hq' hs' hc' hh
    generalize q.recite (cite f m) = p
    intro hq' hs' hc' hh
    have ev' : ∀ {e}, y.event m = some e → e.refers = false → x.event o = some e := by
      intro e h1 h2
      have h3 := K.same_back h2 h1
      rw [K.at_m] at h3
      exact h3
    rintro (h1 | h1)
    · have h2 := (K.po m o)
      rw [K.at_m, K.at_o] at h2
      have h3 := K.wf.hbForward _ _ (.po (h2.mp h1))
      omega
    · rcases h1 with ⟨h1, e1, a1, d1, h2, e2, a2, d2, k1, k2, k3, k4, k5, k6, k7, k8⟩ | H |
          ⟨c1, c2, d, e, k1, k2, k3, k4, k5⟩ | ⟨c1, c2, shp, k1, k2, k3⟩ |
          ⟨k1, ⟨c1, c2, hs, e, shp, k2, k3, k4⟩ | ⟨c1, c2, hs, c3, shp, k2, k3⟩⟩ |
          ⟨hd, e, a1, d, c1, h2, shp, k1, k2, k3, k4, k5, k6, k7, k8⟩ | ⟨hd, e, c1, h2, shp, k1, k2, -⟩ |
          ⟨hd, c1, dd, a1, shp, c2, h2, s2, k1, k2, -⟩ | ⟨hd, c1, dd, shp, c2, h2, s2, k1, k2, -⟩ | ⟨hd, e, l, k1, k2⟩ |
          ⟨hd, e, v, k1, k2, k3⟩ | ⟨c1, c2, hs, hd, shp, s2, k1, k2, -⟩ | H
      · cases hq'.symm.trans k1
        exact (Bool.false_ne_true ((plain_order (Bool.and_eq_true_iff.mp hs').1).1.symm.trans k4)).elim
      · rw [K.handy] at H
        rcases H.2 with ⟨c1, c2, l, r, h2, -⟩ | ⟨c1, d, hd, au, shp, e, h2, -⟩ | ⟨-, h2⟩ |
            ⟨c1, d, hd, shp, e, h2, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2, -⟩ |
            ⟨c1, q, msg, h2, -⟩ | ⟨h2, -⟩ | ⟨c1, c2, l, h2, -⟩
        · cases hq'.symm.trans h2; cases hs'
        · cases hq'.symm.trans h2; cases hs'
        · exact (h2.elim (fun h2 => K.noCrash.1 (ev' h2 rfl)) fun h2 => K.noCrash.2 (ev' h2 rfl)).elim
        · cases hq'.symm.trans h2; cases hs'
        · cases hq'.symm.trans h2; cases hs'
        · cases hq'.symm.trans h2; cases hs'
        · rcases h2 with h2 | h2 <;> (cases hq'.symm.trans h2; cases hs')
        · cases hq'.symm.trans h2; cases hs'
      · cases hq'.symm.trans k2; cases hs'
      · cases hq'.symm.trans k1; cases hs'
      · cases hq'.symm.trans k3
        have h5 : c2 = c := by
          rcases k4 with ⟨k4, -⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · exact k4.symm.trans hc'
          · cases hs'
          · cases hs'
        subst h5
        exact (K.loose.goes _ _ _ (ev' k2 rfl)).elim
      · cases hq'.symm.trans k2; cases hs'
      · cases hq'.symm.trans k1
        have h6 : e.ctx = c := hc'
        rw [h6] at k7 k8
        obtain ⟨s, c₀, d', h4, h5⟩ := K.loose.known.resolve_left k7
        have h7 : s ≠ m := K.ne h5 rfl
        have h8 : s ≠ o := by rintro rfl; exact K.loose.begun _ _ h5
        exact k8 ⟨s, c₀, d', h4, by have h9 := K.same rfl h5; rw [K.else_ s h7 h8] at h9; exact h9⟩
      · cases hq'.symm.trans k1; cases hs'
      · cases hq'.symm.trans k1; cases hs'
      · cases hq'.symm.trans k1; cases hs'
      · cases hq'.symm.trans k1.1; cases hs'
      · cases hq'.symm.trans k1; cases hs'
      · cases hq'.symm.trans k1; cases hs'
      · obtain ⟨⟨e, h1, h2⟩, -⟩ := H.loud
        cases hq'.symm.trans h1
        exact (Bool.false_ne_true (h2.symm.trans hs')).elim
  have edge : ∀ {a b}, Edge y a b → Edge x (f a) (f b) := by
    intro a b h1
    rcases h1 with h1 | h1
    · exact Or.inl ((S'.po a b).mpr h1)
    · by_cases h2 : a = f m ∧ b = f o
      · obtain ⟨rfl, rfl⟩ := h2
        rw [K.at_m, K.at_o] at h1
        exact (noEdge (Or.inr h1)).elim
      · by_cases h3 : a = f o ∧ b = f m
        · obtain ⟨rfl, rfl⟩ := h3
          have h4 := h1.lt K.po_lt K.handy
          rw [K.at_m, K.at_o] at h4
          omega
        · exact Or.inr (S'.sw h2 h3 h1)
  have h1 := hb_edges.mp h
  have h2 : ∀ {a b}, Relation.TransGen (Edge y) a b → Hb x (f a) (f b) := by
    intro a b h3
    induction h3 with
    | single h4 => exact (edge h4).hb
    | tail _ h4 ih => exact ih.trans ((edge h4).hb)
  have h3 := h2 h1
  rw [K.inv, K.inv] at h3
  exact h3

/-- Happens-before goes forward in the exchanged execution too. -/
theorem forward (K : Exchanged x y f m o c) {a b : Nat} (h : Hb y a b) : a < b := by
  have edge : ∀ {a b}, Edge y a b → a < b := fun h1 =>
    h1.elim (K.po_lt _ _) fun h1 => h1.lt K.po_lt K.handy
  have h1 := hb_edges.mp h
  induction h1 with
  | single h2 => exact edge h2
  | tail h3 h2 ih => exact Nat.lt_trans (ih (hb_edges.mpr h3)) (edge h2)

/-- A crash comes before every later event of the exchanged execution. -/
theorem crash_out (K : Exchanged x y f m o c) {k j : Nat} (hc : y.event k = some .crash ∨ y.event k = some .crashWarm)
    (hj : ∃ e, y.event j = some e) (h : k < j) : Hb y k j := by
  refine .sw (Or.inr (Or.inl ?_))
  rw [K.handy]
  exact ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hj⟩))))))⟩

theorem crash_in (K : Exchanged x y f m o c) {k i : Nat} (hc : y.event k = some .crash ∨ y.event k = some .crashWarm)
    (hi : ∃ e, y.event i = some e) (h : i < k) : Hb y i k := by
  refine .sw (Or.inr (Or.inl ?_))
  rw [K.handy]
  exact ⟨h, Or.inr (Or.inr (Or.inl ⟨hi, hc⟩))⟩

end Exchanged

end Gabbro.Core.Axiomatic
