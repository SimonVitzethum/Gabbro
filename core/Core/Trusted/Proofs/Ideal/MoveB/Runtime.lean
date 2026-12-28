module

public import Core.Trusted.Proofs.Ideal.MoveB.Reads

/-
  The runtime of the language, field by field, after the exchange of two neighbours.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

namespace Exchanged

theorem hb_in (K : Exchanged x y f m o c) {a b : Nat} (h : Hb y a b) : Hb x (f a) (f b) :=
  K.hb_bwd (by rw [K.inv, K.inv]; exact h)

theorem hb_out (K : Exchanged x y f m o c) {a b : Nat} (hb : f b ≠ m) (h : Hb x (f a) (f b)) : Hb y a b := by
  have := K.hb_fwd hb h
  rw [K.inv, K.inv] at this
  exact this

/-- After an event of `y` moved back, an event of `x`. -/
theorem hb_from (K : Exchanged x y f m o c) {a b : Nat} (hb : b ≠ m) (h : Hb x (f a) b) : Hb y a (f b) := by
  have := K.hb_fwd hb h
  rw [K.inv] at this
  exact this

theorem hb_to (K : Exchanged x y f m o c) {a b : Nat} (hb : f b ≠ m) (h : Hb x a (f b)) : Hb y (f a) b := by
  have := K.hb_fwd hb h
  rw [K.inv] at this
  exact this

theorem crash_mid (K : Exchanged x y f m o c) {a b : Nat} (hb : f b ≠ m) (h : x.CrashBetween (f a) (f b)) :
    y.CrashBetween a b := by
  have := K.level.crashBetween hb h
  rw [K.inv, K.inv] at this
  exact this

theorem crash_mid_in (K : Exchanged x y f m o c) {a b : Nat} (h : y.CrashBetween a b) : x.CrashBetween (f a) (f b) :=
  K.crashBetween_back (by rw [K.inv, K.inv]; exact h)

theorem crash_apart (K : Exchanged x y f m o c) {a b : Nat} (ha : f a ≠ m) (hb : f b ≠ m)
    (h : x.CrashBetween (f a) (f b) ∨ x.CrashBetween (f b) (f a)) : y.CrashBetween a b ∨ y.CrashBetween b a :=
  h.imp (K.crash_mid hb) (K.crash_mid ha)

/-- A sequentially consistent access is one after the exchange. -/
theorem isSc (K : Exchanged x y f m o c) (k : Nat) : y.IsSc k ↔ x.IsSc (f k) := by
  constructor
  · rintro ⟨h, e, a, d, h1, h2⟩
    obtain ⟨rf, _, a', h3, -⟩ := K.access h1
    exact ⟨h, _, a', d, h3, h2⟩
  · rintro ⟨h, e, a, d, h1, h2⟩
    have h3 := K.some_ h1
    rw [K.inv] at h3
    exact ⟨h, _, _, d, h3, h2⟩

theorem isScOrOutside (K : Exchanged x y f m o c) (outside : Ctx → Bool) (k : Nat) :
    y.IsScOrOutside outside k ↔ x.IsScOrOutside outside (f k) := by
  refine or_congr (K.isSc k) ⟨?_, ?_⟩
  · rintro ⟨h, e, a, d, h1, h2⟩
    obtain ⟨rf, _, a', h3, -⟩ := K.access h1
    exact ⟨h, _, a', d, h3, h2⟩
  · rintro ⟨h, e, a, d, h1, h2⟩
    have h3 := K.some_ h1
    rw [K.inv] at h3
    exact ⟨h, _, _, d, h3, h2⟩

theorem noSc (K : Exchanged x y f m o c) : ¬ x.IsSc m := by
  rintro ⟨h, e, a, d, h1, h2⟩
  have h3 : (!e.order.atomic && a.isNone) = true := K.still_at h1 rfl
  rw [h2] at h3
  cases h3

theorem mca (K : Exchanged x y f m o c) (hr : ReadsFromReal x) {outside : Ctx → Bool}
    (h : x.MultiCopyAtomic outside) : y.MultiCopyAtomic outside :=
  K.lined hr (P := x.IsScOrOutside outside) (fun k => K.isScOrOutside outside k) h

/-- A crash before the exchange is no neighbour. -/
theorem crash_place (K : Exchanged x y f m o c) {k : Nat} (h : Fell x k) : k ≠ m ∧ k ≠ o :=
  ⟨(K.level.fell h).2, fun h1 => h.elim (fun h => K.noCrash.1 (h1 ▸ h)) fun h => K.noCrash.2 (h1 ▸ h)⟩

/-- A crash stands where it stood. -/
theorem crash_stands (K : Exchanged x y f m o c) {k : Nat} (h : Fell y k) : f k = k ∧ Fell x k := by
  have h1 := K.level.symm.fell h
  obtain ⟨h2, h3⟩ := K.crash_place h1.1
  have h4 := K.else_ (f k) h2 h3
  rw [K.inv] at h4
  exact ⟨h4.symm, by rw [h4]; exact h1.1⟩

theorem durableImage (K : Exchanged x y f m o c) {k : Nat} (hk : Fell y k) {img : Nat → Nat}
    (h : x.DurableImage k img true) : y.DurableImage k img true := by
  obtain ⟨hs, hx⟩ := K.crash_stands hk
  have hm := (K.crash_place hx).1
  intro l
  have back {u : Nat} (h1 : Hb y u k) (h2 : y.MustPersist u l k) : Hb x (f u) k ∧ x.MustPersist (f u) l k := by
    have h3 := K.level.symm.mustPersist (by rw [← hs]; exact K.level.fm hm) h2
    rw [← K.inv u, ← hs] at h1
    rw [hs] at h3
    exact ⟨K.hb_bwd h1, h3⟩
  rcases h l with ⟨u, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · have h6 := (K.level.hb u k hm).mpr h3
    have h7 := K.mayPersist hm h4
    rw [hs] at h6 h7
    refine .inl ⟨f u, K.level.updates h1, K.level.updateValue h2, h6, h7, fun u' g1 g2 g3 g4 => ?_⟩
    obtain ⟨g5, g6⟩ := back g3 g4
    rw [← K.inv u'] at g2
    exact h5 _ (K.level.updates_back g1) (K.hb_bwd g2) g5 g6
  · exact .inr ⟨h1.trans (K.level.seedVal l).symm, fun u g1 g3 g4 => by
      obtain ⟨g5, g6⟩ := back g3 g4
      exact h2 _ (K.level.updates_back g1) g5 g6⟩

/-- What an event takes from memory with every position it names replaced. -/
theorem _root_.Gabbro.Core.Axiomatic.Ev.takes_recite {g : Nat → Nat} {e : Ev} {l : Nat} {r : Option Nat} {p : Bytes}
    (h : (e.recite g).Takes l r p) : ∃ r₀, e.Takes l r₀ p ∧ r = r₀.map g ∧ ∀ w, r₀ = some w → e.Refers w := by
  have keep {o : Option Nat} (h : r = o.map g) (h' : r ≠ none) : o ≠ none := fun h1 => h' (by rw [h, h1]; rfl)
  cases e with
  | access hd e a d =>
    obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := h
    · exact ⟨e.rf, ⟨h1, .inl ⟨rfl, h3, fun hk => keep h2 (h4 hk)⟩⟩, h2, fun _ h => .inl (.inl h)⟩
    · exact ⟨e.base, ⟨h1, .inr ⟨rfl, h3, fun hk => keep h2 (h4 hk)⟩⟩, h2, fun _ h => .inl (.inr h)⟩
  | crypto c k n p a d nf =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨nf, ⟨h1, rfl, h3⟩, h2, fun _ h => .inr h⟩
  | ctEq c a b d fa fb told =>
    obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h
    · exact ⟨fa, ⟨h1, .inl ⟨h2, rfl⟩⟩, h3, fun _ h => .inl h⟩
    · exact ⟨fb, ⟨h1, .inr ⟨h2, rfl⟩⟩, h3, fun _ h => .inr h⟩
  | _ => exact h.elim

theorem leavesOne (K : Exchanged x y f m o c) (h : x.LeavesOne) : y.LeavesOne := by
  intro k hk
  obtain ⟨hs, hx⟩ := K.crash_stands hk
  obtain ⟨img, h1, h2⟩ := h k hx
  have W := K.wellFormed
  refine ⟨img, K.durableImage hk h1, fun j e l r p hj ht hkj hr => ?_⟩
  have hev := K.ev (f j)
  rw [K.inv, hj] at hev
  cases he : x.event (f j) with
  | none => rw [he] at hev; cases hev
  | some e₀ =>
    rw [he] at hev
    cases Option.some.inj hev
    obtain ⟨r₀, h3, rfl, h4⟩ := Ev.takes_recite ht
    have hin : ∀ w, r₀ = some w → w < f j ∧ Hb x w k := by
      intro w hw
      have h5 := hr (cite f (f j) w) (by rw [hw]; rfl)
      rcases K.cites _ _ _ he (h4 w hw) with ⟨h6, -⟩ | h6
      · rw [Swapped.cite_lt f h6, ← hs] at h5
        exact ⟨h6, K.hb_bwd h5⟩
      · rw [h6] at h5
        have h7 := W.hbForward _ _ h5
        have h8 := W.hbForward _ _ hkj
        rw [show cite f (f j) (f j + 1) = f (f j) + 1 from if_pos rfl, K.inv] at h7
        omega
    rw [← K.inv j, ← hs] at hkj
    obtain ⟨v, h5, h6⟩ := h2 _ _ _ _ _ he h3 (K.hb_bwd hkj) fun w hw => (hin w hw).2
    exact ⟨v, K.level.readValue (fun w hw => (hin w hw).1) h5, h6⟩

theorem runtime (K : Exchanged x y f m o c) (R : Runtime x) : Runtime y := by
  have L := K.level
  have put : ∀ {k e}, x.event k = some e → e.refers = false → y.event (f k) = some e := fun h h' => K.same h' h
  refine ⟨⟨fun a b s g ow l k p h => R.disjoint.1 _ _ _ _ _ _ _ _ (L.symm.created h).1, fun a b b1 s1 g1 o1 l1 k1 p1 b2
    s2 g2 o2 l2 k2 p2 h1 h2 h3 h4 h5 => ?_⟩, fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ h1
        h2 h3
    => R.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h => h1 (K.inj h)) (K.same_back rfl h2)
      (K.same_back rfl h3), K.readsFrom R.readsFrom, fun j h e a d w h1 h2 => ?_, ?_, fun j h e a d h1 h2 h3 u h4 h0 h5
          h6 =>
      ?_, fun k i h1 h2 h3 => ?_, fun i j c₁ c₂ l h1 h2 h3 => ?_, fun w₁ w₂ a₂ c₁ c₂ l r₂ h1 h2 h3 h4 h5 h6 h7 => ?_,
      K.lined R.readsFrom (P := x.IsSc) K.isSc R.scOrder, fun i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ h1 h2 h3 h4 h5 hm h6 => ?_,
      fun j c₁ c₂ h1 => ?_, fun a c₁ l r h1 => ?_, fun w₁ w₂ c₁ l h1 h2 h3 => ?_,
      K.partsInLine R.readsFrom R.partsInLine, K.leavesOne R.leavesOne⟩
  · have h6 := L.symm.created h1
    have h7 := L.symm.created h2
    have ha : f a ≠ m := fun h => h6.2 (by rw [← h, K.inv])
    have hb : f b ≠ m := fun h => h7.2 (by rw [← h, K.inv])
    obtain ⟨h8, h9, h10⟩ := R.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6.1 h7.1 (fun h => h3 (K.inj h)) h4 h5
    refine ⟨h8, h9, ?_⟩
    rcases h10 with ⟨u, h11, h12⟩ | ⟨u, h11, h12⟩ | h11 | h11
    · exact Or.inl ⟨f u, (L.frees h11).1, K.hb_to hb h12⟩
    · exact Or.inr (Or.inl ⟨f u, (L.frees h11).1, K.hb_to ha h12⟩)
    · exact Or.inr (Or.inr (Or.inl (K.crash_mid hb h11)))
    · exact Or.inr (Or.inr (Or.inr (K.crash_mid ha h11)))
  · obtain ⟨_, a', h3, -, -⟩ := K.source R.readsFrom h1 h2
    obtain ⟨h4, h5⟩ := R.coherent _ _ _ _ _ _ h3 rfl
    have h6 := K.survives h4
    have h7 := K.overwritten ⟨_, h3⟩ (M := fun u => x.Meets u e.part) h5
    rw [K.inv, K.inv] at h6
    rw [K.inv, K.inv] at h7
    exact ⟨h6, fun u h8 h9 => h7 u h8 (L.symm.meets h9)⟩
  · intro i j c₁ c₂ l r r' h1 h2 h3
    obtain ⟨h4, h5⟩ := K.back h1 rfl rfl
    obtain ⟨h6, h7⟩ := K.back h2 rfl rfl
    rcases R.lockExclusive _ _ _ _ _ _ _ h4 h6 (fun h => h3 (K.inj h)) with ⟨t, h8, h9, h10⟩ | ⟨t, h8, h9, h10⟩ | h8
    · exact Or.inl ⟨f t, put h8 rfl, K.hb_from (L.ne h8 rfl) h9, K.hb_to h7 h10⟩
    · exact Or.inr (Or.inl ⟨f t, put h8 rfl, K.hb_from (L.ne h8 rfl) h9, K.hb_to h5 h10⟩)
    · exact Or.inr (Or.inr (K.crash_apart h5 h7 h8))
  · obtain ⟨rf, _, a', h7, h8, -⟩ := K.access h1
    rw [h3] at h8
    have h9 : rf = none := Option.map_eq_none_iff.mp h8.symm
    subst h9
    have h11 := R.fresh _ _ _ _ _ h7 h2 rfl
    have h10 := K.unwritten ⟨_, h7⟩ (M := fun u => x.Meets u e.part) h11 u h4 (L.symm.meets h0)
    rw [K.inv] at h10
    exact h10 h5 h6
  · have W := K.wellFormed
    rcases Nat.lt_or_gt_of_ne h3 with h4 | h4
    · exact Or.inl (W.crashIn _ _ h1 h4)
    · exact Or.inr (W.crashOut _ _ h1 (Option.isSome_iff_exists.mp ((W.domain i).mpr h2)) h4)
  · obtain ⟨h4, h5⟩ := K.back h1 rfl rfl
    obtain ⟨h6, h7⟩ := K.back h2 rfl rfl
    exact (R.waitsOrdered _ _ _ _ _ h4 h6 fun h => h3 (K.inj h)).imp (K.hb_out h7) (K.hb_out h5)
  · obtain ⟨g1, g2⟩ := K.back h1 rfl rfl
    obtain ⟨g3, g4⟩ := K.back h2 rfl rfl
    obtain ⟨g5, g6⟩ := K.back h5 rfl rfl
    obtain ⟨a₁, r₁, g7, g8, g9⟩ := R.lockFifo _ _ _ _ _ _ _ g1 g3 h3 (K.hb_in h4) g5 (K.hb_in h6)
      fun h => h7 (K.crash_mid g6 h)
    exact ⟨f a₁, r₁, put g7 rfl, K.hb_from (L.ne g7 rfl) g8, K.hb_to g6 g9⟩
  · obtain ⟨rf₁, _, a₁', g1, g2, -⟩ := K.access h1
    obtain ⟨rf₂, _, a₂', g3, g4, -⟩ := K.access h2
    have g5 : rf₁ = rf₂ := by
      cases k1 : e₁.rf with
      | none =>
          rw [k1] at g2
          rw [← h6, k1] at g4
          rw [Option.map_eq_none_iff.mp g2.symm, Option.map_eq_none_iff.mp g4.symm]
      | some w =>
          obtain ⟨_, b1, k2, -⟩ := K.source R.readsFrom h1 k1
          obtain ⟨_, b2, k3, -⟩ := K.source R.readsFrom h2 (h6.symm.trans k1)
          have k4 : rf₁ = some (f w) := by cases g1.symm.trans k2; rfl
          have k5 : rf₂ = some (f w) := by cases g3.symm.trans k3; rfl
          rw [k4, k5]
    rcases R.rmwAtomic _ _ _ _ _ _ _ _ _ _ g1 g3 h3 h4 h5 hm g5 with h | h | h
    · exact Or.inl (K.inj h)
    · have := K.crashBetween ⟨_, g3⟩ h
      rw [K.inv, K.inv] at this
      exact Or.inr (Or.inl this)
    · have := K.crashBetween ⟨_, g1⟩ h
      rw [K.inv, K.inv] at this
      exact Or.inr (Or.inr this)
  · obtain ⟨g1, g2⟩ := K.back h1 rfl rfl
    obtain ⟨e, shp, g3, g4, g5⟩ := R.joinEnded _ _ _ g1
    have he : e ≠ m := by rcases g3 with g3 | ⟨_, _, _, g3⟩ <;> exact L.ne g3 rfl
    have g6 := (L.lt_iff he g2).mpr g4
    have g7 := L.calm he g2 g5
    rw [K.inv] at g6 g7
    exact ⟨f e, shp, g3.imp (fun h => put h rfl) fun ⟨c₀, hs, s, h⟩ => ⟨c₀, hs, s, put h rfl⟩, g6, g7⟩
  · obtain ⟨g1, g2⟩ := K.back h1 rfl rfl
    obtain ⟨w, g3, g4, g5, g6⟩ := R.waitBeforeAcquire _ _ _ _ g1
    refine ⟨f w, put g3 rfl, K.hb_to g2 g4, fun h => g5 ?_, fun k r' h h' h'' => ?_⟩
    · have := K.crash_mid_in h; rw [K.inv] at this; exact this
    · have h3 := K.hb_in h'
      rw [K.inv] at h3
      exact g6 _ _ (K.back h rfl rfl).1 h3 (K.hb_in h'')
  · obtain ⟨g1, g2⟩ := K.back h1 rfl rfl
    obtain ⟨g3, g4⟩ := K.back h2 rfl rfl
    refine (R.waitOnce _ _ _ _ g1 g3 (K.hb_in h3)).imp (K.crash_mid g4) fun ⟨a, r, k1, k2, k3⟩ => ?_
    exact ⟨f a, r, put k1 rfl, K.hb_from (L.ne k1 rfl) k2, K.hb_to g4 k3⟩

end Exchanged

end Gabbro.Core.Axiomatic
