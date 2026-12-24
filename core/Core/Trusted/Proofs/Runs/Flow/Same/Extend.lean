module

public import Core.Trusted.Proofs.Runs.Flow.Same.Into
public import Core.Trusted.Proofs.Ideal.Later.Grow

/-
  Two executions that go on after one execution by one event each are the same below that event (`Below.of_extends`),
  and are one execution where the event and what is recorded of it are the same (`Execution.same_of_last`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem canonical_below {f g : Nat → Option Ev} {n : Nat} (h : ∀ k, k < n → g k = f k) {i j : Nat} (hj : j < n)
    (H : canonicalHandoff f i j) : canonicalHandoff g i j := by
  obtain ⟨hij, H⟩ := H
  refine ⟨hij, ?_⟩
  rw [h i (Nat.lt_trans hij hj), h j hj]
  rcases H with ⟨c, c', l, rk, h1, h2, h3⟩ | H | H | H | ⟨c, hd, d, sz, a, shp, c2, b, s, g', o, l, k, p, du, ly, h1,
      h2,
    ⟨c', o', l', k', p', d', shp', ly', h3, h4⟩, h5⟩ | H | H | H
  · exact Or.inl ⟨c, c', l, rk, h1, h2, fun k k1 k2 => by rw [h k (Nat.lt_trans k2 hj)]; exact h3 k k1 k2⟩
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr (Or.inl H))
  · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
  · have hi := Nat.lt_trans hij hj
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hd, d, sz, a, shp, c2, b, s, g', o, l, k, p, du, ly, h1, h2,
      ⟨c', o', l', k', p', d', shp', ly', ?_, fun a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' a1 a2 => ?_⟩, h5⟩))))
    · rw [h a (Nat.lt_trans h2 hi)]; exact h3
    · rw [h a' (Nat.lt_trans a2 hi)]; exact h4 a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' a1 a2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl H)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl H))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr H))))))

theorem Sw.below {x y : Execution} {n : Nat} (hpo : ∀ a b, x.po a b → a < b)
    (hp : ∀ a b, b < n → x.po a b → y.po a b) (hx : x.handoff = canonicalHandoff x.event)
    (hy : y.handoff = canonicalHandoff y.event) (h : ∀ k, k < n → y.event k = x.event k) {i j : Nat} (hj : j < n)
    (H : Sw x i j) : Sw y i j := by
  have hij := (Sw.forth hpo hx H).1
  have hi := Nat.lt_trans hij hj
  have between : (∀ k, i < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) →
      ∀ k, i < k → k < j → y.event k ≠ some .crash ∧ y.event k ≠ some .crashWarm := fun H k k1 k2 => by
    rw [h k (Nat.lt_trans k2 hj)]; exact H k k1 k2
  have unspawned : ∀ c, (¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ c d)) →
      ¬ ∃ s c₀ d, s < j ∧ y.event s = some (.spawn c₀ c d) := by
    rintro c H ⟨s, c₀, d, s1, s2⟩
    rw [h s (Nat.lt_trans s1 hj)] at s2
    exact H ⟨s, c₀, d, s1, s2⟩
  have hb : ∀ k, k < j → y.event k = x.event k := fun k hk => h k (Nat.lt_trans hk hj)
  unfold Sw at H ⊢
  rw [hx] at H
  rw [hy, h i hi, h j hj]
  rcases H with ⟨h1, e1, a1, d1, h2, e2, a2, d2, k1, k2, k3, k4, k5, k6, k7, k8, k9, k0⟩ | H | H | H | H |
    ⟨w, e, a, d, c, h2, shp, k1, k2, k3, k4, k5, k6, k7, k8⟩ |
    ⟨w, e, c, h2, shp, k1, k2, k3, k4, k5, k6, k7, k8⟩ | ⟨w, c, dd, a, shp, c', h2, shp₂, k1, k2, k3, k4, k5, k6, k7,
        k8⟩ |
    ⟨w, c, dd, shp, c', h2, shp₂, k1, k2, k3, k4, k5, k6, k7, k8⟩ | ⟨w, e, l, k1, k2⟩ | ⟨w, e, v, k1, k2, k3⟩ |
    ⟨c, c', hs, w, shp, shp₂, k1, k2, k3, k4⟩ | H
  · exact Or.inl ⟨h1, e1, a1, d1, h2, e2, a2, d2, k1, k2, k3, k4, k5, k6, k7, k8, k9, fun q =>
      k0 (q.carry (fun k hk => (h k hk).symm) (Nat.le_of_lt hi))⟩
  · exact Or.inr (Or.inl (canonical_below h hj H))
  · exact Or.inr (Or.inr (Or.inl H))
  · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl H))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨w, e, a, d, c, h2, shp, k1, k2, k3, k4, k5, between k6, k7, unspawned _ k8⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨w, e, c, h2, shp, k1, k2, k3, k4, k5, between k6, k7, unspawned _ k8⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨w, c, dd, a, shp, c', h2, shp₂, k1, k2, k3, k4, k5, between k6, k7, unspawned _ k8⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨w, c, dd, shp, c', h2, shp₂, k1, k2, k3, k4, k5, between k6, k7, unspawned _ k8⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨w, e, l, newest_below hb k1, k2⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨w, e, v, k1, k2, pending_below hb k3⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, c', hs, w, shp, shp₂, k1, k2, k3, between k4⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (ThroughDevice.carry hpo h hp hj H))))))))))))

/-- What two executions that go on after `z` share: the start, the durable region, and that they are executions. -/
structure Forks (z x y : Execution) : Prop where
  ax : z.Extends x
  ay : z.Extends y
  wx : x.WellFormed
  wy : y.WellFormed
  hx : x.handoff = canonicalHandoff x.event
  hy : y.handoff = canonicalHandoff y.event
  img0 : y.img0 = x.img0
  ua0 : y.ua0 = x.ua0
  durRegion : y.durRegion = x.durRegion

namespace Forks

variable {z x y : Execution} (F : Forks z x y)
include F

theorem symm : Forks z y x :=
  ⟨F.ay, F.ax, F.wy, F.wx, F.hy, F.hx, F.img0.symm, F.ua0.symm, F.durRegion.symm⟩

theorem event (k : Nat) (hk : k < z.size) : y.event k = x.event k := (F.ay.2.2.1 k hk).trans (F.ax.2.2.1 k hk).symm

theorem po (j k : Nat) (hj : j < z.size) (hk : k < z.size) : y.po j k ↔ x.po j k :=
  (F.ay.2.2.2 j k hj hk).1.trans (F.ax.2.2.2 j k hj hk).1.symm

theorem hb {j k : Nat} (h : Hb x j k) (hk : k < z.size) : Hb y j k := by
  induction h with
  | po h => exact .po ((F.po _ _ (Nat.lt_trans (F.wx.hbForward _ _ (.po h)) hk) hk).mpr h)
  | sw h => exact .sw (Sw.below (fun _ _ h => F.wx.hbForward _ _ (.po h))
      (fun _ _ hb h => (F.po _ _ (Nat.lt_trans (F.wx.hbForward _ _ (.po h)) hb) hb).mpr h) F.hx F.hy F.event hk h)
  | trans h1 h2 ih1 ih2 => exact .trans (ih1 (Nat.lt_trans (F.wx.hbForward _ _ h2) hk)) (ih2 hk)

/-- Two executions that go on after `z` are the same below its end. -/
theorem below : Below x y z.size where
  img0 := F.img0
  ua0 := F.ua0
  domain0 := F.ay.2.1.trans F.ax.2.1.symm
  durRegion := F.durRegion
  event := F.event
  po := F.po
  hb j k hk := ⟨fun h => F.symm.hb h hk, fun h => F.hb h hk⟩

theorem poLast (hs : x.size = z.size + 1) (hs' : y.size = z.size + 1) (he : y.event z.size = x.event z.size) {i j : Nat}
    (h : x.po i j) : y.po i j := by
  have hj : j < z.size + 1 := hs ▸ (F.wx.poIn _ _ h).2
  have hij := F.wx.hbForward _ _ (.po h)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
  · exact (F.po _ _ (Nat.lt_trans hij hj) hj).mpr h
  · obtain ⟨e₁, h1⟩ := Option.isSome_iff_exists.mp ((F.wx.domain i).mpr (F.wx.poIn _ _ h).1)
    obtain ⟨e₂, h2⟩ := Option.isSome_iff_exists.mp ((F.wx.domain z.size).mpr (F.wx.poIn _ _ h).2)
    have hp := F.wx.poProgram _ _ _ _ h h1 h2
    rcases F.wy.poTotal i z.size e₁ e₂ (Nat.ne_of_lt hij) ((F.event i hij).trans h1) (he.trans h2)
      (F.wx.poSameCtx _ _ _ _ h h1 h2) hp.1 hp.2 with h3 | h3
    · exact h3
    · exact absurd (F.wy.hbForward _ _ (.po h3)) (Nat.lt_asymm hij)

/-- Two executions that go on after `z` by one event are one where that event and the records are the same. -/
theorem same (hs : x.size = z.size + 1) (hs' : y.size = z.size + 1) (he : y.event z.size = x.event z.size)
    (hf : ∀ i, y.free i = x.free i) : x = y := by
  have hev : y.event = x.event := by
    funext k
    rcases Nat.lt_trichotomy k z.size with hk | rfl | hk
    · exact F.event k hk
    · exact he
    · have h1 : x.event k = none := Option.not_isSome_iff_eq_none.mp fun h =>
        absurd ((F.wx.domain k).mp h) (Nat.not_lt.mpr (hs ▸ hk))
      have h2 : y.event k = none := Option.not_isSome_iff_eq_none.mp fun h =>
        absurd ((F.wy.domain k).mp h) (Nat.not_lt.mpr (hs' ▸ hk))
      rw [h1, h2]
  have hpo : y.po = x.po := by
    funext i j
    exact propext ⟨fun h => F.symm.poLast hs' hs he.symm h, fun h => F.poLast hs hs' he h⟩
  have hh : y.handoff = x.handoff := by rw [F.hx, F.hy, hev]
  have hd : y.domain0 = x.domain0 := F.ay.2.1.trans F.ax.2.1.symm
  have hfr : y.free = x.free := funext hf
  have h1 := F.img0
  have h2 := F.ua0
  have h3 := F.durRegion
  have h4 := hs'.trans hs.symm
  clear F
  cases x
  cases y
  dsimp only at *
  subst hev hpo hh hd hfr h1 h2 h3 h4
  rfl

end Forks

end Gabbro.Core.Axiomatic
