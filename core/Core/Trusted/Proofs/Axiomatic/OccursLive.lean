module

public import Core.Trusted.Proofs.Axiomatic.OccursHolds

/-
  Liveness in the witness run: every handle use follows its allocation and no cell that it needs is
  ended before the use. Each cell is created once and ended at most once, and allocations never overlap
  because distinct bases of size one cannot overlap.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem liveH0at11 : occursX.LiveAt 11 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveH0at12 : occursX.LiveAt 12 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveH0at15 : occursX.LiveAt 15 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHeAt13 : occursX.LiveAt 13 180 0 := by
  refine ⟨6, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveH1at14 : occursX.LiveAt 14 116 0 := by
  refine ⟨2, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHkeyAt15 : occursX.LiveAt 15 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHkeyAt16 : occursX.LiveAt 16 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHdevAt17 : occursX.LiveAt 17 500 0 := by
  refine ⟨10, 1, 0, 0, .device, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHpAt18 : occursX.LiveAt 18 212 0 := by
  refine ⟨8, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHqat19 : occursX.LiveAt 19 132 0 := by
  refine ⟨3, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, _, _⟩ := hf
      obtain ⟨rfl, _, _⟩ := uniqQuarantine f c h hev
      exact Or.inl rfl
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHfAt20 : occursX.LiveAt 20 148 0 := by
  refine ⟨4, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, _, _⟩ := hf
      obtain ⟨rfl, _, _, _⟩ := uniqFree f c h d hev
      exact Or.inl rfl
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHrAt21 : occursX.LiveAt 21 164 0 := by
  refine ⟨5, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
      exact absurd hb1 (by decide)

theorem liveHtbAt22 : occursX.LiveAt 22 196 0 := by
  refine ⟨7, 1, 0, 0, .data, 0, ?_, ?_, ?_⟩
  · exact ⟨0, 0, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
      exact absurd hb1 (by decide)
    · obtain ⟨c, h, hev, _, _⟩ := hf
      obtain ⟨rfl, _, _⟩ := uniqTakeBack f c h hev
      exact Or.inl rfl

/-- Each cell of the witness run is ended at most once. -/
theorem occursEndsOnce : ∀ f g base gen, occursX.Ends f base gen → occursX.Ends g base gen → f = g := by
  intro f g base gen hf hg
  rcases hf with hf | hf | hf <;> rcases hg with hg | hg | hg
  · obtain ⟨c, h, d, hev, _, _⟩ := hf
    obtain ⟨c', h', d', hev', _, _⟩ := hg
    obtain ⟨rfl, _, _, _⟩ := uniqFree f c h d hev
    obtain ⟨rfl, _, _, _⟩ := uniqFree g c' h' d' hev'
    rfl
  · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
    obtain ⟨c', h', hev', hb1', _⟩ := hg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
    obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine g c' h' hev'
    exact absurd (hb1.trans hb1'.symm) (by decide)
  · obtain ⟨c, h, d, hev, hb1, _⟩ := hf
    obtain ⟨c', h', hev', hb1', _⟩ := hg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree f c h d hev
    obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack g c' h' hev'
    exact absurd (hb1.trans hb1'.symm) (by decide)
  · obtain ⟨c, h, hev, hb1, _⟩ := hf
    obtain ⟨c', h', d', hev', hb1', _⟩ := hg
    obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree g c' h' d' hev'
    exact absurd (hb1.trans hb1'.symm) (by decide)
  · obtain ⟨c, h, hev, _, _⟩ := hf
    obtain ⟨c', h', hev', _, _⟩ := hg
    obtain ⟨rfl, _, _⟩ := uniqQuarantine f c h hev
    obtain ⟨rfl, _, _⟩ := uniqQuarantine g c' h' hev'
    rfl
  · obtain ⟨c, h, hev, hb1, _⟩ := hf
    obtain ⟨c', h', hev', hb1', _⟩ := hg
    obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine f c h hev
    obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack g c' h' hev'
    exact absurd (hb1.trans hb1'.symm) (by decide)
  · obtain ⟨c, h, hev, hb1, _⟩ := hf
    obtain ⟨c', h', d', hev', hb1', _⟩ := hg
    obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
    obtain ⟨rfl, rfl, rfl, rfl⟩ := uniqFree g c' h' d' hev'
    exact absurd (hb1.trans hb1'.symm) (by decide)
  · obtain ⟨c, h, hev, hb1, _⟩ := hf
    obtain ⟨c', h', hev', hb1', _⟩ := hg
    obtain ⟨rfl, rfl, rfl⟩ := uniqTakeBack f c h hev
    obtain ⟨rfl, rfl, rfl⟩ := uniqQuarantine g c' h' hev'
    exact absurd (hb1.trans hb1'.symm) (by decide)
  · obtain ⟨c, h, hev, _, _⟩ := hf
    obtain ⟨c', h', hev', _, _⟩ := hg
    obtain ⟨rfl, _, _⟩ := uniqTakeBack f c h hev
    obtain ⟨rfl, _, _⟩ := uniqTakeBack g c' h' hev'
    rfl

/-- Each cell of the witness run is created once. -/
theorem occursCreatedOnce : ∀ a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2,
    occursX.Created a base s1 gen o1 l1 k1 p1 → occursX.Created b base s2 gen o2 l2 k2 p2 → a = b := by
  intro a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
  obtain ⟨c, dur, hae⟩ := ha
  obtain ⟨c', dur', hbe⟩ := hb
  have ha10 := allocCases a c base s1 gen o1 l1 k1 p1 dur hae
  have hb10 := allocCases b c' base s2 gen o2 l2 k2 p2 dur' hbe
  obtain ⟨_, _, _, _, _, _, haOr⟩ := ha10
  obtain ⟨_, _, _, _, _, _, hbOr⟩ := hb10
  rcases haOr with h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, hB, _, _⟩ := h <;> subst hB <;>
    (rcases hbOr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      (obtain ⟨rfl, hB', _, _⟩ := h' <;> omega))

/-- Allocations of the witness run never overlap. -/
theorem occursDisjoint : Disjoint occursX := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h12 h21
  obtain ⟨c, dur, hae⟩ := ha
  obtain ⟨c', dur', hbe⟩ := hb
  have ha10 := allocCases a c b1 s1 g1 o1 l1 k1 p1 dur hae
  have hb10 := allocCases b c' b2 s2 g2 o2 l2 k2 p2 dur' hbe
  obtain ⟨_, hs1, _, _, _, _, haOr⟩ := ha10
  obtain ⟨_, hs2, _, _, _, _, hbOr⟩ := hb10
  subst hs1
  subst hs2
  have hBeq : b1 = b2 := by omega
  subst hBeq
  rcases haOr with h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, hB, _, _⟩ := h <;> subst hB <;>
    (rcases hbOr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      (obtain ⟨rfl, hB', _, _⟩ := h' <;> exact False.elim (by omega : False)))

end Gabbro.Core.Axiomatic
