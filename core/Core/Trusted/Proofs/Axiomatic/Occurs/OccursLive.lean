module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursHolds

/-
  Liveness in the witness run: every handle use follows its allocation and no cell that it needs is
  ended before the use. Each cell is created once and ended at most once, and allocations never overlap
  because distinct bases of size one cannot overlap.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem liveH0at11 : occursX.LiveAt 11 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveH0at12 : occursX.LiveAt 12 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveH0at15 : occursX.LiveAt 15 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveH0at34 : occursX.LiveAt 34 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHeAt13 : occursX.LiveAt 13 180 0 := by
  refine ⟨6, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveH1at14 : occursX.LiveAt 14 116 0 := by
  refine ⟨2, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHkeyAt15 : occursX.LiveAt 15 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHkeyAt16 : occursX.LiveAt 16 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHpAt18 : occursX.LiveAt 18 212 0 := by
  refine ⟨8, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨_, _, rfl⟩ | ⟨rfl, _, _⟩
      · cases hb1
      · exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHqat19 : occursX.LiveAt 19 132 0 := by
  refine ⟨3, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, _, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHfAt20 : occursX.LiveAt 20 148 0 := by
  refine ⟨4, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, _, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | exact Or.inl rfl
          | exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩)
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHrAt21 : occursX.LiveAt 21 164 0 := by
  refine ⟨5, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, _, _⟩ := hf
      obtain ⟨rfl, _, _⟩ := uniqRevoke f c h hev
      exact Or.inl rfl

/-- Each cell of the witness run is ended at most once. -/
theorem occursEndsOnce : ∀ f g base gen, occursX.Ends f base gen → occursX.Ends g base gen → f = g := by
  have key : ∀ f base gen, occursX.Ends f base gen →
      (f = 20 ∧ base = 148) ∨ (f = 42 ∧ base = 100) ∨ (f = 43 ∧ base = 116) ∨
      (f = 44 ∧ base = 180) ∨ (f = 45 ∧ base = 196) ∨ (f = 47 ∧ base = 300) ∨
      (f = 48 ∧ base = 500) ∨ (f = 19 ∧ base = 132) ∨ (f = 46 ∧ base = 212) ∨
      (f = 21 ∧ base = 164) := by
    intro f base gen hf
    rcases hf with ⟨c, h, d, shp, hev, hb, _⟩ | ⟨c, h, hev, hb, _⟩ | ⟨c, h, hev, hb, _⟩
    · rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | exact Or.inl ⟨rfl, hb.symm⟩
          | exact Or.inr (Or.inl ⟨rfl, hb.symm⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩)))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩))))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩)))))))
    · rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb.symm⟩))))))))
    · obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hb.symm⟩))))))))
  intro f g base gen hf hg
  rcases key f base gen hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases key g _ gen hg with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> first | rfl | (cases h)

/-- Each cell of the witness run is created once. -/
theorem occursCreatedOnce : ∀ a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2,
    occursX.Created a base s1 gen o1 l1 k1 p1 → occursX.Created b base s2 gen o2 l2 k2 p2 → a = b := by
  intro a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
  obtain ⟨c, dur, _, _, hae⟩ := ha
  obtain ⟨c', dur', _, _, hbe⟩ := hb
  have ha10 := allocCases a c base s1 gen o1 l1 k1 p1 dur _ _ hae
  have hb10 := allocCases b c' base s2 gen o2 l2 k2 p2 dur' _ _ hbe
  obtain ⟨_, _, _, _, _, _, haOr⟩ := ha10
  obtain ⟨_, _, _, _, _, _, hbOr⟩ := hb10
  rcases haOr with h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, hB, _, _⟩ := h <;> subst hB <;>
    (rcases hbOr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      (obtain ⟨rfl, hB', _, _⟩ := h' <;> omega))

/-- Allocations of the witness run never overlap. -/
theorem occursDisjoint : Disjoint occursX := by
  have hsize : ∀ a b s g o l k p, occursX.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, hae⟩ := ha
    have ha10 := allocCases a c b s g o l k p dur _ _ hae
    obtain ⟨_, hs, _, _, _, _, haOr⟩ := ha10
    subst hs
    rcases haOr with h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨rfl, hB, _, _⟩ := h <;> subst hB <;> exact ⟨by omega, by omega⟩
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h12 h21
  obtain ⟨c, dur, _, _, hae⟩ := ha
  obtain ⟨c', dur', _, _, hbe⟩ := hb
  have ha10 := allocCases a c b1 s1 g1 o1 l1 k1 p1 dur _ _ hae
  have hb10 := allocCases b c' b2 s2 g2 o2 l2 k2 p2 dur' _ _ hbe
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


theorem liveH0at42 : occursX.LiveAt 42 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveH1at43 : occursX.LiveAt 43 116 0 := by
  refine ⟨2, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHeAt44 : occursX.LiveAt 44 180 0 := by
  refine ⟨6, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem live196At45 : occursX.LiveAt 45 196 0 := by
  refine ⟨7, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHpAt46 : occursX.LiveAt 46 212 0 := by
  refine ⟨8, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨_, _, rfl⟩ | ⟨rfl, _, _⟩
      · cases hb1
      · exact Or.inl rfl
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem liveHkeyAt47 : occursX.LiveAt 47 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

theorem live500At48 : occursX.LiveAt 48 500 0 := by
  refine ⟨10, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by have := uniqCrash k hk; subst this; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases hf with hf | hf | hf
    · obtain ⟨c, h, d, shp, hev, hb1, _⟩ := hf
      rcases uniqFree f c h d shp hev with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ |
        ⟨rfl, _, rfl, _⟩ <;>
        first
          | (cases hb1; exact Or.inl rfl)
          | (cases hb1; exact Or.inr (Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩))
          | cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      rcases uniqQuarantine f c h hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hb1
    · obtain ⟨c, h, hev, hb1, _⟩ := hf
      obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h hev
      cases hb1

end Gabbro.Core.Axiomatic
