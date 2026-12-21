module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursHolds
import Mathlib.Tactic.IntervalCases

/-
  First part, split out of `Occurs/OccursLive` for size.
  Liveness in the witness run: every handle use follows its allocation and no cell that it needs is
  ended before the use. Each cell is created once and ended at most once, and allocations never overlap
  because distinct bases of size one cannot overlap.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Every end in the witness run, by cell base and index. -/
theorem occursEndsCases : ∀ f base gen, occursX.Ends f base gen →
    (base = 148 ∧ f = 20) ∨ (base = 132 ∧ f = 19) ∨ (base = 164 ∧ f = 21) ∨
    (base = 100 ∧ f = 42) ∨ (base = 116 ∧ f = 43) ∨ (base = 180 ∧ f = 44) ∨
    (base = 196 ∧ f = 45) ∨ (base = 212 ∧ f = 46) ∨ (base = 300 ∧ f = 47) ∨
    (base = 500 ∧ f = 48) := by
  intro f base gen hf
  rcases hf with hf | hf | hf
  · obtain ⟨c, h, d, shp, hev, hb, _⟩ := hf
    rcases uniqFree f c h d shp hev with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ |
      ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩
    · exact Or.inl ⟨hb.symm, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb.symm, rfl⟩))))))))
  · obtain ⟨c, h, shp, hev, hb, _⟩ := hf
    rcases uniqQuarantine f c h shp hev with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact Or.inr (Or.inl ⟨hb.symm, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩)))))))
  · obtain ⟨c, h, shp, hev, hb, _⟩ := hf
    obtain ⟨rfl, rfl, rfl⟩ := uniqRevoke f c h shp hev
    exact Or.inr (Or.inr (Or.inl ⟨hb.symm, rfl⟩))

/-- The witness run shares no handle. -/
theorem occursNoShare (s c d : Nat) (h : Handle) (shp : Nat) : occursX.event s ≠ some (.share c d h shp) := by
  intro hev
  have hm := List.mem_of_getElem? hev
  simp only [occursEvs, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at hm

/-- No handle is ever given to context 2. -/

theorem liveH0at11 : occursX.LiveAt 11 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveH0at12 : occursX.LiveAt 12 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveH0at15 : occursX.LiveAt 15 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveH0at34 : occursX.LiveAt 34 100 0 := by
  refine ⟨1, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveHeAt13 : occursX.LiveAt 13 180 0 := by
  refine ⟨6, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveH1at14 : occursX.LiveAt 14 116 0 := by
  refine ⟨2, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveHkeyAt15 : occursX.LiveAt 15 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveHkeyAt16 : occursX.LiveAt 16 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveHpAt18 : occursX.LiveAt 18 212 0 := by
  refine ⟨8, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveHqat19 : occursX.LiveAt 19 132 0 := by
  refine ⟨3, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveHfAt20 : occursX.LiveAt 20 148 0 := by
  refine ⟨4, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

theorem liveHrAt21 : occursX.LiveAt 21 164 0 := by
  refine ⟨5, 1, 0, 0, .data, 0, ?_, ?_,
    fun ⟨k, hk, hak, _⟩ => by
      rcases hk with hk | hk
      · have h0 := uniqCrash k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega)
      · have h0 := uniqCrashWarm k hk; subst h0; exact absurd (occursHbForward _ _ hak) (by omega), ?_⟩
  · exact Or.inl ⟨0, 0, _, _, rfl⟩
  · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
  · intro f hf
    rcases occursEndsCases f _ _ hf with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
      ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
      first
        | exact Or.inl rfl
        | exact Or.inr (Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩)
        | cases hb

end Gabbro.Core.Axiomatic
