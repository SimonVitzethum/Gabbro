module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursHolds
import Mathlib.Tactic.IntervalCases

/-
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

theorem liveH0at42 : occursX.LiveAt 42 100 0 := by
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

theorem liveH1at43 : occursX.LiveAt 43 116 0 := by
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

theorem liveHeAt44 : occursX.LiveAt 44 180 0 := by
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

theorem liveH196at45 : occursX.LiveAt 45 196 0 := by
  refine ⟨7, 1, 0, 0, .data, 0, ?_, ?_,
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

theorem liveHpAt46 : occursX.LiveAt 46 212 0 := by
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

theorem liveHkeyAt47 : occursX.LiveAt 47 300 0 := by
  refine ⟨9, 1, 0, 0, .key, 5, ?_, ?_,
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

theorem liveH500at48 : occursX.LiveAt 48 500 0 := by
  refine ⟨10, 1, 0, 0, .data, 0, ?_, ?_,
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

/-- At the domain switch of the witness run, every held cell has ended before and no lock
    or ticket is outstanding. -/
theorem occursNoLeakSwitch :
    (∀ i c d h shp, occursX.event i = some (.switchDomain c d shp) → occursX.Holds c h i →
      (∀ f, occursX.Ends f h.base h.gen → f < i → Hb occursX f i) ∧
      ((∀ n c' size o lb k pu du ly shp, (occursX.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
          ∃ content, occursX.event n = some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) →
        c' = 0 ∨ ∃ s c₀ d, occursX.event s = some (.spawn c₀ c' d) ∧ s < i ∧
          ∀ k, s < k → k < i → occursX.event k ≠ some .crash ∧ occursX.event k ≠ some .crashWarm) →
      ∃ f, occursX.Ends f h.base h.gen ∧ Hb occursX f i)) ∧
    (∀ i c d l r shp, occursX.event i = some (.switchDomain c d shp) →
      (∀ a, occursX.event a = some (.lockAcquire c l r) → Hb occursX a i →
            occursX.CrashBetween a i ∨ ∃ t, Hb occursX a t ∧ Hb occursX t i ∧
              occursX.event t = some (.lockRelease c l)) ∧
        ∀ w, occursX.event w = some (.lockWait c l) → Hb occursX w i →
          occursX.CrashBetween w i ∨ ∃ a r', occursX.event a = some (.lockAcquire c l r') ∧
            Hb occursX w a ∧ Hb occursX a i) := by
  refine ⟨?_, ?_⟩
  · intro i c d h shp hev hh
    obtain ⟨rfl, rfl, rfl⟩ := uniqSwitchDomain i c d shp hev
    have hord : ∀ f, occursX.Ends f h.base h.gen → f < 49 → Hb occursX f 49 := by
      intro f hf _
      rcases hf with ⟨c', h', d, shp', hev', -, -⟩ | ⟨c', h', shp', hev', -, -⟩ |
        ⟨c', h', shp', hev', -, -⟩
      · rcases uniqFree f c' h' d shp' hev' with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ |
          ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ |
          ⟨rfl, -, -, -⟩ <;>
          exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
      · rcases uniqQuarantine f c' h' shp' hev' with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
          exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, -, -⟩ := uniqRevoke f c' h' shp' hev'
        exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hord, fun _ => ?_⟩
    obtain ⟨s, -, hg, -⟩ := hh
    rcases hg with hg | hg | hg | hg | hg | hg
    · obtain ⟨size, owner, label, kind, purpose, dur, _, _, hes, _⟩ := hg
      have hA := allocCases s 0 h.base size h.gen owner label kind purpose dur _ _ hes
      obtain ⟨-, -, hg0, -, -, -, ha⟩ := hA
      rcases ha with ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩ |
        ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩ | ⟨-, hb, -, -⟩
      · exact ⟨42, Or.inl ⟨0, occursH0, 0, 0, rfl, hb.symm, hg0.symm⟩,
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨43, Or.inl ⟨0, occursH1, 0, 0, rfl, hb.symm, hg0.symm⟩,
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨19, Or.inr (Or.inl ⟨0, occursHq, 0, rfl, hb.symm, hg0.symm⟩),
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨20, Or.inl ⟨0, occursHf, 0, 0, rfl, hb.symm, hg0.symm⟩,
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨21, Or.inr (Or.inr ⟨0, occursHr, 0, rfl, hb.symm, hg0.symm⟩),
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨44, Or.inl ⟨0, occursHe, 0, 0, rfl, hb.symm, hg0.symm⟩,
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨45, Or.inl ⟨0, occursH196, 0, 0, rfl, hb.symm, hg0.symm⟩,
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨46, Or.inr (Or.inl ⟨0, occursHpR, 0, rfl, hb.symm, hg0.symm⟩),
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨47, Or.inl ⟨0, occursHkey, 0, 0, rfl, hb.symm, hg0.symm⟩,
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨48, Or.inl ⟨0, occursH500, 0, 0, rfl, hb.symm, hg0.symm⟩,
          Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨size, owner, label, kind, purpose, dur, _, _, _, hes, _⟩ := hg
      exact (allocFreshCases s 0 h.base size h.gen owner label kind purpose dur _ _ _ hes).elim
    · obtain ⟨d, a, shp, hes⟩ := hg
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := uniqGrant s d 0 h a shp hes
      exact ⟨43, Or.inl ⟨0, occursH1, 0, 0, rfl, rfl, rfl⟩,
        Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨d, shp, hes⟩ := hg
      exact absurd hes (occursNoShare s d 0 h shp)
    · obtain ⟨h0, shp, hes, hb0, hg0, -⟩ := hg
      obtain ⟨rfl, -, rfl⟩ := uniqProtect s 0 h0 shp hes
      exact ⟨46, Or.inr (Or.inl ⟨0, occursHpR, 0, rfl, hb0, hg0⟩),
        Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨c', hs, _shp, hes, -, hmem⟩ := hg
      obtain ⟨-, -, -, rfl⟩ := uniqPreempt s 0 c' hs _shp hes
      exact absurd hmem List.not_mem_nil
  · intro i c d l r shp hev
    obtain ⟨rfl, rfl, rfl⟩ := uniqSwitchDomain i c d shp hev
    refine ⟨?_, ?_⟩
    · intro a ha _
      obtain ⟨rfl, -, rfl, rfl⟩ := uniqLockAcquire a 0 l r ha
      exact Or.inr ⟨33, Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩,
        Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · intro w hw _
      have hwlt := occursEvLt w _ hw
      interval_cases w <;> cases hw
      exact Or.inr ⟨32, 5, rfl, Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩,
        Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Each cell of the witness run is ended at most once. -/
theorem occursEndsOnce : ∀ f g base gen, occursX.Ends f base gen → occursX.Ends g base gen → f = g := by
  intro f g base gen hf hg
  rcases occursEndsCases f base gen hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases occursEndsCases g _ gen hg with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first | rfl | (cases h)

/-- Each cell of the witness run is created once. -/
theorem occursCreatedOnce : ∀ a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2,
    occursX.Created a base s1 gen o1 l1 k1 p1 → occursX.Created b base s2 gen o2 l2 k2 p2 → a = b := by
  intro a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
  rcases ha with ⟨c, dur, _, _, hae⟩ | ⟨c, dur, _, _, _, hae⟩
  · rcases hb with ⟨c', dur', _, _, hbe⟩ | ⟨c', dur', _, _, _, hbe⟩
    · have ha10 := allocCases a c base s1 gen o1 l1 k1 p1 dur _ _ hae
      have hb10 := allocCases b c' base s2 gen o2 l2 k2 p2 dur' _ _ hbe
      obtain ⟨_, _, _, _, _, _, haOr⟩ := ha10
      obtain ⟨_, _, _, _, _, _, hbOr⟩ := hb10
      rcases haOr with h | h | h | h | h | h | h | h | h | h <;>
        obtain ⟨rfl, hB, _, _⟩ := h <;> subst hB <;>
        (rcases hbOr with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
          (obtain ⟨rfl, hB', _, _⟩ := h' <;> omega))
    · exact (allocFreshCases b c' base s2 gen o2 l2 k2 p2 dur' _ _ _ hbe).elim
  · exact (allocFreshCases a c base s1 gen o1 l1 k1 p1 dur _ _ _ hae).elim

/-- Allocations of the witness run never overlap. -/
theorem occursDisjoint : Disjoint occursX := by
  have hsize : ∀ a b s g o l k p, occursX.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hae⟩ | ⟨c, dur, _, _, _, hae⟩
    · have ha10 := allocCases a c b s g o l k p dur _ _ hae
      obtain ⟨_, hs, _, _, _, _, haOr⟩ := ha10
      subst hs
      rcases haOr with h | h | h | h | h | h | h | h | h | h <;>
        obtain ⟨rfl, hB, _, _⟩ := h <;> subst hB <;> exact ⟨by omega, by omega⟩
    · exact (allocFreshCases a c b s g o l k p dur _ _ _ hae).elim
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h12 h21
  rcases ha with ⟨c, dur, _, _, hae⟩ | ⟨c, dur, _, _, _, hae⟩
  · rcases hb with ⟨c', dur', _, _, hbe⟩ | ⟨c', dur', _, _, _, hbe⟩
    · have ha10 := allocCases a c b1 s1 g1 o1 l1 k1 p1 dur _ _ hae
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
    · exact (allocFreshCases b c' b2 s2 g2 o2 l2 k2 p2 dur' _ _ _ hbe).elim
  · exact (allocFreshCases a c b1 s1 g1 o1 l1 k1 p1 dur _ _ _ hae).elim

end Gabbro.Core.Axiomatic
