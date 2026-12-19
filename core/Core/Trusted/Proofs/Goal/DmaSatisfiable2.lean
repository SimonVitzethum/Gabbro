module

public import Core.Trusted.Proofs.Goal.DmaSatisfiable

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- `dmaRaceEx` with program order from the access to the drain. -/
def dmaRaceExHb : Execution :=
  { dmaRaceEx with po := fun i j => i = 0 ∧ j = 2 }

/-- The first drain conjunct of `RaceFree` holds with a queued device write and a drain when the
    access is ordered before the drain. -/
theorem raceFree_drain_pos_erfuellbar :
    ∃ x : Execution, (∀ i j h e a d l w h' e', x.event i = some (.access h e a d) →
      x.event j = some (.drainDev l) → e.loc = l → e'.ctx ≠ e.ctx →
      newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i) ∧
      (∃ w h e, x.event w = some (.devWrite h e)) ∧
      ∃ j l, x.event j = some (.drainDev l) := by
  refine ⟨dmaRaceExHb, ?_, ⟨1, _, _, rfl⟩, ⟨2, 0, rfl⟩⟩
  intro i j h e a d l w h' e' hi hj _ _ _
  rcases dmaRaceEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaRaceEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact Or.inl (Hb.po ⟨rfl, rfl⟩)

/-- The second drain conjunct of `RaceFree` holds with a queued device write and a drain when the
    access is ordered before the drain. -/
theorem raceFree_drain2_pos_erfuellbar :
    ∃ x : Execution, (∀ i j l w h' e' h e a d, x.event i = some (.drainDev l) →
      x.event j = some (.access h e a d) → e.loc = l → e'.ctx ≠ e.ctx →
      newestDevWriteAt x.event l w i h' e' → Hb x i j ∨ Hb x j i) ∧
      (∃ w h e, x.event w = some (.devWrite h e)) ∧
      ∃ j l, x.event j = some (.drainDev l) := by
  refine ⟨dmaRaceExHb, ?_, ⟨1, _, _, rfl⟩, ⟨2, 0, rfl⟩⟩
  intro i j l w h' e' h e a d hi hj _ _ _
  rcases dmaRaceEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaRaceEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact Or.inr (Hb.po ⟨rfl, rfl⟩)

/-- The second drain conjunct of `RaceFree` can fail: a drain and an access unordered either way. -/
theorem raceFree_drain2_refutable :
    ∃ x : Execution, ¬ ∀ i j l w h' e' h e a d, x.event i = some (.drainDev l) →
      x.event j = some (.access h e a d) → e.loc = l → e'.ctx ≠ e.ctx →
      newestDevWriteAt x.event l w i h' e' → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaRaceEx, fun h => ?_⟩
  have hlatest : ∀ w' h'' e'', 1 < w' → w' < 2 → dmaRaceEx.event w' = some (.devWrite h'' e'') →
      e''.kind.writes = true → e''.loc ≠ 0 := by
    intro w' h'' e'' hw1 hw2 hev' _
    rcases dmaRaceEx_cases hev' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd hw1 (by omega)
    · exact absurd hw1 (by omega)
    · cases hev'
  have hnodrain : ∀ k, 1 < k → k < 2 → dmaRaceEx.event k ≠ some (.drainDev 0) := by
    intro k hk1 hk2 hkEv
    exact absurd hk2 (by omega)
  have hnocrash : ∀ k, 1 < k → k < 2 → dmaRaceEx.event k ≠ some .crash := by
    intro k hk1 hk2 hkEv
    exact absurd hk2 (by omega)
  have h2 := h 2 0 0 1 ⟨1, 0, true⟩ _ ⟨0, 0, true⟩ _ none 0 rfl rfl rfl Nat.one_ne_zero
    ⟨rfl, rfl, rfl, by omega, hlatest, hnodrain, hnocrash⟩
  rcases h2 with h2 | h2
  · obtain ⟨h1, -⟩ := dmaRaceEx_hb h2
    cases h1
  · obtain ⟨h1, -⟩ := dmaRaceEx_hb h2
    cases h1

/-- The device-write conjunct of `Typed` holds with a queued device write at a well-typed hole
    of its live cell. -/
theorem typed_devWrite_pos_erfuellbar :
    ∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
      ∃ n c size owner label kind purpose dur ly shp,
        x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧ n < i ∧
        h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
        e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code)) ∧
      ∃ i h e, x.event i = some (.devWrite h e) := by
  refine ⟨dmaLiveEx, ?_, ⟨1, _, _, rfl⟩⟩
  intro i h e hi
  rcases dmaLiveEx_cases hi with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
  · cases he
  · injection he with hh hee
    subst hh
    subst hee
    exact ⟨0, 0, 1, 0, 0, .data, 0, 0, fun _ => some (0, 1), 0, rfl, by omega, by decide, rfl,
      by decide, by decide, by intro _ hcon; cases hcon⟩
  · cases he
  · cases he

/-- Allocation, a queued device write, and a drain of its word while its cell lives. -/
def dmaLiveNoFreeEx : Execution where
  size := 3
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.drainDev 0)
    | _ + 3 => none
  po := fun i j => i = 0 ∧ j = 1
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaLiveNoFreeEx_cases {i : Nat} {e : Ev} (h : dmaLiveNoFreeEx.event i = some e) :
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .devWrite ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }) ∨
    (i = 2 ∧ e = .drainDev 0) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)
      | succ i =>
          cases i with
          | zero => exact Or.inr (Or.inr ⟨rfl, by cases h; rfl⟩)
          | succ i => cases h

/-- The drain-liveness conjunct of `Temporal` holds with a queued device write whose cell is
    alive at the write and never ended before the drain. -/
theorem temporal_drain_pos_erfuellbar :
    ∃ x : Execution, (∀ i l w h e, x.event i = some (.drainDev l) →
      newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i) ∧
      (∃ w h e, x.event w = some (.devWrite h e)) ∧
      ∃ i l, x.event i = some (.drainDev l) := by
  refine ⟨dmaLiveNoFreeEx, ?_, ⟨1, _, _, rfl⟩, ⟨2, 0, rfl⟩⟩
  intro i l w h e hi hnew
  rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
  · cases he
  · cases he
  · injection he with hl
    subst hl
    rcases dmaLiveNoFreeEx_cases hnew.1 with ⟨rfl, hev⟩ | ⟨rfl, hev⟩ | ⟨rfl, hev⟩
    · cases hev
    · injection hev with hh hee
      subst hh
      subst hee
      refine ⟨⟨0, 1, 0, 0, .data, 0, ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, Hb.po ⟨rfl, rfl⟩, ?_, ?_⟩,
        ?_⟩
      · rintro ⟨k, hk, -, -⟩
        rcases dmaLiveNoFreeEx_cases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hk
      · intro f hf
        rcases hf with ⟨c, h2, d, shp, hf, -, -⟩ | ⟨c, h2, hf, -, -⟩ | ⟨c, h2, hf, -, -⟩ <;>
          rcases dmaLiveNoFreeEx_cases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hf
      · rintro ⟨f, -, hf⟩
        rcases hf with ⟨c, h2, d, shp, hf, -, -⟩ | ⟨c, h2, hf, -, -⟩ | ⟨c, h2, hf, -, -⟩ <;>
          rcases dmaLiveNoFreeEx_cases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hf
    · cases hev

end Gabbro.Core.Goal
