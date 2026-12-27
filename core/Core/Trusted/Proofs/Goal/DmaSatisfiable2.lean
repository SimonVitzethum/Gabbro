module

public import Core.Trusted.Proofs.Memory.Order.Forward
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
      ∃ i j h e a d l w h' e', x.event i = some (.access h e a d) ∧ x.event j = some (.drainDev l) ∧ e.loc = l ∧
        e'.ctx ≠ e.ctx ∧ newestDevWriteAt x.event l w j h' e' := by
  refine ⟨dmaRaceExHb, ?_, ⟨0, 2, _, _, _, _, 0, 1, _, _, rfl, rfl, rfl, Nat.one_ne_zero,
    ⟨rfl, rfl, rfl, by omega, fun _ _ _ _ b => absurd b (by omega),
      fun _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega), rfl⟩⟩⟩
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
      ∃ i j l w h' e' h e a d, x.event i = some (.drainDev l) ∧ x.event j = some (.access h e a d) ∧ e.loc = l ∧
        e'.ctx ≠ e.ctx ∧ newestDevWriteAt x.event l w i h' e' := by
  refine ⟨dmaRaceExHb, ?_, ⟨2, 0, 0, 1, _, _, _, _, _, _, rfl, rfl, rfl, Nat.one_ne_zero,
    ⟨rfl, rfl, rfl, by omega, fun _ _ _ _ b => absurd b (by omega),
      fun _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega), rfl⟩⟩⟩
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
  have hnodrain : ∀ k, 1 < k → k < 2 → dmaRaceEx.event k ≠ some (.drainDev 0) := by
    intro k hk1 hk2 hkEv
    exact absurd hk2 (by omega)
  have hnocrash : ∀ k, 1 < k → k < 2 → dmaRaceEx.event k ≠ some .crash := by
    intro k hk1 hk2 hkEv
    exact absurd hk2 (by omega)
  have hnoreset : ∀ k, 1 < k → k < 2 → ∀ d, dmaRaceEx.event k ≠ some (.resetDev d) := by
    intro k hk1 hk2 d hkEv
    exact absurd hk2 (by omega)
  have h2 := h 2 0 0 1 ⟨1, 0, true⟩ _ ⟨0, 0, true⟩ _ none 0 rfl rfl rfl Nat.one_ne_zero
    ⟨rfl, rfl, rfl, by omega, fun w' h' e' hw1 hw2 _ _ => absurd hw2 (by omega), hnodrain, hnocrash,
      hnoreset, rfl⟩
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

/-- The happens-before edges of `dmaLiveNoFreeEx`: program order, the device write
    synchronising with its drain, and their composition. -/
theorem dmaLiveNoFreeEx_hb {a b : Nat} (h : Hb dmaLiveNoFreeEx a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by
  induction h with
  | po hp => exact Or.inl hp
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | hh | ⟨_, _, _, _, _, hi, hj, _, _⟩ |
      ⟨_, _, _, hi, hj, _⟩ | ⟨_, ⟨_, _, _, _, _, hj, hi, _⟩ | ⟨_, _, _, _, _, hi, hj⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, hj⟩ | ⟨hh, ee, vv, _, hdrainEq, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _, _⟩ | hth
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · exact False.elim hh
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hp.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hp.1 <;> cases hj <;> omega
    · rcases dmaLiveNoFreeEx_cases hdrainEq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hdrainEq
    · rcases dmaLiveNoFreeEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
    · refine (noThrough (fun k e hk => ?_) _ _ hth).elim
      rcases dmaLiveNoFreeEx_cases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ih2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- The drain-liveness conjunct of `Temporal` holds with a queued device write whose cell is
    alive at the write and never ended before the drain. -/
theorem temporal_drain_pos_erfuellbar :
    ∃ x : Execution, (∀ i l w h e, x.event i = some (.drainDev l) →
      newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i ∧
      ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
        (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
      ∃ i l w h e, x.event i = some (.drainDev l) ∧ newestDevWriteAt x.event l w i h e := by
  refine ⟨dmaLiveNoFreeEx, ?_, ⟨2, 0, 1, _, _, rfl, ⟨rfl, rfl, rfl, by omega, fun _ _ _ _ b => absurd b (by omega),
      fun _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega), rfl⟩⟩⟩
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
      refine ⟨⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, Hb.po ⟨rfl, rfl⟩, ?_, ?_⟩,
        ?_, ?_⟩
      · rintro ⟨k, hk, -, -⟩
        rcases hk with hk | hk <;>
          rcases dmaLiveNoFreeEx_cases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hk
      · intro f hf
        rcases hf with ⟨c, h2, d, shp, hf, -, -⟩ | ⟨c, h2, _shp, hf, -, -⟩ | ⟨c, h2, _shp, hf, -, -⟩ <;>
          rcases dmaLiveNoFreeEx_cases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hf
      · rintro ⟨f, -, hf⟩
        rcases hf with ⟨c, h2, d, shp, hf, -, -⟩ | ⟨c, h2, _shp, hf, -, -⟩ | ⟨c, h2, _shp, hf, -, -⟩ <;>
          rcases dmaLiveNoFreeEx_cases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hf
      · rintro ⟨k, hk1, hk2, -, -⟩
        rcases dmaLiveNoFreeEx_hb hk1 with ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
        · cases h1
        · subst h2
          omega
        · cases h1
    · cases hev

/-- Allocation, a queued device write, a protect of its cell by the writing context, and a
    drain of its word, in total program order. -/
def dmaProtectEx : Execution where
  size := 4
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.protect 0 ⟨0, 0, true⟩ 0)
    | 3 => some (.drainDev 0)
    | _ + 4 => none
  po := fun i j => i < j
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- The drain clause of `Temporal` can fail through the new loss component alone: the cell
    lives at the write and never ends, but the protect between the write and the drain loses
    the writable handle with no giving-back before the drain. -/
theorem temporal_drain_loses_refutable :
    ∃ x : Execution, ¬ ∀ i l w h e, x.event i = some (.drainDev l) →
      newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i ∧
      ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
        (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g) := by
  refine ⟨dmaProtectEx, fun hall => ?_⟩
  have hnew : newestDevWriteAt dmaProtectEx.event 0 1 3 ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } := by
    refine ⟨rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro w' h' e' hw1 hw2 hev' _
      have hw'2 : w' = 2 := by omega
      subst hw'2
      cases hev'
    · intro k hk1 hk2 hkEv
      have hk2' : k = 2 := by omega
      subst hk2'
      cases hkEv
    · intro k hk1 hk2 hkEv
      have hk2' : k = 2 := by omega
      subst hk2'
      cases hkEv
    · intro k hk1 hk2 d hkEv
      have hk2' : k = 2 := by omega
      subst hk2'
      cases hkEv
    · rfl
  obtain ⟨-, -, hnl⟩ := hall 3 0 1 ⟨0, 0, true⟩ _ rfl hnew
  refine hnl ⟨2, Hb.po (show (1 : Nat) < 2 by omega), by omega,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, 0, true⟩, 0, rfl, rfl, rfl⟩)))), Or.inr ?_⟩
  intro g hg1 hg2 hg
  have hg2eq : g = 2 := by omega
  subst hg2eq
  have he2 : dmaProtectEx.event 2 = some (.protect 0 ⟨0, 0, true⟩ 0) := rfl
  rcases hg with ⟨_, _, _, _, _, _, _, _, hev, -⟩ | ⟨_, _, _, _, _, _, _, _, _, hev, -⟩ |
    ⟨_, _, _, hev⟩ | ⟨_, _, hev⟩ | ⟨_, _shp, hev, -, -, hwf⟩ | ⟨_, _, _shp, hev, -, -⟩
  · rw [he2] at hev; cases hev
  · rw [he2] at hev; cases hev
  · rw [he2] at hev; cases hev
  · rw [he2] at hev; cases hev
  · cases hwf
  · rw [he2] at hev; cases hev

/-- Allocation, a queued device write by context `0`, a grant of its handle away and a share
    back (which gives it back in index order), a second grant away, and a drain of its word.
    Program order reaches the losses from the write but nothing out of the second loss, so the
    second loss has no happens-before path to the drain. -/
def dmaDrainReLossEx : Execution where
  size := 6
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.grant 0 1 ⟨0, 0, true⟩ none 0)
    | 3 => some (.share 1 0 ⟨0, 0, true⟩ 0)
    | 4 => some (.grant 0 1 ⟨0, 0, true⟩ none 0)
    | 5 => some (.drainDev 0)
    | _ + 6 => none
  po := fun i j => i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 4)
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaDrainReLossEx_cases {i : Nat} {e : Ev} (h : dmaDrainReLossEx.event i = some e) :
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .devWrite ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }) ∨
    (i = 2 ∧ e = .grant 0 1 ⟨0, 0, true⟩ none 0) ∨
    (i = 3 ∧ e = .share 1 0 ⟨0, 0, true⟩ 0) ∨
    (i = 4 ∧ e = .grant 0 1 ⟨0, 0, true⟩ none 0) ∨
    (i = 5 ∧ e = .drainDev 0) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)
      | succ i =>
          cases i with
          | zero => exact Or.inr (Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩))
          | succ i =>
              cases i with
              | zero => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)))
              | succ i =>
                  cases i with
                  | zero =>
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩))))
                  | succ i =>
                      cases i with
                      | zero =>
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by cases h; rfl⟩))))
                      | succ i => cases h

/-- The happens-before edges of `dmaDrainReLossEx`: program order out of the device write to
    the two grants and the share, the device write synchronising with its drain, and nothing
    out of the second grant. -/
theorem dmaDrainReLossEx_hb {a b : Nat} (h : Hb dmaDrainReLossEx a b) :
    (a = 1 ∧ (b = 2 ∨ b = 3 ∨ b = 4)) ∨ (a = 1 ∧ b = 5) := by
  induction h with
  | po hp => exact Or.inl hp
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | hh | ⟨_, _, _, _, _, hi, hj, _, _⟩ |
      ⟨_, _, _, hi, hj, _⟩ | ⟨_, ⟨_, _, _, _, _, hj, hi, _⟩ | ⟨_, _, _, _, _, hi, hj⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, hj⟩ | ⟨hh, ee, vv, _, hdrainEq, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _, _⟩ | hth
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · exact False.elim hh
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hp.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ <;>
        cases hp.1 <;> cases hj <;> omega
    · rcases dmaDrainReLossEx_cases hdrainEq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hdrainEq
    · rcases dmaDrainReLossEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
    · refine (noThrough (fun k e hk => ?_) _ _ hth).elim
      rcases dmaDrainReLossEx_cases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
        ⟨-, rfl⟩ <;> rfl
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ih2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- The drain clause of `Temporal` rejects a second loss that no happens-before path joins to
    the drain: the share back gives the handle in index order after the first grant, but the
    second grant loses it before the drain with no giving-back in between, and no
    happens-before edge leads from it to the drain (the clause reads the loss at its index). -/
theorem temporal_drain_reloss_refutable :
    ∃ x : Execution, (¬ ∀ i l w h e, x.event i = some (.drainDev l) →
      newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i ∧
      ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
        (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
      Hb x 1 4 ∧ ¬ Hb x 4 5 ∧ x.Loses 0 ⟨0, 0, true⟩ 4 ∧
      ∀ g, 4 ≤ g → g < 5 → ¬ x.Gives 0 ⟨0, 0, true⟩ g := by
  have hnog : ∀ g, 4 ≤ g → g < 5 → ¬ dmaDrainReLossEx.Gives 0 ⟨0, 0, true⟩ g := by
    intro g hg1 hg2 hg
    have hg4 : g = 4 := by omega
    subst hg4
    have he4 : dmaDrainReLossEx.event 4 = some (.grant 0 1 ⟨0, 0, true⟩ none 0) := rfl
    rcases hg with ⟨_, _, _, _, _, _, _, _, hev, -⟩ | ⟨_, _, _, _, _, _, _, _, _, hev, -⟩ |
      ⟨_, _, _, hev⟩ | ⟨_, _, hev⟩ | ⟨_, _shp, hev, -, -, -⟩ | ⟨_, _, _shp, hev, -, -⟩
    · rw [he4] at hev; cases hev
    · rw [he4] at hev; cases hev
    · rw [he4] at hev; cases hev
    · rw [he4] at hev; cases hev
    · rw [he4] at hev; cases hev
    · rw [he4] at hev; cases hev
  refine ⟨dmaDrainReLossEx, ?_, Hb.po ⟨rfl, Or.inr (Or.inr rfl)⟩, ?_,
    Or.inl ⟨1, none, 0, rfl⟩, hnog⟩
  · intro hall
    have hnew : newestDevWriteAt dmaDrainReLossEx.event 0 1 5 ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } := by
      refine ⟨rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro w' h' e' hw1 hw2 hev' _
        rcases dmaDrainReLossEx_cases hev' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hw1 (by omega)
        · exact absurd hw1 (by omega)
        · cases hev'
        · cases hev'
        · cases hev'
        · exact absurd hw2 (by omega)
      · intro k hk1 hk2 hkEv
        rcases dmaDrainReLossEx_cases hkEv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hk1 (by omega)
        · exact absurd hk1 (by omega)
        · cases hkEv
        · cases hkEv
        · cases hkEv
        · exact absurd hk2 (by omega)
      · intro k hk1 hk2 hkEv
        rcases dmaDrainReLossEx_cases hkEv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hk1 (by omega)
        · exact absurd hk1 (by omega)
        · cases hkEv
        · cases hkEv
        · cases hkEv
        · exact absurd hk2 (by omega)
      · intro k hk1 hk2 d hkEv
        rcases dmaDrainReLossEx_cases hkEv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd hk1 (by omega)
        · exact absurd hk1 (by omega)
        · cases hkEv
        · cases hkEv
        · cases hkEv
        · exact absurd hk2 (by omega)
      · rfl
    obtain ⟨-, -, hnl⟩ := hall 5 0 1 ⟨0, 0, true⟩ _ rfl hnew
    exact hnl ⟨4, Hb.po ⟨rfl, Or.inr (Or.inr rfl)⟩, by omega,
      Or.inl ⟨1, none, 0, rfl⟩, Or.inr hnog⟩
  · intro hb
    rcases dmaDrainReLossEx_hb hb with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

end Gabbro.Core.Goal
