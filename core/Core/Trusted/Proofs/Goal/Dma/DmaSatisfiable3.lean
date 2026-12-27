module

public import Core.Trusted.Proofs.Memory.Order.Forward
public import Core.Trusted.Proofs.Goal.DmaSatisfiable

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A queued device write and an erasure of its cell, with no program order and no hand-over. -/
def dmaEraseDevEx : Execution where
  size := 2
  event := fun i => match i with
    | 0 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 1 => some (.erase 0 ⟨0, 0, true⟩)
    | _ + 2 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaEraseDevEx_cases {i : Nat} {e : Ev} (h : dmaEraseDevEx.event i = some e) :
    (i = 0 ∧ e = .devWrite ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }) ∨
    (i = 1 ∧ e = .erase 0 ⟨0, 0, true⟩) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr ⟨rfl, by cases h; rfl⟩
      | succ i => cases h

/-- No happens-before edge exists in `dmaEraseDevEx`: no synchronisation fits its two events. -/
theorem dmaEraseDevEx_hb {a b : Nat} (h : Hb dmaEraseDevEx a b) : False := by
  induction h with
  | po hp => exact False.elim hp
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | hh | ⟨_, _, _, _, _, hi, hj, _, _⟩ |
      ⟨_, _, _, hi, hj, _⟩ | ⟨_, ⟨_, _, _, _, _, hj, hi, _⟩ | ⟨_, _, _, _, _, hi, hj⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, hj⟩ | ⟨hh, ee, vv, _, hdrainEq, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _, _⟩ | hth
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    · exact False.elim hh
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj
    ·       rcases dmaEraseDevEx_cases hp.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hp.1 <;> cases hj
    · rcases dmaEraseDevEx_cases hdrainEq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hdrainEq
    · rcases dmaEraseDevEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
    · refine (noThrough (fun k e hk => ?_) _ _ hth).elim
      rcases dmaEraseDevEx_cases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | trans _ _ ih1 _ => exact False.elim ih1

/-- `dmaEraseDevEx` with program order from the device write to the erasure. -/
def dmaEraseDevExHb : Execution :=
  { dmaEraseDevEx with po := fun i j => i = 0 ∧ j = 1 }

/-- The device-write conjunct of `ErasesOrdered` holds when the write is ordered before the
    erasure of its cell. -/
theorem erasesOrdered_devWrite_pos_erfuellbar :
    ∃ x : Execution, (∀ i j h e c h', x.event i = some (.devWrite h e) →
      x.event j = some (.erase c h') → x.StartedAt e.ctx i → h'.base = h.base → h'.gen = h.gen →
      Hb x i j ∨ Hb x j i) ∧
      (∃ i h e, x.event i = some (.devWrite h e)) ∧
      ∃ j c h, x.event j = some (.erase c h) := by
  refine ⟨dmaEraseDevExHb, ?_, ⟨0, _, _, rfl⟩, ⟨1, 0, ⟨0, 0, true⟩, rfl⟩⟩
  intro i j h e c h' hi hj _ _ _
  rcases dmaEraseDevEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaEraseDevEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact Or.inl (Hb.po ⟨rfl, rfl⟩)

/-- The device-write conjunct of `ErasesOrdered` can fail: a device write and the erasure of its
    cell unordered either way. -/
theorem erasesOrdered_devWrite_refutable :
    ∃ x : Execution, ¬ ∀ i j h e c h', x.event i = some (.devWrite h e) →
      x.event j = some (.erase c h') → x.StartedAt e.ctx i → h'.base = h.base → h'.gen = h.gen →
      Hb x i j ∨ Hb x j i := by
  refine ⟨dmaEraseDevEx, fun h => ?_⟩
  rcases h 0 1 ⟨0, 0, true⟩ _ 0 ⟨0, 0, true⟩ rfl rfl (Or.inl rfl) rfl rfl with h2 | h2
  · exact dmaEraseDevEx_hb h2
  · exact dmaEraseDevEx_hb h2

/-- Allocation, a queued device write, a drain of its word, and an erasure of its cell, with no
    program order and no hand-over. -/
def dmaDrainEraseEx : Execution where
  size := 4
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.drainDev 0)
    | 3 => some (.erase 0 ⟨0, 0, true⟩)
    | _ + 4 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaDrainEraseEx_cases {i : Nat} {e : Ev} (h : dmaDrainEraseEx.event i = some e) :
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .devWrite ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }) ∨
    (i = 2 ∧ e = .drainDev 0) ∨
    (i = 3 ∧ e = .erase 0 ⟨0, 0, true⟩) := by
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
              | zero => exact Or.inr (Or.inr (Or.inr ⟨rfl, by cases h; rfl⟩))
              | succ i => cases h

/-- The only happens-before edge of `dmaDrainEraseEx` is its device write synchronising with
    its drain. -/
theorem dmaDrainEraseEx_hb {a b : Nat} (h : Hb dmaDrainEraseEx a b) : a = 1 ∧ b = 2 := by
  induction h with
  | po hp => exact False.elim hp
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | hh | ⟨_, _, _, _, _, hi, hj, _, _⟩ |
      ⟨_, _, _, hi, hj, _⟩ | ⟨_, ⟨_, _, _, _, _, hj, hi, _⟩ | ⟨_, _, _, _, _, hi, hj⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, hj⟩ | ⟨hh, ee, vv, _, hdrainEq, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _, _⟩ | hth
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · exact False.elim hh
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaDrainEraseEx_cases hp.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hp.1 <;> cases hj <;> omega
    · rcases dmaDrainEraseEx_cases hdrainEq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hdrainEq
    · rcases dmaDrainEraseEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
    · refine (noThrough (fun k e hk => ?_) _ _ hth).elim
      rcases dmaDrainEraseEx_cases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨rfl, rfl⟩ := ih1
    obtain ⟨h1, -⟩ := ih2
    cases h1

/-- `dmaDrainEraseEx` with program order from the drain to the erasure. -/
def dmaDrainEraseExHb : Execution :=
  { dmaDrainEraseEx with po := fun i j => i = 2 ∧ j = 3 }

/-- The drain conjunct of `ErasesOrdered` holds when the drain is ordered before the erasure of
    the drained cell. -/
theorem erasesOrdered_drain_pos_erfuellbar :
    ∃ x : Execution, (∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
      x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' → x.StartedAt e'.ctx w →
      (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
        l < h.base + size) → Hb x i j ∨ Hb x j i) ∧
      (∃ w h e, x.event w = some (.devWrite h e)) ∧
      ∃ i l, x.event i = some (.drainDev l) := by
  refine ⟨dmaDrainEraseExHb, ?_, ⟨1, _, _, rfl⟩, ⟨2, 0, rfl⟩⟩
  intro i j l w h' e' c h hi hj _ _ _
  rcases dmaDrainEraseEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaDrainEraseEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact Or.inl (Hb.po ⟨rfl, rfl⟩)

/-- The drain conjunct of `ErasesOrdered` can fail: a drain and the erasure of the drained cell
    unordered either way. -/
theorem erasesOrdered_drain_refutable :
    ∃ x : Execution, ¬ ∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
      x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' → x.StartedAt e'.ctx w →
      (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
        l < h.base + size) → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaDrainEraseEx, fun h => ?_⟩
  have hnodrain : ∀ k, 1 < k → k < 2 → dmaDrainEraseEx.event k ≠ some (.drainDev 0) := by
    intro k hk1 hk2 hkEv
    exact absurd hk2 (by omega)
  have hnocrash : ∀ k, 1 < k → k < 2 → dmaDrainEraseEx.event k ≠ some .crash := by
    intro k hk1 hk2 hkEv
    exact absurd hk2 (by omega)
  have hnoreset : ∀ k, 1 < k → k < 2 → ∀ d, dmaDrainEraseEx.event k ≠ some (.resetDev d) := by
    intro k hk1 hk2 d hkEv
    exact absurd hk2 (by omega)
  have h2 := h 2 3 0 1 ⟨0, 0, true⟩ _ 0 ⟨0, 0, true⟩ rfl rfl
    ⟨rfl, rfl, rfl, by omega, fun w' h' e' hw1 hw2 _ _ => absurd hw2 (by omega), hnodrain, hnocrash,
      hnoreset, rfl⟩ (Or.inl rfl)
    ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩,
      by show (0 : Nat) ≤ 0; omega, by show (0 : Nat) < 0 + 1; omega⟩
  rcases h2 with h2 | h2
  · obtain ⟨h1, -⟩ := dmaDrainEraseEx_hb h2
    cases h1
  · obtain ⟨h1, -⟩ := dmaDrainEraseEx_hb h2
    cases h1

/-- The device-write conjunct of `SpatialAccess` holds with a queued device write inside its
    live cell. -/
theorem spatialAccess_devWrite_pos_erfuellbar :
    ∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
      e.kind = .write ∧ (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
        (e.kind.writes = true → kind ≠ .code)) ∧
      ∃ i h e, x.event i = some (.devWrite h e) := by
  refine ⟨dmaLiveEx, ?_, ⟨1, _, _, rfl⟩⟩
  intro i h e hi
  rcases dmaLiveEx_cases hi with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
  · cases he
  · injection he with hh hee
    subst hh
    subst hee
    exact ⟨rfl, fun _ => rfl, by show (0 : Nat) < 2 ^ 64; exact Nat.two_pow_pos 64, 0, 1, 0, 0, .data, 0,
      Or.inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, by decide, by decide, by omega,
      by show (1 : Nat) ≤ 2 ^ 64; exact Nat.one_le_pow 64 2 (by decide),
      by intro _ hcon; cases hcon⟩
  · cases he
  · cases he

/-- The device-write conjunct of `SpatialAccess` can fail: a device write with no creation of
    its cell anywhere in the execution. -/
theorem spatialAccess_devWrite_refutable :
    ∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) → e.kind = .write) ∧
      ¬ ∀ i h e, x.event i = some (.devWrite h e) →
      e.kind = .write ∧ (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
        (e.kind.writes = true → kind ≠ .code) := by
  refine ⟨dmaTypedEx, fun i h e h1 => ?_, fun h => ?_⟩
  · obtain ⟨-, h2⟩ := dmaTypedEx_cases h1
    injection h2 with h3 h4
    rw [h4]
  obtain ⟨-, -, -, n, _, _, _, _, _, hcreated, -⟩ := h 0 ⟨0, 0, true⟩ _ rfl
  rcases hcreated with ⟨c, dur, ly, shp, hn⟩ | ⟨c, dur, ly, shp, content, hn⟩
  all_goals
    obtain ⟨rfl, hev⟩ := dmaTypedEx_cases hn
    cases hev

/-- Allocation of a cell labelled `0` and a queued device write labelled `1` on it. -/
def dmaLabelEx : Execution where
  size := 2
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0, label := 1 })
    | _ + 2 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- `dmaLabelEx` with a device write labelled `0`. -/
def dmaPlainEx : Execution where
  size := 2
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1, ty := 0 })
    | _ + 2 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- The device-write conjunct of `StoresWithinLabel` holds with a queued device write labelled
    `0` into a cell the program made: label `0` flows anywhere. -/
theorem storesWithinLabel_devWrite_pos_erfuellbar :
    ∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) → e.kind.writes = true →
      ∀ lb, x.CellLabel i h lb → Flows e.label lb) ∧
      ∃ i h e lb, x.event i = some (.devWrite h e) ∧ e.kind.writes = true ∧ x.CellLabel i h lb ∧ lb ≠ 1 <<< 64 := by
  refine ⟨dmaPlainEx, ?_, 1, ⟨0, 0, true⟩, _, 0, rfl, rfl, .inl ⟨0, 1, 0, .data, 0, .live, Nat.one_pos,
    .inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, rfl, nofun⟩, ?_⟩
  · intro i h e hi _ lb _
    match i, hi with
    | 0, hi => cases hi
    | 1, hi => cases hi; exact Nat.zero_and lb
  · rw [Nat.one_shiftLeft]
    exact (Nat.ne_of_lt (Nat.two_pow_pos 64))

/-- The device-write conjunct of `StoresWithinLabel` can fail: a device write labelled `1` on a
    cell labelled `0`. -/
theorem storesWithinLabel_devWrite_refutable :
    ∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) → e.kind.writes = true →
      ∀ lb, x.CellLabel i h lb → Flows e.label lb := by
  refine ⟨dmaLabelEx, fun h => ?_⟩
  have hcell : dmaLabelEx.CellLabel 1 ⟨0, 0, true⟩ 0 :=
    Or.inl ⟨0, 1, 0, .data, 0, .live, by omega,
      Or.inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, rfl, by intro hcon; cases hcon⟩
  have hflow := h 1 ⟨0, 0, true⟩ _ rfl rfl 0 hcell
  exact absurd hflow (by decide)

end Gabbro.Core.Goal
