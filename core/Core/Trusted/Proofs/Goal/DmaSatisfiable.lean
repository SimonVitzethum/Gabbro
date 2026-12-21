module

public import Core.Trusted.Goal.StatementNonVacuous2

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The empty execution: no events at all. -/
def emptyEx : Execution where
  size := 0
  event := fun _ => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- An access at word `0` by context `0`, a device write of word `0` by context `1`, and a drain
    of word `0`, with no program order and no hand-over. -/
def dmaRaceEx : Execution where
  size := 3
  event := fun i => match i with
    | 0 => some (.access ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } none 0)
    | 1 => some (.devWrite ⟨1, 0, true⟩
        { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 2, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.drainDev 0)
    | _ + 3 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaRaceEx_cases {i : Nat} {e : Ev} (h : dmaRaceEx.event i = some e) :
    (i = 0 ∧ e = .access ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } none 0) ∨
    (i = 1 ∧ e = .devWrite ⟨1, 0, true⟩
      { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 2, rf := none, width := 1,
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

/-- The only happens-before edge of `dmaRaceEx` is its device write synchronising with its drain. -/
theorem dmaRaceEx_hb {a b : Nat} (h : Hb dmaRaceEx a b) : a = 1 ∧ b = 2 := by
  induction h with
  | po hp => exact False.elim hp
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | hh | ⟨_, _, _, _, _, hi, hj, _, _⟩ |
      ⟨_, _, _, hi, hj, _⟩ | ⟨_, ⟨_, _, _, _, _, hj, hi, _⟩ | ⟨_, _, _, _, _, hi, hj⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, hj⟩ | ⟨_, _, _, _, hj, _⟩
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    · exact False.elim hh
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hi <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hp.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hp.1 <;> cases hj <;> omega
    ·       rcases dmaRaceEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
  | trans _ _ ih1 ih2 =>
    obtain ⟨rfl, rfl⟩ := ih1
    obtain ⟨h1, -⟩ := ih2
    cases h1

/-- The access/drain conjunct of `RaceFree` is satisfiable (vacuously, on the empty execution). -/
theorem raceFree_drain_erfuellbar :
    ∃ x : Execution, ∀ i j h e a d l w h' e', x.event i = some (.access h e a d) →
      x.event j = some (.drainDev l) → e.loc = l → e'.ctx ≠ e.ctx →
      newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i := by
  exact ⟨emptyEx, fun i j h e a d l w h' e' hi => by cases hi⟩

/-- The access/drain conjunct of `RaceFree` can fail: an access and a drain of another context's
    queued write, unordered either way. -/
theorem raceFree_drain_refutable :
    ∃ x : Execution, ¬ ∀ i j h e a d l w h' e', x.event i = some (.access h e a d) →
      x.event j = some (.drainDev l) → e.loc = l → e'.ctx ≠ e.ctx →
      newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i := by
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
  have hnoreset : ∀ k, 1 < k → k < 2 → ∀ d, dmaRaceEx.event k ≠ some (.resetDev d) := by
    intro k hk1 hk2 d hkEv
    exact absurd hk2 (by omega)
  have hnodrainTo : ∀ k, 1 < k → k < 2 → ∀ h' e' v, dmaRaceEx.event k ≠ some (.drainDevTo h' e' v) ∨
      e'.loc ≠ 0 := by
    intro k hk1 hk2 h' e' v'
    exact absurd hk2 (by omega)
  have h2 := h 0 2 ⟨0, 0, true⟩ _ none 0 0 1 ⟨1, 0, true⟩ _ rfl rfl rfl Nat.one_ne_zero
    ⟨rfl, rfl, rfl, by omega, hlatest, hnodrain, hnocrash, hnoreset, hnodrainTo⟩
  · rcases h2 with h2 | h2
    · obtain ⟨h1, -⟩ := dmaRaceEx_hb h2
      cases h1
    · obtain ⟨-, h2'⟩ := dmaRaceEx_hb h2
      cases h2'

/-- The device-write execution with a single queued write and no creation. -/
def dmaTypedEx : Execution where
  size := 1
  event := fun i => match i with
    | 0 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | _ + 1 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaTypedEx_cases {i : Nat} {e : Ev} (h : dmaTypedEx.event i = some e) :
    i = 0 ∧ e = .devWrite ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } := by
  cases i with
  | zero => exact ⟨rfl, by cases h; rfl⟩
  | succ i => cases h

/-- The device-write conjunct of `Typed` is satisfiable (vacuously, on the empty execution). -/
theorem typed_devWrite_erfuellbar :
    ∃ x : Execution, ∀ i h e, x.event i = some (.devWrite h e) →
      ∃ n c size owner label kind purpose dur ly shp,
        x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧ n < i ∧
        h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
        e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code) := by
  exact ⟨emptyEx, fun i h e hi => by cases hi⟩

/-- The device-write conjunct of `Typed` can fail: a device write at a hole, with no creation of
    its cell anywhere in the execution. -/
theorem typed_devWrite_refutable :
    ∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) →
      ∃ n c size owner label kind purpose dur ly shp,
        x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧ n < i ∧
        h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
        e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code) := by
  refine ⟨dmaTypedEx, fun h => ?_⟩
  obtain ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, hn, -⟩ :=
    h 0 ⟨0, 0, true⟩ _ rfl
  obtain ⟨rfl, -⟩ := dmaTypedEx_cases hn
  cases hn

/-- `LayoutOk` is satisfiable: the constant one-word layout on a one-word cell. -/
theorem layoutOk_erfuellbar : ∃ (size : Nat) (layout : Nat → Option (Nat × Nat)), LayoutOk size layout := by
  refine ⟨1, fun _ => some (0, 1), fun off ty w hoff hl => ?_⟩
  injection hl with h1
  injection h1 with hty hw
  subst hw
  exact ⟨by omega, by omega⟩

/-- `LayoutOk` can fail: a slot wider than the cell overruns its end. -/
theorem layoutOk_refutable : ∃ (size : Nat) (layout : Nat → Option (Nat × Nat)), ¬ LayoutOk size layout := by
  refine ⟨1, fun _ => some (0, 2), fun h => ?_⟩
  exact absurd (h 0 0 2 (by omega) rfl).2 (by omega)

/-- The state after allocating the one-word cell at `0` and queueing the device write on it. -/
def dmaLiveState : State :=
  { State.empty (fun _ => 0) with
    cells := fun b => if b = 0 then some
      { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
        layout := fun _ => some (0, 1), exec := false } else none
    held := fun c => if c = 0 then [⟨0, 0, true⟩] else []
    devPending := [(0, ⟨0, 0, true⟩,
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
        ty := 0 })] }

/-- `memorySafeAt` at a drain is satisfiable: the queued entry's cell lives. -/
theorem memorySafeAt_drain_erfuellbar : ∃ s : State, memorySafeAt s (.drainDev 0) := by
  refine ⟨dmaLiveState, 0, ⟨0, 0, true⟩, _, rfl, rfl, ⟨?_, _, rfl, rfl, rfl⟩, rfl, _, rfl,
    Nat.zero_le _, Nat.one_pos, rfl, rfl, Nat.le_refl _, fun vp ps sz hm => by cases hm⟩
  exact List.Mem.head _

/-- `memorySafeAt` at a drain can fail: the entry the drain pins (the newest at the word) names a
    dead cell, even though an older entry at the same word is live. -/
theorem memorySafeAt_drain_refutable : ∃ s : State, ¬ memorySafeAt s (.drainDev 0) := by
  refine ⟨{ State.empty (fun _ => 0) with
    cells := fun _ => some
      { size := 1, owner := 0, gen := 1, label := 0, kind := .data, purpose := 0, state := .live,
        layout := fun _ => some (0, 1), exec := false }
    held := fun _ => [⟨0, 0, true⟩, ⟨0, 1, true⟩]
    devPending := [(0, ⟨0, 0, true⟩,
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
          ty := 0 }),
      (0, ⟨0, 1, true⟩,
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
          ty := 0 })] }, fun h => ?_⟩
  obtain ⟨c, via, ev, hfind, -, hu, -⟩ := h
  have hfind0 : ({ State.empty (fun _ => 0) with
      cells := fun _ => some
        { size := 1, owner := 0, gen := 1, label := 0, kind := .data, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }
      held := fun _ => [⟨0, 0, true⟩, ⟨0, 1, true⟩]
      devPending := [(0, ⟨0, 0, true⟩,
          { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
            ty := 0 }),
        (0, ⟨0, 1, true⟩,
          { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
            ty := 0 })] } : State).devPending.find? (fun p => p.2.2.loc = 0) =
      some (0, ⟨0, 0, true⟩,
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1,
          ty := 0 }) := rfl
  injection hfind0.symm.trans hfind with h1
  injection h1 with _ h2
  injection h2 with hvia _
  subst hvia
  obtain ⟨_, cell, hcell, _, hgen⟩ := hu
  have hcell1 : cell =
      { size := 1, owner := 0, gen := 1, label := 0, kind := .data, purpose := 0, state := .live,
        layout := fun _ => some (0, 1), exec := false } := (Option.some.inj hcell).symm
  subst hcell1
  cases hgen

/-- Allocation, a queued device write, a free of its cell, and a drain of its word. -/
def dmaLiveEx : Execution where
  size := 4
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.free 0 ⟨0, 0, true⟩ 0 0)
    | 3 => some (.drainDev 0)
    | _ + 4 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaLiveEx_cases {i : Nat} {e : Ev} (h : dmaLiveEx.event i = some e) :
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .devWrite ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }) ∨
    (i = 2 ∧ e = .free 0 ⟨0, 0, true⟩ 0 0) ∨
    (i = 3 ∧ e = .drainDev 0) := by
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

/-- The drain-liveness conjunct of `Temporal` is satisfiable (vacuously, on the empty execution). -/
theorem temporal_drain_erfuellbar :
    ∃ x : Execution, ∀ i l w h e, x.event i = some (.drainDev l) →
      newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i ∧
      ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
        (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g) := by
  exact ⟨emptyEx, fun i l w h e hi => by cases hi⟩

/-- The drain-liveness conjunct of `Temporal` can fail: the drained entry's cell was freed before
    the drain. -/
theorem temporal_drain_refutable :
    ∃ x : Execution, ¬ ∀ i l w h e, x.event i = some (.drainDev l) →
      newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i ∧
      ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
        (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g) := by
  refine ⟨dmaLiveEx, fun hT => ?_⟩
  have hnew : newestDevWriteAt dmaLiveEx.event 0 1 3 ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } := by
    refine ⟨rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro w' h' e' hw1 hw2 hev' _
      rcases dmaLiveEx_cases hev' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hw1 (by omega)
      · exact absurd hw1 (by omega)
      · cases hev'
      · exact absurd hw2 (by omega)
    · intro k hk1 hk2 hkEv
      rcases dmaLiveEx_cases hkEv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hk1 (by omega)
      · cases hkEv
      · cases hkEv
      · exact absurd hk2 (by omega)
    · intro k hk1 hk2 hkEv
      rcases dmaLiveEx_cases hkEv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hk1 (by omega)
      · cases hkEv
      · cases hkEv
      · exact absurd hk2 (by omega)
    · intro k hk1 hk2 d hkEv
      rcases dmaLiveEx_cases hkEv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hk1 (by omega)
      · cases hkEv
      · cases hkEv
      · exact absurd hk2 (by omega)
    · intro k hk1 hk2 h' e' v'
      refine Or.inl (fun hh => ?_)
      rcases dmaLiveEx_cases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hh

  obtain ⟨-, hne, -⟩ := hT 3 0 1 ⟨0, 0, true⟩ _ rfl hnew
  exact hne ⟨2, by omega, Or.inl ⟨0, ⟨0, 0, true⟩, 0, 0, rfl, rfl, rfl⟩⟩

end Gabbro.Core.Goal
