module

public import Core.Trusted.Proofs.Memory.Order.Forward
public import Core.Trusted.Goal.StatementNonVacuous2
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2A

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- An access at word `0` by context `0`, a device write of word `0` by context `1`, and a
    landed drain of that write, with no program order and no hand-over. -/
def dmaRaceToEx : Execution where
  size := 3
  event := fun i => match i with
    | 0 => some (.access ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } none 0)
    | 1 => some (.devWrite ⟨1, 0, true⟩
        { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 2, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.drainDevTo ⟨1, 0, true⟩
        { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 2, rf := none, width := 1,
          ty := 0 } 2)
    | _ + 3 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaRaceToEx_cases {i : Nat} {e : Ev} (h : dmaRaceToEx.event i = some e) :
    (i = 0 ∧ e = .access ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } none 0) ∨
    (i = 1 ∧ e = .devWrite ⟨1, 0, true⟩
      { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 2, rf := none, width := 1,
        ty := 0 }) ∨
    (i = 2 ∧ e = .drainDevTo ⟨1, 0, true⟩
      { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 2, rf := none, width := 1,
        ty := 0 } 2) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)
      | succ i =>
          cases i with
          | zero => exact Or.inr (Or.inr ⟨rfl, by cases h; rfl⟩)
          | succ i => cases h

/-- The only happens-before edge of `dmaRaceToEx` is its device write synchronising with its
    landed drain. -/
theorem dmaRaceToEx_hb {a b : Nat} (h : Hb dmaRaceToEx a b) : a = 1 ∧ b = 2 := by
  induction h with
  | po hp => exact False.elim hp
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | hh | ⟨_, _, _, _, _, hi, hj, _, _⟩ |
      ⟨_, _, _, hi, hj, _⟩ | ⟨_, ⟨_, _, _, _, _, hj, hi, _⟩ | ⟨_, _, _, _, _, hi, hj⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, hj⟩ | ⟨_, _, _, _, hj, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _, _⟩ | hth
    
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    · exact False.elim hh
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaRaceToEx_cases hp.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaRaceToEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hp.1 <;> cases hj <;> omega
    ·       rename_i i1 left1 right1
            rcases dmaRaceToEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj <;>
            rcases dmaRaceToEx_cases left1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases left1 <;> omega
    · rcases dmaRaceToEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
    · refine (noThrough (fun k e hk => ?_) _ _ hth).elim
      rcases dmaRaceToEx_cases hk with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;> (cases he1; rfl)
  | trans _ _ ih1 ih2 =>
    obtain ⟨rfl, rfl⟩ := ih1
    obtain ⟨h1, -⟩ := ih2
    cases h1

/-- `dmaRaceToEx` with program order from the access to the landed drain. -/
def dmaRaceToExHb : Execution :=
  { dmaRaceToEx with po := fun i j => i = 0 ∧ j = 2 }

/-- The access/landed-drain conjunct of `RaceFree` holds with a queued device write and a
    landed drain when the access is ordered before the drain. -/
theorem raceFree_drainTo_pos_erfuellbar :
    ∃ x : Execution, (∀ i j h e a d h' e' v w, x.event i = some (.access h e a d) →
      x.event j = some (.drainDevTo h' e' v) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
      pendingDevWriteAt x.event e'.loc w j h' e' → Hb x i j ∨ Hb x j i) ∧
      ∃ i j h e a d h' e' v w, x.event i = some (.access h e a d) ∧ x.event j = some (.drainDevTo h' e' v) ∧
        e.loc = e'.loc ∧ e'.ctx ≠ e.ctx ∧ pendingDevWriteAt x.event e'.loc w j h' e' := by
  refine ⟨dmaRaceToExHb, ?_, ⟨0, 2, _, _, _, _, _, _, _, 1, rfl, rfl, rfl, Nat.one_ne_zero,
    ⟨rfl, rfl, rfl, by omega, fun _ _ b => absurd b (by omega), rfl⟩⟩⟩
  intro i j h e a d h' e' v w hi hj _ _ _
  rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact Or.inl (Hb.po ⟨rfl, rfl⟩)

/-- The landed-drain/access conjunct of `RaceFree` holds with a queued device write and a
    landed drain when the access is ordered before the drain. -/
theorem raceFree_drainTo2_pos_erfuellbar :
    ∃ x : Execution, (∀ i j h' e' v w h e a d, x.event i = some (.drainDevTo h' e' v) →
      x.event j = some (.access h e a d) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
      pendingDevWriteAt x.event e'.loc w i h' e' → Hb x i j ∨ Hb x j i) ∧
      ∃ i j h' e' v w h e a d, x.event i = some (.drainDevTo h' e' v) ∧ x.event j = some (.access h e a d) ∧
        e.loc = e'.loc ∧ e'.ctx ≠ e.ctx ∧ pendingDevWriteAt x.event e'.loc w i h' e' := by
  refine ⟨dmaRaceToExHb, ?_, ⟨2, 0, _, _, _, 1, _, _, _, _, rfl, rfl, rfl, Nat.one_ne_zero,
    ⟨rfl, rfl, rfl, by omega, fun _ _ b => absurd b (by omega), rfl⟩⟩⟩
  intro i j h' e' v w h e a d hi hj _ _ _
  rcases dmaRaceToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaRaceToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact Or.inr (Hb.po ⟨rfl, rfl⟩)

/-- The access/landed-drain conjunct of `RaceFree` can fail: an access and a landed drain of
    another context's queued write, unordered either way. -/
theorem raceFree_drainTo_refutable :
    ∃ x : Execution, ¬ ∀ i j h e a d h' e' v w, x.event i = some (.access h e a d) →
      x.event j = some (.drainDevTo h' e' v) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
      pendingDevWriteAt x.event e'.loc w j h' e' → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaRaceToEx, fun h => ?_⟩
  have h2 := h 0 2 ⟨0, 0, true⟩ _ none 0 ⟨1, 0, true⟩ _ 2 1 rfl rfl rfl Nat.one_ne_zero
    ⟨rfl, rfl, rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), rfl⟩
  rcases h2 with h2 | h2
  · obtain ⟨h1, -⟩ := dmaRaceToEx_hb h2
    cases h1
  · obtain ⟨h1, -⟩ := dmaRaceToEx_hb h2
    cases h1

/-- The landed-drain/access conjunct of `RaceFree` can fail: a landed drain and an access
    unordered either way. -/
theorem raceFree_drainTo2_refutable :
    ∃ x : Execution, ¬ ∀ i j h' e' v w h e a d, x.event i = some (.drainDevTo h' e' v) →
      x.event j = some (.access h e a d) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
      pendingDevWriteAt x.event e'.loc w i h' e' → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaRaceToEx, fun h => ?_⟩
  have h2 := h 2 0 ⟨1, 0, true⟩ _ 2 1 ⟨0, 0, true⟩ _ none 0 rfl rfl rfl Nat.one_ne_zero
    ⟨rfl, rfl, rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), rfl⟩
  rcases h2 with h2 | h2
  · obtain ⟨h1, -⟩ := dmaRaceToEx_hb h2
    cases h1
  · obtain ⟨h1, -⟩ := dmaRaceToEx_hb h2
    cases h1

/-- The landed-drain conjunct of `Temporal` holds with a queued device write whose cell is
    alive at the write and never ended before the drain. -/
theorem temporal_drainTo_pos_erfuellbar :
    ∃ x : Execution, (∀ i h e v w, x.event i = some (.drainDevTo h e v) →
      pendingDevWriteAt x.event e.loc w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i ∧
      ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
        (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
      ∃ i h e v w, x.event i = some (.drainDevTo h e v) ∧ pendingDevWriteAt x.event e.loc w i h e := by
  refine ⟨xDrainBoth, ?_, ⟨2, _, _, _, 1, rfl, ⟨rfl, rfl, rfl, by omega, fun _ _ b => absurd b (by omega), rfl⟩⟩⟩
  intro i h e v w hi hpend
  rcases xDrainBoth_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
    obtain ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ :=
      xDrainBoth_cases w _ hpend.1
    · cases heq
    · cases heq
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xDrainBoth_po01,
          noCrashBetween_ofList rfl,
          fun f hf => (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim⟩
      · rintro ⟨f, -, hf⟩
        exact (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim
      · rintro ⟨k, -, -, hk, -⟩
        exact xDrainBoth_noEndsLoses.2 _ _ _ hk
    · cases heq
    · exact absurd hpend.2.2.2.1 (by omega)
    · cases heq
  · cases heq
  · cases heq

/-- Allocation, a queued device write, a protect of its cell by the writing context, and a
    landed drain of its word, in total program order. -/
def dmaProtectToEx : Execution where
  size := 4
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.protect 0 ⟨0, 0, true⟩ 0)
    | 3 => some (.drainDevTo ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } 1)
    | _ + 4 => none
  po := fun i j => i < j
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- The landed-drain conjunct of `Temporal` can fail through the loss component alone: the
    cell lives at the write and never ends, but the protect between the write and the drain
    loses the writable handle with no giving-back before the drain. -/
theorem temporal_drainTo_loses_refutable :
    ∃ x : Execution, ¬ ∀ i h e v w, x.event i = some (.drainDevTo h e v) →
      pendingDevWriteAt x.event e.loc w i h e → x.LiveAt w h.base h.gen ∧
      ¬ x.EndedBefore h.base h.gen i ∧
      ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
        (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g) := by
  refine ⟨dmaProtectToEx, fun hall => ?_⟩
  have hpend : pendingDevWriteAt dmaProtectToEx.event 0 1 3 ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } := by
    refine ⟨rfl, rfl, rfl, by omega, ?_, ?_⟩
    · intro k hk1 hk2
      have hk2' : k = 2 := by omega
      subst hk2'
      have he2 : dmaProtectToEx.event 2 = some (.protect 0 ⟨0, 0, true⟩ 0) := rfl
      refine ⟨?_, ?_, ?_⟩
      · intro hh; rw [he2] at hh; cases hh
      · intro hh; rw [he2] at hh; cases hh
      · intro d hh; rw [he2] at hh; cases hh
    · rfl
  obtain ⟨-, -, hnl⟩ := hall 3 ⟨0, 0, true⟩ _ 1 1 rfl hpend
  refine hnl ⟨2, Hb.po (show (1 : Nat) < 2 by omega), by omega,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, 0, true⟩, 0, rfl, rfl, rfl⟩)))), Or.inr ?_⟩
  intro g hg1 hg2 hg
  have hg2eq : g = 2 := by omega
  subst hg2eq
  have he2 : dmaProtectToEx.event 2 = some (.protect 0 ⟨0, 0, true⟩ 0) := rfl
  rcases hg with ⟨_, _, _, _, _, _, _, _, hev, -⟩ | ⟨_, _, _, _, _, _, _, _, _, hev, -⟩ |
    ⟨_, _, _, hev⟩ | ⟨_, _, hev⟩ | ⟨_, _shp, hev, -, -, hwf⟩ | ⟨_, _, _shp, hev, -, -⟩
  · rw [he2] at hev; cases hev
  · rw [he2] at hev; cases hev
  · rw [he2] at hev; cases hev
  · rw [he2] at hev; cases hev
  · cases hwf
  · rw [he2] at hev; cases hev

/-- Allocation, a queued device write, a landed drain of its word, and an erasure of its cell,
    with no program order and no hand-over. -/
def dmaDrainEraseToEx : Execution where
  size := 4
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0)
    | 1 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | 2 => some (.drainDevTo ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } 0)
    | 3 => some (.erase 0 ⟨0, 0, true⟩)
    | _ + 4 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem dmaDrainEraseToEx_cases {i : Nat} {e : Ev} (h : dmaDrainEraseToEx.event i = some e) :
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .devWrite ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }) ∨
    (i = 2 ∧ e = .drainDevTo ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } 0) ∨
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

/-- The only happens-before edge of `dmaDrainEraseToEx` is its device write synchronising
    with its landed drain. -/
theorem dmaDrainEraseToEx_hb {a b : Nat} (h : Hb dmaDrainEraseToEx a b) : a = 1 ∧ b = 2 := by
  induction h with
  | po hp => exact False.elim hp
  | sw hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | hh | ⟨_, _, _, _, _, hi, hj, _, _⟩ |
      ⟨_, _, _, hi, hj, _⟩ | ⟨_, ⟨_, _, _, _, _, hj, hi, _⟩ | ⟨_, _, _, _, _, hi, hj⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, hj⟩ | ⟨hh, ee, vv, _, hdrainEq, _⟩ |
      ⟨_, _, _, _, _, _, _, hj, _, _⟩ | hth
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    · exact False.elim hh
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
        cases he1 <;> cases he2 <;> omega
    ·       rcases dmaDrainEraseToEx_cases hp.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rcases dmaDrainEraseToEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        cases hp.1 <;> cases hj <;> omega
    ·       rename_i i1 left1 right1
            rcases dmaDrainEraseToEx_cases hdrainEq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hdrainEq <;>
            rcases dmaDrainEraseToEx_cases left1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases left1 <;> omega
    · rcases dmaDrainEraseToEx_cases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hj
    · refine (noThrough (fun k e hk => ?_) _ _ hth).elim
      rcases dmaDrainEraseToEx_cases hk with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
        (cases he1; rfl)
  | trans _ _ ih1 ih2 =>
    obtain ⟨rfl, rfl⟩ := ih1
    obtain ⟨h1, -⟩ := ih2
    cases h1

/-- `dmaDrainEraseToEx` with program order from the landed drain to the erasure. -/
def dmaDrainEraseToExHb : Execution :=
  { dmaDrainEraseToEx with po := fun i j => i = 2 ∧ j = 3 }

/-- The landed-drain conjunct of `ErasesOrdered` holds when the drain is ordered before the
    erasure of the drained cell. -/
theorem erasesOrdered_drainTo_pos_erfuellbar :
    ∃ x : Execution, (∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) →
      x.event j = some (.erase c h) → pendingDevWriteAt x.event e'.loc w i h' e' → x.StartedAt e'.ctx w →
      (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧
        e'.loc < h.base + size) → Hb x i j ∨ Hb x j i) ∧
      (∃ w h e, x.event w = some (.devWrite h e)) ∧
      ∃ i h e v, x.event i = some (.drainDevTo h e v) := by
  refine ⟨dmaDrainEraseToExHb, ?_, ⟨1, _, _, rfl⟩, ⟨2, _, _, _, rfl⟩⟩
  intro i j h' e' v w c h hi hj _ _ _
  rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact Or.inl (Hb.po ⟨rfl, rfl⟩)

/-- The landed-drain conjunct of `ErasesOrdered` can fail: a landed drain and the erasure of
    the drained cell unordered either way. -/
theorem erasesOrdered_drainTo_refutable :
    ∃ x : Execution, ¬ ∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) →
      x.event j = some (.erase c h) → pendingDevWriteAt x.event e'.loc w i h' e' → x.StartedAt e'.ctx w →
      (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧
        e'.loc < h.base + size) → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaDrainEraseToEx, fun h => ?_⟩
  have h2 := h 2 3 ⟨0, 0, true⟩ _ 0 1 0 ⟨0, 0, true⟩ rfl rfl
    ⟨rfl, rfl, rfl, by omega, fun k hk1 hk2 => absurd hk2 (by omega), rfl⟩ (Or.inl rfl)
    ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩,
      by show (0 : Nat) ≤ 0; omega, by show (0 : Nat) < 0 + 1; omega⟩
  rcases h2 with h2 | h2
  · obtain ⟨h1, -⟩ := dmaDrainEraseToEx_hb h2
    cases h1
  · obtain ⟨h1, -⟩ := dmaDrainEraseToEx_hb h2
    cases h1

end Gabbro.Core.Goal
