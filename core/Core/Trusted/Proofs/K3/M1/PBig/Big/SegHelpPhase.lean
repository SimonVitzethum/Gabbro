module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The conversion lemmas of the segment classification of `p_big` (assignment K3-W3):
  clause conversions along a program-counter step, the phase-bundle introduction, and
  the strictness transfer over a control update.
-/

/-- The ended clause converts along a program-counter step that does not reach or
    leave the stop address. -/
theorem ended_convert {s : State} {old new : Nat}
    (hs : (∀ c, c ≠ 0 → s.ended c = false) ∧ (old ≠ pBigBase + 109 → s.ended 0 = false) ∧
      (s.ended 0 = true → old = pBigBase + 109))
    (h112 : old ≠ pBigBase + 109) (h112' : new ≠ pBigBase + 109) :
    (∀ c, c ≠ 0 → s.ended c = false) ∧ (new ≠ pBigBase + 109 → s.ended 0 = false) ∧
      (s.ended 0 = true → new = pBigBase + 109) :=
  ⟨hs.1, fun _ => hs.2.1 h112, fun h => (h112 (hs.2.2 h)).elim⟩

/-- The domain clause converts along a program-counter step that crosses neither
    switch boundary. -/
theorem dom_convert {s : State} {old new : Nat}
    (hs : ∀ c, s.dom c = if c = 0 then (if old ≤ pBigBase + 103 then 0 else if old ≤ pBigBase + 104 then 1 else 0)
      else 0)
    (h106 : new ≤ pBigBase + 103 ↔ old ≤ pBigBase + 103) (h107 : new ≤ pBigBase + 104 ↔ old ≤ pBigBase + 104) :
    ∀ c, s.dom c = if c = 0 then (if new ≤ pBigBase + 103 then 0 else if new ≤ pBigBase + 104 then 1 else 0)
      else 0 := by
  intro c'
  rw [hs c']
  by_cases hc' : c' = 0
  · subst hc'
    simp only [↓reduceIte]
    by_cases h1 : new ≤ pBigBase + 103
    · have h2 : old ≤ pBigBase + 103 := h106.mp h1
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : new ≤ pBigBase + 104
      · have hold2 : ¬old ≤ pBigBase + 103 := fun h => h1 (h106.mpr h)
        have hold3 : old ≤ pBigBase + 104 := h107.mp h2
        simp only [h1, h2, hold2, hold3, ↓reduceIte]
      · have hold2 : ¬old ≤ pBigBase + 103 := fun h => h1 (h106.mpr h)
        have hold3 : ¬old ≤ pBigBase + 104 := fun h => h2 (h107.mpr h)
        simp only [h1, h2, hold2, hold3, ↓reduceIte]
  · simp only [hc', ↓reduceIte]


/-- The nonce strictness clause converts along a step that stays outside its window. -/
theorem noncesStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.noncesSeen, ∀ cell, s.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨ (x.1 = capOld ∧ (old = pBigBase + 9 ∨ old = pBigBase + 10)))
    (holdwin : ¬(old = pBigBase + 9 ∨ old = pBigBase + 10)) (hnewin : ¬(new = pBigBase + 9 ∨ new = pBigBase + 10)) :
    ∀ x ∈ s.noncesSeen, ∀ cell, s.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨ (x.1 = capNew ∧ (new = pBigBase + 9 ∨ new = pBigBase + 10)) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The keys-used strictness clause converts along a step outside its window. -/
theorem keysUsedStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.keysUsed, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = capOld ∧ (old = pBigBase + 9 ∨ old = pBigBase + 10 ∨ old = pBigBase + 94)))
    (holdwin : ¬(old = pBigBase + 9 ∨ old = pBigBase + 10 ∨ old = pBigBase + 94))
    (hnewin : ¬(new = pBigBase + 9 ∨ new = pBigBase + 10 ∨ new = pBigBase + 94)) :
    ∀ x ∈ s.keysUsed, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = capNew ∧ (new = pBigBase + 9 ∨ new = pBigBase + 10 ∨ new = pBigBase + 94)) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The keys-once strictness clause converts along a step outside its window. -/
theorem keysOnceStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.keysOnce, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨ (x = capOld ∧ old = pBigBase + 94))
    (holdwin : ¬old = pBigBase + 94) (hnewin : ¬new = pBigBase + 94) :
    ∀ x ∈ s.keysOnce, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨ (x = capNew ∧ new = pBigBase + 94) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The ticket and lock clauses convert along a step that crosses no lock boundary. -/
theorem ticket_convert {s : State} {old new : Nat}
    (hold : ((old ≤ pBigBase + 95 → s.ticket 0 0 = none) ∧
      (old ≤ pBigBase + 95 → s.nextTicket 0 = s.serving 0) ∧
      ((old = pBigBase + 96 ∨ old = pBigBase + 97) →
        ((old = pBigBase + 96 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = none) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = none))) ∨
        (old = pBigBase + 97 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = some (0, 0)) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = some (0, 0)))))) ∧
      (pBigBase + 98 ≤ old → s.ticket 0 0 = none) ∧
      (old = pBigBase + 98 → s.locks 0 = some (0, 0)) ∧
      (old ≠ pBigBase + 98 ∧ old ≠ pBigBase + 97 → s.locks 0 = none)))
    (h98 : new ≤ pBigBase + 95 ↔ old ≤ pBigBase + 95) (h99c : (new = pBigBase + 96 ∨
    new = pBigBase + 97) ↔ (old = pBigBase + 96 ∨ old = pBigBase + 97))
    (h99 : new = pBigBase + 96 ↔ old = pBigBase + 96) (h100 : new = pBigBase + 97 ↔ old = pBigBase + 97)
    (h101 : pBigBase + 98 ≤ new ↔ pBigBase + 98 ≤ old) (h101' : new = pBigBase + 98 ↔ old = pBigBase + 98) :
    ((new ≤ pBigBase + 95 → s.ticket 0 0 = none) ∧
      (new ≤ pBigBase + 95 → s.nextTicket 0 = s.serving 0) ∧
      ((new = pBigBase + 96 ∨ new = pBigBase + 97) →
        ((new = pBigBase + 96 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = none) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = none))) ∨
        (new = pBigBase + 97 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = some (0, 0)) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = some (0, 0)))))) ∧
      (pBigBase + 98 ≤ new → s.ticket 0 0 = none) ∧
      (new = pBigBase + 98 → s.locks 0 = some (0, 0)) ∧
      (new ≠ pBigBase + 98 ∧ new ≠ pBigBase + 97 → s.locks 0 = none)) :=
  ⟨fun h => hold.1 (h98.mp h), fun h => hold.2.1 (h98.mp h),
    fun h => (hold.2.2.1 (h99c.mp h)).elim
      (fun hh => Or.inl ⟨h99.mpr hh.1, hh.2⟩) (fun hh => Or.inr ⟨h100.mpr hh.1, hh.2⟩),
    fun h => hold.2.2.2.1 (h101.mp h), fun h => hold.2.2.2.2.1 (h101'.mp h),
    fun h => hold.2.2.2.2.2 ⟨fun ho => h.1 (h101'.mpr ho), fun ho => h.2 (h100.mpr ho)⟩⟩

/-- A numeral below `512` is itself modulo `2 ^ 64`. -/
theorem mod_two_pow64_of_lt512 {n : Nat} (h : n < 512) : n % 2 ^ 64 = n := by
  have h512 : (512 : Nat) < 2 ^ 64 := by
    have h1 : (512 : Nat) < 1024 := by
      show (512 : Nat) < 512 + 512
      exact Nat.lt_add_of_pos_right (Nat.succ_pos 511)
    have h2 : (1024 : Nat) ≤ 2 ^ 64 := by
      show (2 : Nat) ^ 10 ≤ 2 ^ 64
      exact Nat.pow_le_pow_right (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    exact Nat.lt_of_lt_of_le h1 h2
  exact Nat.mod_eq_of_lt (h.trans h512)


/-- The numeral `512` modulo `2 ^ 64`. -/
theorem mod_two_pow64_512 : (512 : Nat) % 2 ^ 64 = 512 := by
  apply Nat.mod_eq_of_lt
  have h1 : (512 : Nat) < 1024 := by
    show (512 : Nat) < 512 + 512
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 511)
  have h2 : (1024 : Nat) ≤ 2 ^ 64 := by
    show (2 : Nat) ^ 10 ≤ 2 ^ 64
    exact Nat.pow_le_pow_right (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  exact Nat.lt_of_lt_of_le h1 h2

/-- Assemble the phase bundle at a state from its components at a named program counter
    `q`: every component is stated with `q` in place of `(v.ctl 0).pc`, so a segment step
    discharges each component once, by transfer from the old invariant, by vacuity at the
    concrete `q`, or by the fact the step establishes. -/
theorem pBigPhase_intro {v : CSys} {q : Nat} (hpc : (v.ctl 0).pc = q)
    (hended : (∀ c, c ≠ 0 → v.ref.ended c = false) ∧ (q ≠ pBigBase + 109 → v.ref.ended 0 = false) ∧
      (v.ref.ended 0 = true → q = pBigBase + 109))
    (hpcRange : pBigBase ≤ q ∧ q ≤ pBigBase + 109 ∧ ∀ c, c ≠ 0 → (v.ctl c).pc = pBigBase)
    (hdom : ∀ c, v.ref.dom c =
      if c = 0 then (if q ≤ pBigBase + 103 then 0 else if q ≤ pBigBase + 104 then 1 else 0) else 0)
    (hreg0 : ((q ≤ pBigBase + 4 ∨ q = pBigBase + 17 ∨ q = pBigBase + 18) → (v.ctl 0).reg 0 = 0) ∧
      (((pBigBase + 5 ≤ q ∧ q ≤ pBigBase + 16) ∨ (pBigBase + 19 ≤ q ∧ q ≤ pBigBase + 103)) → (v.ctl 0).reg 0 = 512) ∧
      (pBigBase + 104 ≤ q → (v.ctl 0).reg 0 = 0))
    (hregVals : ((pBigBase + 21 ≤ q ∧ q ≤ pBigBase + 24) ∨ (pBigBase + 28 ≤ q ∧ q ≤ pBigBase + 31) ∨
    (pBigBase + 38 ≤ q ∧ q ≤ pBigBase + 40) ∨
        (pBigBase + 44 ≤ q ∧ q ≤ pBigBase + 47) ∨ (pBigBase + 51 ≤ q ∧ q ≤ pBigBase + 54) ∨
        (pBigBase + 58 ≤ q ∧ q ≤ pBigBase + 60) ∨
        (pBigBase + 64 ≤ q ∧ q ≤ pBigBase + 66) ∨ (pBigBase + 80 ≤ q ∧ q ≤ pBigBase + 85) ∨
        (pBigBase + 93 ≤ q ∧ q ≤ pBigBase + 94) →
        (v.ctl 0).reg 2 = 7) ∧
      (((pBigBase + 22 ≤ q ∧ q ≤ pBigBase + 23) ∨ (pBigBase + 29 ≤ q ∧ q ≤ pBigBase + 30) ∨ q = pBigBase + 39 ∨
      (pBigBase + 45 ≤ q ∧ q ≤ pBigBase + 46) ∨
        (pBigBase + 52 ≤ q ∧ q ≤ pBigBase + 53) ∨ q = pBigBase + 59 ∨ q = pBigBase + 65 ∨
        (pBigBase + 81 ≤ q ∧ q ≤ pBigBase + 83)) →
        (v.ctl 0).reg 3 = 0) ∧
      ((q = pBigBase + 68 ∨ q = pBigBase + 69 ∨ q = pBigBase + 70 ∨ q = pBigBase + 72 ∨ q = pBigBase + 73 ∨
        q = pBigBase + 74) → (v.ctl 0).reg 3 = 1))
    (hreg5 : (q = pBigBase + 1 ∨ q = pBigBase + 102) → (v.ctl 0).reg 5 = 1)
    (hcapLive : ((q = pBigBase + 15 ∨ (pBigBase + 20 ≤ q ∧ q ≤ pBigBase + 24) ∨
    (pBigBase + 27 ≤ q ∧ q ≤ pBigBase + 31) ∨ q = pBigBase + 34 ∨
        (pBigBase + 37 ≤ q ∧ q ≤ pBigBase + 40) ∨ (pBigBase + 43 ≤ q ∧ q ≤ pBigBase + 47) ∨
        (pBigBase + 50 ≤ q ∧ q ≤ pBigBase + 54) ∨
        (pBigBase + 57 ≤ q ∧ q ≤ pBigBase + 60) ∨ (pBigBase + 63 ≤ q ∧ q ≤ pBigBase + 66) ∨
        (pBigBase + 69 ≤ q ∧ q ≤ pBigBase + 70) ∨
        (pBigBase + 73 ≤ q ∧ q ≤ pBigBase + 75) ∨
        (pBigBase + 78 ≤ q ∧ q ≤ pBigBase + 84)) → CapLive v.ref ((v.ctl 0).cap 1) .data 0) ∧
      (((pBigBase + 6 ≤ q ∧ q ≤ pBigBase + 10) ∨
      (pBigBase + 92 ≤ q ∧ q ≤ pBigBase + 94)) → CapLive v.ref ((v.ctl 0).cap 1) .key 3) ∧
      (pBigBase + 79 ≤ q ∧ q ≤ pBigBase + 85 → CapLive v.ref ((v.ctl 0).cap 4) .data 0) ∧
      (pBigBase + 7 ≤ q ∧ q ≤ pBigBase + 11 → CapLive v.ref ((v.ctl 0).cap 2) .nonce 0) ∧
      (pBigBase + 8 ≤ q ∧ q ≤ pBigBase + 12 → CapLive v.ref ((v.ctl 0).cap 3) .data 0))
    (hcapDist : (pBigBase + 7 ≤ q ∧ q ≤ pBigBase + 10 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 2).loc) ∧
      (pBigBase + 8 ≤ q ∧ q ≤ pBigBase + 10 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 3).loc) ∧
      (pBigBase + 8 ≤ q ∧ q ≤ pBigBase + 11 → ((v.ctl 0).cap 2).loc ≠ ((v.ctl 0).cap 3).loc) ∧
      (pBigBase + 79 ≤ q ∧ q ≤ pBigBase + 84 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 4).loc))
    (hcontent : ((pBigBase + 82 ≤ q ∧ q ≤ pBigBase + 83) → v.ref.word ((v.ctl 0).cap 1).loc = 7 ∧
        (q = pBigBase + 83 → v.ref.word ((v.ctl 0).cap 4).loc = 7)) ∧
      ((q = pBigBase + 7 ∨ q = pBigBase + 8) → v.ref.word ((v.ctl 0).cap 2).loc = 0))
    (hmarked : pBigBase + 100 ≤ q → 0 ∈ v.ref.marked)
    (hasked : q ≤ pBigBase + 105 → v.ref.askedBy.count (0, 0) = 0)
    (hrel6 : pBigBase + 84 ≤ q ∧ q ≤ pBigBase + 86 → (v.ctl 0).rel 6 = true ∧ (v.ctl 0).reg 6 < 2 ^ 64)
    (hnonces : ∀ x ∈ v.ref.noncesSeen, ∀ cell, v.ref.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x.1 = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧ (q = pBigBase + 9 ∨ q = pBigBase + 10)))
    (hkeysU : ∀ x ∈ v.ref.keysUsed, ∀ cell, v.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧
          (q = pBigBase + 9 ∨ q = pBigBase + 10 ∨ q = pBigBase + 94)))
    (hkeysO : ∀ x ∈ v.ref.keysOnce, ∀ cell, v.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧ q = pBigBase + 94))
    (hticket : ((q ≤ pBigBase + 95 → v.ref.ticket 0 0 = none) ∧
      (q ≤ pBigBase + 95 → v.ref.nextTicket 0 = v.ref.serving 0) ∧
      ((q = pBigBase + 96 ∨ q = pBigBase + 97) →
        ((q = pBigBase + 96 ∧
          ((v.ref.ticket 0 0 = none ∧ v.ref.nextTicket 0 = v.ref.serving 0 ∧
            v.ref.locks 0 = none) ∨
          (v.ref.ticket 0 0 = some (v.ref.serving 0) ∧
            v.ref.nextTicket 0 = v.ref.serving 0 + 1 ∧ v.ref.locks 0 = none))) ∨
        (q = pBigBase + 97 ∧
          ((v.ref.ticket 0 0 = none ∧ v.ref.nextTicket 0 = v.ref.serving 0 ∧
            v.ref.locks 0 = some (0, 0)) ∨
          (v.ref.ticket 0 0 = some (v.ref.serving 0) ∧
            v.ref.nextTicket 0 = v.ref.serving 0 + 1 ∧ v.ref.locks 0 = some (0, 0)))))) ∧
      (pBigBase + 98 ≤ q → v.ref.ticket 0 0 = none) ∧
      (q = pBigBase + 98 → v.ref.locks 0 = some (0, 0)) ∧
      (q ≠ pBigBase + 98 ∧ q ≠ pBigBase + 97 → v.ref.locks 0 = none))) :
    PBigPhase v := by
  unfold PBigPhase
  rw [hpc]
  exact ⟨hended, hpcRange, hdom, hreg0.1, hreg0.2.1, hreg0.2.2,
    ⟨hregVals.1, hregVals.2.1, hregVals.2.2⟩, hreg5, hcapLive.1, hcapLive.2.1,
    hcapLive.2.2.1, hcapLive.2.2.2.1, hcapLive.2.2.2.2, hcapDist, hcontent, hmarked,
    hasked, hrel6, hnonces, hkeysU, hkeysO, hticket⟩

/-- A strictness clause transfers across a cell update at `base` when the old window is
    vacuous: at the base the generation grows by one, elsewhere the cell is unchanged. -/
theorem strict_upd_transfer {α : Type} {cellsOld cellsNew : Nat → Option Cell} {base : Nat}
    {newcell : Cell} {l : List α} {loc gen : α → Nat} {pold pnew : α → Prop}
    (hcells : ∀ b, cellsNew b = upd cellsOld base (some newcell) b)
    (hweak : ∀ x ∈ l, ∃ cell, cellsOld (loc x) = some cell ∧ gen x ≤ cell.gen)
    (hold : ∀ x ∈ l, ∀ cell, cellsOld (loc x) = some cell →
      gen x < cell.gen ∨ cell.state ≠ .live ∨ pold x)
    (hpold : ∀ x ∈ l, ¬ pold x)
    (hgen : ∀ cell0, cellsOld base = some cell0 → newcell.gen = cell0.gen + 1)
    {x : α} (hx : x ∈ l) {cell : Cell}
    (hcell : cellsNew (loc x) = some cell) :
    gen x < cell.gen ∨ cell.state ≠ .live ∨ pnew x := by
  rw [hcells] at hcell
  by_cases h1 : loc x = base
  · rw [h1, updAtSelf] at hcell
    simp only [Option.some.injEq] at hcell
    subst hcell
    obtain ⟨c0, hc0, hle⟩ := hweak x hx
    rw [h1] at hc0
    have hg := hgen c0 hc0
    exact Or.inl (by omega)
  · rw [updAtOther _ _ h1] at hcell
    rcases hold x hx cell hcell with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (hpold x hx h).elim

end Gabbro.Core.Goal.M1
