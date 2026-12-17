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
    (hs : (∀ c, c ≠ 0 → s.ended c = false) ∧ (old ≠ pBigBase + 147 → s.ended 0 = false) ∧
      (s.ended 0 = true → old = pBigBase + 147))
    (h112 : old ≠ pBigBase + 147) (h112' : new ≠ pBigBase + 147) :
    (∀ c, c ≠ 0 → s.ended c = false) ∧ (new ≠ pBigBase + 147 → s.ended 0 = false) ∧
      (s.ended 0 = true → new = pBigBase + 147) :=
  ⟨hs.1, fun _ => hs.2.1 h112, fun h => (h112 (hs.2.2 h)).elim⟩

/-- The domain clause converts along a program-counter step that crosses neither
    switch boundary. -/
theorem dom_convert {s : State} {old new : Nat}
    (hs : ∀ c, s.dom c = if c = 0 then (if old ≤ pBigBase + 141 then 0 else if old ≤ pBigBase + 142 then 1 else 0)
      else 0)
    (h106 : new ≤ pBigBase + 141 ↔ old ≤ pBigBase + 141) (h107 : new ≤ pBigBase + 142 ↔ old ≤ pBigBase + 142) :
    ∀ c, s.dom c = if c = 0 then (if new ≤ pBigBase + 141 then 0 else if new ≤ pBigBase + 142 then 1 else 0)
      else 0 := by
  intro c'
  rw [hs c']
  by_cases hc' : c' = 0
  · subst hc'
    simp only [↓reduceIte]
    by_cases h1 : new ≤ pBigBase + 141
    · have h2 : old ≤ pBigBase + 141 := h106.mp h1
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : new ≤ pBigBase + 142
      · have hold2 : ¬old ≤ pBigBase + 141 := fun h => h1 (h106.mpr h)
        have hold3 : old ≤ pBigBase + 142 := h107.mp h2
        simp only [h1, h2, hold2, hold3, ↓reduceIte]
      · have hold2 : ¬old ≤ pBigBase + 141 := fun h => h1 (h106.mpr h)
        have hold3 : ¬old ≤ pBigBase + 142 := fun h => h2 (h107.mpr h)
        simp only [h1, h2, hold2, hold3, ↓reduceIte]
  · simp only [hc', ↓reduceIte]


/-- The nonce strictness clause converts along a step that stays outside its window. -/
theorem noncesStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.noncesSeen, ∀ cell, s.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨ (x.1 = capOld ∧ (old = pBigBase + 15 ∨ old = pBigBase + 16)))
    (holdwin : ¬(old = pBigBase + 15 ∨ old = pBigBase + 16)) (hnewin : ¬(new = pBigBase + 15 ∨ new = pBigBase + 16)) :
    ∀ x ∈ s.noncesSeen, ∀ cell, s.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨ (x.1 = capNew ∧ (new = pBigBase + 15 ∨ new = pBigBase + 16)) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The keys-used strictness clause converts along a step outside its window. -/
theorem keysUsedStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.keysUsed, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = capOld ∧ (old = pBigBase + 15 ∨ old = pBigBase + 16 ∨ old = pBigBase + 133)))
    (holdwin : ¬(old = pBigBase + 15 ∨ old = pBigBase + 16 ∨ old = pBigBase + 133))
    (hnewin : ¬(new = pBigBase + 15 ∨ new = pBigBase + 16 ∨ new = pBigBase + 133)) :
    ∀ x ∈ s.keysUsed, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = capNew ∧ (new = pBigBase + 15 ∨ new = pBigBase + 16 ∨ new = pBigBase + 133)) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The keys-once strictness clause converts along a step outside its window. -/
theorem keysOnceStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.keysOnce, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨ (x = capOld ∧ old = pBigBase + 133))
    (holdwin : ¬old = pBigBase + 133) (hnewin : ¬new = pBigBase + 133) :
    ∀ x ∈ s.keysOnce, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨ (x = capNew ∧ new = pBigBase + 133) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The ticket and lock clauses convert along a step that crosses no lock boundary. -/
theorem ticket_convert {s : State} {old new : Nat}
    (hold : ((old ≤ pBigBase + 134 → s.ticket 0 0 = none) ∧
      (old ≤ pBigBase + 134 → s.nextTicket 0 = s.serving 0) ∧
      ((old = pBigBase + 135 ∨ old = pBigBase + 136) →
        ((old = pBigBase + 135 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = none) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = none))) ∨
        (old = pBigBase + 136 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = some (0, 0)) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = some (0, 0)))))) ∧
      (pBigBase + 136 ≤ old → s.ticket 0 0 = none) ∧
      (old = pBigBase + 136 → s.locks 0 = some (0, 0)) ∧
      (old ≠ pBigBase + 136 ∧ old ≠ pBigBase + 135 → s.locks 0 = none)))
    (h98 : new ≤ pBigBase + 134 ↔ old ≤ pBigBase + 134) (h99c : (new = pBigBase + 135 ∨
    new = pBigBase + 136) ↔ (old = pBigBase + 135 ∨ old = pBigBase + 136))
    (h99 : new = pBigBase + 135 ↔ old = pBigBase + 135) (h100 : new = pBigBase + 136 ↔ old = pBigBase + 136)
    (h101 : pBigBase + 136 ≤ new ↔ pBigBase + 136 ≤ old) (h101' : new = pBigBase + 136 ↔ old = pBigBase + 136) :
    ((new ≤ pBigBase + 134 → s.ticket 0 0 = none) ∧
      (new ≤ pBigBase + 134 → s.nextTicket 0 = s.serving 0) ∧
      ((new = pBigBase + 135 ∨ new = pBigBase + 136) →
        ((new = pBigBase + 135 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = none) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = none))) ∨
        (new = pBigBase + 136 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = some (0, 0)) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = some (0, 0)))))) ∧
      (pBigBase + 136 ≤ new → s.ticket 0 0 = none) ∧
      (new = pBigBase + 136 → s.locks 0 = some (0, 0)) ∧
      (new ≠ pBigBase + 136 ∧ new ≠ pBigBase + 135 → s.locks 0 = none)) :=
  ⟨fun h => hold.1 (h98.mp h), fun h => hold.2.1 (h98.mp h),
    fun h => (hold.2.2.1 (h99c.mp h)).elim
      (fun hh => Or.inl ⟨h99.mpr hh.1, hh.2⟩) (fun hh => Or.inr ⟨h100.mpr hh.1, hh.2⟩),
    fun h => hold.2.2.2.1 (h101.mp h), fun h => hold.2.2.2.2.1 (h101'.mp h),
    fun h => hold.2.2.2.2.2 ⟨fun ho => h.1 (h101'.mpr ho), fun ho => h.2 (h99.mpr ho)⟩⟩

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
    (hended : (∀ c, c ≠ 0 → v.ref.ended c = false) ∧ (q ≠ pBigBase + 147 → v.ref.ended 0 = false) ∧
      (v.ref.ended 0 = true → q = pBigBase + 147))
    (hpcRange : pBigBase ≤ q ∧ q ≤ pBigBase + 147 ∧ ∀ c, c ≠ 0 → (v.ctl c).pc = pBigBase)
    (hdom : ∀ c, v.ref.dom c =
      if c = 0 then (if q ≤ pBigBase + 141 then 0 else if q ≤ pBigBase + 142 then 1 else 0) else 0)
    (hreg0 : ((q ≤ pBigBase + 4 ∨ q = pBigBase + 28 ∨ q = pBigBase + 29) → (v.ctl 0).reg 0 = 0) ∧
      (((pBigBase + 5 ≤ q ∧ q ≤ pBigBase + 27) ∨ (pBigBase + 30 ≤ q ∧ q ≤ pBigBase + 141)) → (v.ctl 0).reg 0 = 512) ∧
      (pBigBase + 142 ≤ q → (v.ctl 0).reg 0 = 0))
    (hregVals : ((pBigBase + 34 ≤ q ∧ q ≤ pBigBase + 37) ∨ (pBigBase + 43 ≤ q ∧ q ≤ pBigBase + 46) ∨
    (pBigBase + 57 ≤ q ∧ q ≤ pBigBase + 59) ∨
        (pBigBase + 65 ≤ q ∧ q ≤ pBigBase + 68) ∨ (pBigBase + 74 ≤ q ∧ q ≤ pBigBase + 77) ∨
        (pBigBase + 83 ≤ q ∧ q ≤ pBigBase + 85) ∨
        (pBigBase + 91 ≤ q ∧ q ≤ pBigBase + 93) ∨ (pBigBase + 115 ≤ q ∧ q ≤ pBigBase + 120) ∨
        (pBigBase + 132 ≤ q ∧ q ≤ pBigBase + 133) →
        (v.ctl 0).reg 2 = 7) ∧
      (((pBigBase + 35 ≤ q ∧ q ≤ pBigBase + 36) ∨ (pBigBase + 44 ≤ q ∧ q ≤ pBigBase + 45) ∨ q = pBigBase + 58 ∨
      (pBigBase + 66 ≤ q ∧ q ≤ pBigBase + 67) ∨
        (pBigBase + 75 ≤ q ∧ q ≤ pBigBase + 76) ∨ q = pBigBase + 84 ∨ q = pBigBase + 92 ∨
        (pBigBase + 116 ≤ q ∧ q ≤ pBigBase + 118)) →
        (v.ctl 0).reg 3 = 0) ∧
      ((q = pBigBase + 95 ∨ q = pBigBase + 96 ∨ q = pBigBase + 97 ∨ q = pBigBase + 98 ∨ q = pBigBase + 99 ∨
        q = pBigBase + 101 ∨ q = pBigBase + 102 ∨ q = pBigBase + 103 ∨ q = pBigBase + 104 ∨
        q = pBigBase + 105) → (v.ctl 0).reg 3 = 1))
    (hreg5 : (q = pBigBase + 1 ∨ q = pBigBase + 140) → (v.ctl 0).reg 5 = 1)
    (hcapLive : ((q = pBigBase + 26 ∨ (pBigBase + 33 ≤ q ∧ q ≤ pBigBase + 37) ∨
    (pBigBase + 42 ≤ q ∧ q ≤ pBigBase + 46) ∨ q = pBigBase + 51 ∨
        (pBigBase + 56 ≤ q ∧ q ≤ pBigBase + 59) ∨ (pBigBase + 64 ≤ q ∧ q ≤ pBigBase + 68) ∨
        (pBigBase + 73 ≤ q ∧ q ≤ pBigBase + 77) ∨
        (pBigBase + 82 ≤ q ∧ q ≤ pBigBase + 85) ∨ (pBigBase + 90 ≤ q ∧ q ≤ pBigBase + 93) ∨
        (pBigBase + 98 ≤ q ∧ q ≤ pBigBase + 99) ∨
        (pBigBase + 104 ≤ q ∧ q ≤ pBigBase + 106) ∨
        (pBigBase + 111 ≤ q ∧ q ≤ pBigBase + 119) ∨ q = pBigBase + 122) → CapLive v.ref ((v.ctl 0).cap 1) .data 0) ∧
      (((pBigBase + 8 ≤ q ∧ q ≤ pBigBase + 16) ∨ q = pBigBase + 20 ∨ q = pBigBase + 21 ∨
      (pBigBase + 131 ≤ q ∧ q ≤ pBigBase + 133)) → CapLive v.ref ((v.ctl 0).cap 1) .key 3) ∧
      (pBigBase + 114 ≤ q ∧ q ≤ pBigBase + 120 → CapLive v.ref ((v.ctl 0).cap 4) .data 0) ∧
      ((pBigBase + 11 ≤ q ∧ q ≤ pBigBase + 17) ∨ q = pBigBase + 20 → CapLive v.ref ((v.ctl 0).cap 2) .nonce 0) ∧
      (pBigBase + 14 ≤ q ∧ q ≤ pBigBase + 18 → CapLive v.ref ((v.ctl 0).cap 3) .data 0))
    (hcapDist : (pBigBase + 11 ≤ q ∧ q ≤ pBigBase + 16 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 2).loc) ∧
      (pBigBase + 14 ≤ q ∧ q ≤ pBigBase + 16 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 3).loc) ∧
      (pBigBase + 14 ≤ q ∧ q ≤ pBigBase + 17 → ((v.ctl 0).cap 2).loc ≠ ((v.ctl 0).cap 3).loc) ∧
      (pBigBase + 114 ≤ q ∧ q ≤ pBigBase + 119 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 4).loc))
    (hcontent : ((pBigBase + 117 ≤ q ∧ q ≤ pBigBase + 118) → v.ref.word ((v.ctl 0).cap 1).loc = 7 ∧
        (q = pBigBase + 118 → v.ref.word ((v.ctl 0).cap 4).loc = 7)) ∧
      ((q = pBigBase + 8 ∨ q = pBigBase + 9 ∨ q = pBigBase + 10 ∨ q = pBigBase + 11 ∨ q = pBigBase + 12 ∨ q = pBigBase + 13 ∨ q = pBigBase + 14) → v.ref.word ((v.ctl 0).cap 2).loc = 0))
    (hmarked : pBigBase + 138 ≤ q → 0 ∈ v.ref.marked)
    (hasked : q ≤ pBigBase + 143 → v.ref.askedBy.count (0, 0) = 0)
    (hrel6 : pBigBase + 119 ≤ q ∧ q ≤ pBigBase + 121 → (v.ctl 0).rel 6 = true ∧ (v.ctl 0).reg 6 < 2 ^ 64)
    (hnonces : ∀ x ∈ v.ref.noncesSeen, ∀ cell, v.ref.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x.1 = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧ (q = pBigBase + 15 ∨ q = pBigBase + 16)))
    (hkeysU : ∀ x ∈ v.ref.keysUsed, ∀ cell, v.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧
          (q = pBigBase + 15 ∨ q = pBigBase + 16 ∨ q = pBigBase + 133)))
    (hkeysO : ∀ x ∈ v.ref.keysOnce, ∀ cell, v.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧ q = pBigBase + 133))
    (hticket : ((q ≤ pBigBase + 134 → v.ref.ticket 0 0 = none) ∧
      (q ≤ pBigBase + 134 → v.ref.nextTicket 0 = v.ref.serving 0) ∧
      ((q = pBigBase + 135 ∨ q = pBigBase + 136) →
        ((q = pBigBase + 135 ∧
          ((v.ref.ticket 0 0 = none ∧ v.ref.nextTicket 0 = v.ref.serving 0 ∧
            v.ref.locks 0 = none) ∨
          (v.ref.ticket 0 0 = some (v.ref.serving 0) ∧
            v.ref.nextTicket 0 = v.ref.serving 0 + 1 ∧ v.ref.locks 0 = none))) ∨
        (q = pBigBase + 136 ∧
          ((v.ref.ticket 0 0 = none ∧ v.ref.nextTicket 0 = v.ref.serving 0 ∧
            v.ref.locks 0 = some (0, 0)) ∨
          (v.ref.ticket 0 0 = some (v.ref.serving 0) ∧
            v.ref.nextTicket 0 = v.ref.serving 0 + 1 ∧ v.ref.locks 0 = some (0, 0)))))) ∧
      (pBigBase + 136 ≤ q → v.ref.ticket 0 0 = none) ∧
      (q = pBigBase + 136 → v.ref.locks 0 = some (0, 0)) ∧
      (q ≠ pBigBase + 136 ∧ q ≠ pBigBase + 135 → v.ref.locks 0 = none)))
    (hfail : PBigFailAt q v := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
        first | exact absurd h.1 (by omega) | exact absurd h (by omega)) :
    PBigPhase v := by
  unfold PBigPhase
  rw [hpc]
  exact ⟨hended, hpcRange, hdom, hreg0.1, hreg0.2.1, hreg0.2.2,
    ⟨hregVals.1, hregVals.2.1, hregVals.2.2⟩, hreg5, hcapLive.1, hcapLive.2.1,
    hcapLive.2.2.1, hcapLive.2.2.2.1, hcapLive.2.2.2.2, hcapDist, hcontent, hmarked,
    hasked, hrel6, hnonces, hkeysU, hkeysO, hticket, hfail⟩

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
