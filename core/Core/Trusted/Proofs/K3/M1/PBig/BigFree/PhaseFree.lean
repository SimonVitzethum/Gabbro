module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.InvFree

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- The program-counter-indexed half of `PBigInvFree` at a state. -/
def PBigPhaseFree (u : CSys) : Prop :=
  ((∀ c, c ≠ 0 → u.ref.ended c = false) ∧
    ((u.ctl 0).pc ≠ pBigBase + 147 → u.ref.ended 0 = false) ∧ (u.ref.ended 0 = true → (u.ctl 0).pc = pBigBase + 147)) ∧
  (pBigBase ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 147 ∧ ∀ c, c ≠ 0 → (u.ctl c).pc = pBigBase) ∧
  (∀ c, u.ref.dom c =
    if c = 0 then (if (u.ctl 0).pc ≤ pBigBase + 141 then 0 else if (u.ctl 0).pc ≤ pBigBase + 142 then 1 else 0)
    else 0) ∧
  (((u.ctl 0).pc = pBigBase + 28 ∨ (u.ctl 0).pc = pBigBase + 29) → (u.ctl 0).reg 0 = 0) ∧
  (((pBigBase + 5 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 27) ∨
  (pBigBase + 30 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 141)) →
    (u.ctl 0).reg 0 = 512) ∧
  (pBigBase + 142 ≤ (u.ctl 0).pc → (u.ctl 0).reg 0 = 0) ∧
  (((pBigBase + 34 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 37) ∨
  (pBigBase + 43 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 133) → (u.ctl 0).reg 2 = 7) ∧
    (((pBigBase + 35 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 36) ∨
    (pBigBase + 44 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 45) ∨
      (u.ctl 0).pc = pBigBase + 58 ∨ (pBigBase + 66 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 76) ∨ (u.ctl 0).pc = pBigBase + 84 ∨
      (u.ctl 0).pc = pBigBase + 92 ∨
      (pBigBase + 116 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 118)) → (u.ctl 0).reg 3 = 0) ∧
    ((u.ctl 0).pc = pBigBase + 95 ∨ (u.ctl 0).pc = pBigBase + 96 ∨ (u.ctl 0).pc = pBigBase + 97 ∨
      (u.ctl 0).pc = pBigBase + 98 ∨ (u.ctl 0).pc = pBigBase + 99 ∨
      (u.ctl 0).pc = pBigBase + 101 ∨ (u.ctl 0).pc = pBigBase + 102 ∨ (u.ctl 0).pc = pBigBase + 103 ∨
      (u.ctl 0).pc = pBigBase + 104 ∨ (u.ctl 0).pc = pBigBase + 105 →
      (u.ctl 0).reg 3 = 1)) ∧
  ((u.ctl 0).pc = pBigBase + 1 ∨ (u.ctl 0).pc = pBigBase + 140 → (u.ctl 0).reg 5 = 1) ∧
  ((u.ctl 0).pc = pBigBase + 26 ∨ (pBigBase + 33 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 37) ∨
      (pBigBase + 42 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 46) ∨ (u.ctl 0).pc = pBigBase + 51 ∨
      (pBigBase + 56 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 59) ∨
      (pBigBase + 64 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 68) ∨
      (pBigBase + 73 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 77) ∨
      (pBigBase + 82 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 85) ∨
      (pBigBase + 90 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 93) ∨
      (pBigBase + 98 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 99) ∨
      (pBigBase + 104 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 106) ∨
      (pBigBase + 111 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 119) ∨
      (u.ctl 0).pc = pBigBase + 122 → CapLive u.ref ((u.ctl 0).cap 1) .data 0) ∧
  ((pBigBase + 8 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 16) ∨
  (u.ctl 0).pc = pBigBase + 20 ∨ (u.ctl 0).pc = pBigBase + 21 ∨
  (pBigBase + 131 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 133) →
    CapLive u.ref ((u.ctl 0).cap 1) .key 3) ∧
  (pBigBase + 114 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 120 → CapLive u.ref ((u.ctl 0).cap 4) .data 0) ∧
  ((pBigBase + 11 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 17) ∨
  (u.ctl 0).pc = pBigBase + 20 → CapLive u.ref ((u.ctl 0).cap 2) .nonce 0) ∧
  (pBigBase + 14 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 18 → CapLive u.ref ((u.ctl 0).cap 3) .data 0) ∧
  ((pBigBase + 11 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 16 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 2).loc) ∧
    (pBigBase + 14 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 16 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    (pBigBase + 14 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 17 →
      ((u.ctl 0).cap 2).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    ((pBigBase + 112 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 119) ∧
      ((u.ctl 0).cap 4) ≠ noCap →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 4).loc)) ∧
  (((pBigBase + 117 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 118) →
      u.ref.word ((u.ctl 0).cap 1).loc = 7 ∧
        ((u.ctl 0).pc = pBigBase + 118 → u.ref.word ((u.ctl 0).cap 4).loc = 7)) ∧
    (((pBigBase + 9 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 14) ∧
      (u.ctl 0).reg 8 = 1) → u.ref.word ((u.ctl 0).cap 2).loc = 0)) ∧
  (pBigBase + 138 ≤ (u.ctl 0).pc → 0 ∈ u.ref.marked) ∧
  ((u.ctl 0).pc ≤ pBigBase + 143 → u.ref.askedBy.count (0, 0) = 0) ∧
  (pBigBase + 119 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 121 → (u.ctl 0).rel 6 = true ∧ (u.ctl 0).reg 6 < 2 ^ 64) ∧
  (∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
    x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = pBigBase + 15 ∨ (u.ctl 0).pc = pBigBase + 16))) ∧
  (∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = pBigBase + 15 ∨ (u.ctl 0).pc = pBigBase + 16 ∨ (u.ctl 0).pc = pBigBase + 133))) ∧
  (∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (u.ctl 0).pc = pBigBase + 133)) ∧
  (((u.ctl 0).pc ≤ pBigBase + 134 → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc ≤ pBigBase + 134 → u.ref.nextTicket 0 = u.ref.serving 0) ∧
    (((u.ctl 0).pc = pBigBase + 135 ∨ (u.ctl 0).pc = pBigBase + 136) →
      (((u.ctl 0).pc = pBigBase + 135 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = none) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = none))) ∨
      ((u.ctl 0).pc = pBigBase + 136 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = some (0, 0)) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = some (0, 0)))))) ∧
    (pBigBase + 136 ≤ (u.ctl 0).pc → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc = pBigBase + 136 → u.ref.locks 0 = some (0, 0)) ∧
    ((u.ctl 0).pc ≠ pBigBase + 136 ∧ (u.ctl 0).pc ≠ pBigBase + 135 → u.ref.locks 0 = none)) ∧
  PBigFailAt ((u.ctl 0).pc) u

/-- The free phase bundle of a free invariant state. -/
theorem pBigPhaseFree_of_invFree {u : CSys} (hu : PBigInvFree u) : PBigPhaseFree u :=
  ⟨hu.ended, hu.pcRange, hu.dom, hu.reg0.1, hu.reg0.2.1, hu.reg0.2.2,
    ⟨hu.regVals.1, hu.regVals.2.1, hu.regVals.2.2.1⟩, hu.regVals.2.2.2,
    hu.capLive1.1, hu.capLive1.2.1, hu.capLive1.2.2.1, hu.capLive1.2.2.2.1,
    hu.capLive1.2.2.2.2, hu.capDistinct, hu.content, hu.marked, hu.askedCount, hu.rel.2,
    hu.noncesStrict, hu.keysUsedStrict, hu.keysOnceStrict, hu.ticketLocks, hu.failCase⟩


/-- Assemble the free phase bundle at a state from its components at a named program counter
    `q`: every component is stated with `q` in place of `(v.ctl 0).pc`, so a segment step
    discharges each component once, by transfer from the old invariant, by vacuity at the
    concrete `q`, or by the fact the step establishes; the register-0 entry clause is the
    weakened free one. -/
theorem pBigPhase_intro_free {v : CSys} {q : Nat} (hpc : (v.ctl 0).pc = q)
    (hended : (∀ c, c ≠ 0 → v.ref.ended c = false) ∧ (q ≠ pBigBase + 147 → v.ref.ended 0 = false) ∧
      (v.ref.ended 0 = true → q = pBigBase + 147))
    (hpcRange : pBigBase ≤ q ∧ q ≤ pBigBase + 147 ∧ ∀ c, c ≠ 0 → (v.ctl c).pc = pBigBase)
    (hdom : ∀ c, v.ref.dom c =
      if c = 0 then (if q ≤ pBigBase + 141 then 0 else if q ≤ pBigBase + 142 then 1 else 0) else 0)
    (hreg0 : ((q = pBigBase + 28 ∨ q = pBigBase + 29) → (v.ctl 0).reg 0 = 0) ∧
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
      ((pBigBase + 112 ≤ q ∧ q ≤ pBigBase + 119) ∧ ((v.ctl 0).cap 4) ≠ noCap →
        ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 4).loc))
    (hcontent : ((pBigBase + 117 ≤ q ∧ q ≤ pBigBase + 118) → v.ref.word ((v.ctl 0).cap 1).loc = 7 ∧
        (q = pBigBase + 118 → v.ref.word ((v.ctl 0).cap 4).loc = 7)) ∧
      (((pBigBase + 9 ≤ q ∧ q ≤ pBigBase + 14) ∧ (v.ctl 0).reg 8 = 1) → v.ref.word ((v.ctl 0).cap 2).loc = 0))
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
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩ <;> intro h <;>
        first | exact absurd h.1 (by omega) | exact absurd h (by omega)) :
    PBigPhaseFree v := by
  unfold PBigPhaseFree
  rw [hpc]
  exact ⟨hended, hpcRange, hdom, hreg0.1, hreg0.2.1, hreg0.2.2,
    ⟨hregVals.1, hregVals.2.1, hregVals.2.2⟩, hreg5, hcapLive.1, hcapLive.2.1,
    hcapLive.2.2.1, hcapLive.2.2.2.1, hcapLive.2.2.2.2, hcapDist, hcontent, hmarked,
    hasked, hrel6, hnonces, hkeysU, hkeysO, hticket, hfail⟩

end Gabbro.Core.Goal.M1
