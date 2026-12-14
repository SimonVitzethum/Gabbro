module

public import Core.Trusted.Proofs.K3.M1.Big.Form

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Preservation helpers for the segment classification of `p_big` (assignment K3-W3): the
  program-counter-indexed half of the invariant as a bundle, and its preservation by the
  instruction constructors the first segments use. A segment lemma discharges the bundle
  at the new program counter from the old invariant and the constructor's effect; the
  helpers carry the remaining fields through the tick that every act appends.
-/

/-- The program-counter-indexed half of `PBigInv` at a state. -/
def PBigPhase (u : CSys) : Prop :=
  (∀ c, u.ref.ended c = decide (c = 0 ∧ (u.ctl 0).pc = 112)) ∧
  (3 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 112 ∧ ∀ c, c ≠ 0 → (u.ctl c).pc = 3) ∧
  (∀ c, u.ref.dom c =
    if c = 0 then (if (u.ctl 0).pc ≤ 106 then 0 else if (u.ctl 0).pc ≤ 107 then 1 else 0)
    else 0) ∧
  ((u.ctl 0).pc ≤ 7 → (u.ctl 0).reg 0 = 0) ∧
  (8 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 106 → (u.ctl 0).reg 0 = 512) ∧
  (107 ≤ (u.ctl 0).pc → (u.ctl 0).reg 0 = 0) ∧
  (((24 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 27) ∨ (31 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 34) ∨
      (41 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 43) ∨ (47 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 50) ∨
      (54 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 57) ∨ (61 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 63) ∨
      (67 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 69) ∨ (83 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 88) ∨
      (96 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 97) → (u.ctl 0).reg 2 = 7) ∧
    (((25 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 26) ∨ (32 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 33) ∨
      (u.ctl 0).pc = 42 ∨ (48 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 49) ∨
      (55 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 56) ∨ (u.ctl 0).pc = 62 ∨ (u.ctl 0).pc = 68 ∨
      (84 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 86)) → (u.ctl 0).reg 3 = 0) ∧
    ((u.ctl 0).pc = 73 ∨ (u.ctl 0).pc = 77 → (u.ctl 0).reg 3 = 1)) ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 105 → (u.ctl 0).reg 5 = 1) ∧
  ((u.ctl 0).pc = 18 ∨ (23 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 27) ∨
      (30 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 34) ∨ (u.ctl 0).pc = 37 ∨
      (40 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 43) ∨ (46 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 50) ∨
      (53 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 57) ∨ (60 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 63) ∨
      (66 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 69) ∨ (72 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 73) ∨
      (76 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 78) ∨
      (81 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 87) → CapLive u.ref ((u.ctl 0).cap 1) .data 0) ∧
  ((9 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 13) ∨ (94 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 97) →
    CapLive u.ref ((u.ctl 0).cap 1) .key 3) ∧
  (82 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 88 → CapLive u.ref ((u.ctl 0).cap 4) .data 0) ∧
  (10 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 14 → CapLive u.ref ((u.ctl 0).cap 2) .nonce 0) ∧
  (11 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 15 → CapLive u.ref ((u.ctl 0).cap 3) .data 0) ∧
  ((10 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 13 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 2).loc) ∧
    (11 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 13 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    (11 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 14 →
      ((u.ctl 0).cap 2).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    (82 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 87 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 4).loc)) ∧
  (((u.ctl 0).pc = 86 → u.ref.word ((u.ctl 0).cap 1).loc = 7 ∧
      u.ref.word ((u.ctl 0).cap 4).loc = 7) ∧
    ((u.ctl 0).pc = 11 → u.ref.word ((u.ctl 0).cap 2).loc = 0)) ∧
  (103 ≤ (u.ctl 0).pc → 0 ∈ u.ref.marked) ∧
  ((u.ctl 0).pc ≤ 108 → u.ref.askedBy.count (0, 0) = 0) ∧
  (87 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 89 → (u.ctl 0).rel 6 = true) ∧
  (∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
    x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13))) ∧
  (∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 97))) ∧
  (∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (u.ctl 0).pc = 97)) ∧
  (((u.ctl 0).pc ≤ 99 → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc ≤ 99 → u.ref.nextTicket 0 = u.ref.serving 0) ∧
    ((u.ctl 0).pc = 100 → u.ref.ticket 0 0 = some (u.ref.serving 0)) ∧
    (101 ≤ (u.ctl 0).pc → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc = 101 → u.ref.locks 0 = some (0, 0)) ∧
    ((u.ctl 0).pc ≠ 101 → u.ref.locks 0 = none)) ∧
  (∃ L : List (Nat × Nat), L.Nodup ∧ (∀ p ∈ L, p.2 = 512) ∧
    L.length ≤ (u.ctl 0).pc ∧ ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
      (b, cell.size) ∈ L)

/-- The phase bundle of an invariant state. -/
theorem pBigPhase_of_inv {u : CSys} (hu : PBigInv u) : PBigPhase u :=
  ⟨hu.ended, hu.pcRange, hu.dom, hu.reg0.1, hu.reg0.2.1, hu.reg0.2.2,
    ⟨hu.regVals.1, hu.regVals.2.1, hu.regVals.2.2.1⟩, hu.regVals.2.2.2,
    hu.capLive1.1, hu.capLive1.2.1, hu.capLive1.2.2.1, hu.capLive1.2.2.2.1,
    hu.capLive1.2.2.2.2, hu.capDistinct, hu.content, hu.marked, hu.askedCount, hu.rel.2,
    hu.noncesStrict, hu.keysUsedStrict, hu.keysOnceStrict, hu.ticketLocks, hu.support⟩
