module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Form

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
  ((∀ c, c ≠ 0 → u.ref.ended c = false) ∧
    ((u.ctl 0).pc ≠ pBigBase + 147 → u.ref.ended 0 = false) ∧ (u.ref.ended 0 = true → (u.ctl 0).pc = pBigBase + 147)) ∧
  (pBigBase ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 147 ∧ ∀ c, c ≠ 0 → (u.ctl c).pc = pBigBase) ∧
  (∀ c, u.ref.dom c =
    if c = 0 then (if (u.ctl 0).pc ≤ pBigBase + 141 then 0 else if (u.ctl 0).pc ≤ pBigBase + 142 then 1 else 0)
    else 0) ∧
  (((u.ctl 0).pc ≤ pBigBase + 4 ∨ (u.ctl 0).pc = pBigBase + 28 ∨ (u.ctl 0).pc = pBigBase + 29) → (u.ctl 0).reg 0 = 0) ∧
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
    (pBigBase + 114 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 119 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 4).loc)) ∧
  (((pBigBase + 117 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 118) →
      u.ref.word ((u.ctl 0).cap 1).loc = 7 ∧
        ((u.ctl 0).pc = pBigBase + 118 → u.ref.word ((u.ctl 0).cap 4).loc = 7)) ∧
    (((u.ctl 0).pc = pBigBase + 8 ∨ (u.ctl 0).pc = pBigBase + 9 ∨ (u.ctl 0).pc = pBigBase + 10 ∨
      (u.ctl 0).pc = pBigBase + 11 ∨ (u.ctl 0).pc = pBigBase + 12 ∨ (u.ctl 0).pc = pBigBase + 13 ∨
      (u.ctl 0).pc = pBigBase + 14) → u.ref.word ((u.ctl 0).cap 2).loc = 0)) ∧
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

/-- The phase bundle of an invariant state. -/
theorem pBigPhase_of_inv {u : CSys} (hu : PBigInv u) : PBigPhase u :=
  ⟨hu.ended, hu.pcRange, hu.dom, hu.reg0.1, hu.reg0.2.1, hu.reg0.2.2,
    ⟨hu.regVals.1, hu.regVals.2.1, hu.regVals.2.2.1⟩, hu.regVals.2.2.2,
    hu.capLive1.1, hu.capLive1.2.1, hu.capLive1.2.2.1, hu.capLive1.2.2.2.1,
    hu.capLive1.2.2.2.2, hu.capDistinct, hu.content, hu.marked, hu.askedCount, hu.rel.2,
    hu.noncesStrict, hu.keysUsedStrict, hu.keysOnceStrict, hu.ticketLocks, hu.failCase⟩

/-- Joining a control keeps every field but the branch list. -/
theorem atJoin_fields {l : Ctl} {code : Code} :
    (l.atJoin code).pc = l.pc ∧ (l.atJoin code).reg = l.reg ∧ (l.atJoin code).lab = l.lab ∧
    (l.atJoin code).rel = l.rel ∧ (l.atJoin code).cap = l.cap ∧ (l.atJoin code).msg = l.msg ∧
    (l.atJoin code).capLab = l.capLab ∧ (l.atJoin code).msgLab = l.msgLab :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The branch entries after a join are entries from before, with their labels. -/
theorem atJoin_ctl_subset {l : Ctl} {code : Code} {e : Nat × Nat}
    (he : e ∈ (l.atJoin code).ctl) : e ∈ l.ctl := by
  simp only [Ctl.atJoin, List.mem_filter] at he
  exact he.1

/-- Preservation by a set-shaped silent instruction (`const`, `arith`, `hash`,
    `msgPayload`): the control is `l0.set rn val lb` advanced by one, the reference state
    only ticks, and the phase bundle at the new state is supplied by the segment lemma. -/
theorem inv_setStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {rn val lb d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hlb : lb = 0 ∨ lb = 1 <<< 64) (hpcge : (u.ctl 0).pc ≤ ((l0.set rn val lb).next).pc)
    (hphase : PBigPhase ⟨Step.apply u.ref (.tick c d rd),
      upd u.ctl c ((l0.set rn val lb).next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c ((l0.set rn val lb).next),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hlab0 : ∀ r, ((l0.set rn val lb).next).lab r = 0 ∨
      ((l0.set rn val lb).next).lab r = 1 <<< 64 := by
    intro r
    by_cases hr : r = rn
    · show (l0.set rn val lb).lab r = 0 ∨ (l0.set rn val lb).lab r = 1 <<< 64
      simp only [Ctl.set]
      rw [hr, updAtSelf]
      exact hlb
    · show (l0.set rn val lb).lab r = 0 ∨ (l0.set rn val lb).lab r = 1 <<< 64
      simp only [Ctl.set]
      rw [updAtOther _ _ hr, hl0]
      exact (hu.labs 0 r).1
  have hrel0 : ∀ r, r ≠ 6 → ((l0.set rn val lb).next).rel r = false := by
    intro r hr6
    by_cases hr : r = rn
    · show (l0.set rn val lb).rel r = false
      simp only [Ctl.set]
      rw [hr, updAtSelf]
    · show (l0.set rn val lb).rel r = false
      simp only [Ctl.set]
      rw [updAtOther _ _ hr, hl0]
      exact hu.rel.1 0 r hr6
  have hctl0 : ∀ e ∈ ((l0.set rn val lb).next).ctl, e.1 = 0 ∨ e.1 = 1 <<< 64 := by
    intro e he
    have he1 : e ∈ l0.ctl := he
    rw [hl0] at he1
    exact (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he1)
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    exact hu.cells b cell hb
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ ((l0.set rn val lb).next).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell hb hst
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨hlab0 r, ?_, ?_, hctl0⟩
      · show ((l0.set rn val lb).next).capLab r = 0 ∨
          ((l0.set rn val lb).next).capLab r = 1 <<< 64
        rw [hl0]
        exact (hu.labs 0 r).2.1
      · show ((l0.set rn val lb).next).msgLab r = 0 ∨
          ((l0.set rn val lb).next).msgLab r = 1 <<< 64
        rw [hl0]
        exact (hu.labs 0 r).2.2.1
    · simp only [updAtOther _ _ hc']
      exact hu.labs c' r
  · refine ⟨?_, hRel6⟩
    intro c' r hr6
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      exact hrel0 r hr6
    · simp only [updAtOther _ _ hc']
      exact hu.rel.1 c' r hr6
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm

/-- Preservation by a branch: the control opens a branch label and jumps, the reference
    state only ticks, and the phase bundle at the new state is supplied by the caller. -/
theorem inv_branch {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {rn t d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hpcge : (u.ctl 0).pc ≤ t)
    (hphase : PBigPhase ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c (l0.branched rn t),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩)
    (hrn9 : rn ≠ 9 := by decide) :
    PBigInv ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c (l0.branched rn t),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hentry0 : (l0.lab rn ||| ((l0.ctl.find? fun e => e.2 == l0.pc).map Prod.fst).getD 0) = 0 ∨
      (l0.lab rn ||| ((l0.ctl.find? fun e => e.2 == l0.pc).map Prod.fst).getD 0) = 1 <<< 64 := by
    have hlab : l0.lab rn = 0 ∨ l0.lab rn = 1 <<< 64 := by
      rw [hl0]
      exact (hu.labs 0 rn).1
    have hfindmem : ((l0.ctl.find? fun e => e.2 == l0.pc).map Prod.fst).getD 0 = 0 ∨
        ((l0.ctl.find? fun e => e.2 == l0.pc).map Prod.fst).getD 0 = 1 <<< 64 := by
      cases hfind : (l0.ctl.find? fun e => e.2 == l0.pc) with
      | none =>
        simp only [Option.map_none, Option.getD_none]
        exact Or.inl True.intro
      | some e0 =>
        have he0 : e0 ∈ (u.ctl 0).ctl := by
          rw [hl0] at hfind
          have hmem : e0 ∈ ((u.ctl 0).atJoin code).ctl :=
            List.mem_of_find?_eq_some hfind
          exact atJoin_ctl_subset hmem
        have he01 : e0.1 = 0 ∨ e0.1 = 1 <<< 64 := (hu.labs 0 0).2.2.2 e0 he0
        simp only [hfind, Option.map_some, Option.getD_some]
        exact he01
    exact joinLabel_mem hlab hfindmem
  have hctl0 : ∀ e ∈ (l0.branched rn t).ctl, e.1 = 0 ∨ e.1 = 1 <<< 64 := by
    intro e he
    simp only [Ctl.branched, List.mem_cons, List.mem_filter] at he
    rcases he with rfl | ⟨he', -⟩
    · exact hentry0
    · have he0 : e ∈ (u.ctl 0).ctl := by
        rw [hl0] at he'
        exact atJoin_ctl_subset he'
      exact (hu.labs 0 0).2.2.2 e he0
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    exact hu.cells b cell hb
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ t
      omega
    · intro b cell hb hst
      exact hSuppLive b cell hb hst
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨?_, ?_, ?_, hctl0⟩
      · show (l0.branched rn t).lab r = 0 ∨ (l0.branched rn t).lab r = 1 <<< 64
        rw [hl0]
        exact (hu.labs 0 r).1
      · show (l0.branched rn t).capLab r = 0 ∨ (l0.branched rn t).capLab r = 1 <<< 64
        rw [hl0]
        exact (hu.labs 0 r).2.1
      · show (l0.branched rn t).msgLab r = 0 ∨ (l0.branched rn t).msgLab r = 1 <<< 64
        rw [hl0]
        exact (hu.labs 0 r).2.2.1
    · simp only [updAtOther _ _ hc']
      exact hu.labs c' r
  · refine ⟨?_, hRel6⟩
    intro c' r hr6
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      show (l0.branched rn t).rel r = false
      rw [hl0]
      exact hu.rel.1 0 r hr6
    · simp only [updAtOther _ _ hc']
      exact hu.rel.1 c' r hr6
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm


end Gabbro.Core.Goal.M1
