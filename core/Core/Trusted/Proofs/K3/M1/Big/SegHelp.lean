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
  ((∀ c, c ≠ 0 → u.ref.ended c = false) ∧
    ((u.ctl 0).pc ≠ 112 → u.ref.ended 0 = false) ∧ (u.ref.ended 0 = true → (u.ctl 0).pc = 112)) ∧
  (3 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 112 ∧ ∀ c, c ≠ 0 → (u.ctl c).pc = 3) ∧
  (∀ c, u.ref.dom c =
    if c = 0 then (if (u.ctl 0).pc ≤ 106 then 0 else if (u.ctl 0).pc ≤ 107 then 1 else 0)
    else 0) ∧
  (((u.ctl 0).pc ≤ 7 ∨ (u.ctl 0).pc = 20 ∨ (u.ctl 0).pc = 21) → (u.ctl 0).reg 0 = 0) ∧
  (((8 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 19) ∨ (22 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 106)) →
    (u.ctl 0).reg 0 = 512) ∧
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
  ((9 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 13) ∨ (95 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 97) →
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
  (((85 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 86) →
      u.ref.word ((u.ctl 0).cap 1).loc = 7 ∧
        ((u.ctl 0).pc = 86 → u.ref.word ((u.ctl 0).cap 4).loc = 7)) ∧
    (((u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11) → u.ref.word ((u.ctl 0).cap 2).loc = 0)) ∧
  (103 ≤ (u.ctl 0).pc → 0 ∈ u.ref.marked) ∧
  ((u.ctl 0).pc ≤ 108 → u.ref.askedBy.count (0, 0) = 0) ∧
  (87 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 89 → (u.ctl 0).rel 6 = true ∧ (u.ctl 0).reg 6 < 2 ^ 64) ∧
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
  (((u.ctl 0).pc ≤ 98 → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc ≤ 98 → u.ref.nextTicket 0 = u.ref.serving 0) ∧
    (((u.ctl 0).pc = 99 ∨ (u.ctl 0).pc = 100) →
      (((u.ctl 0).pc = 99 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = none) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = none))) ∨
      ((u.ctl 0).pc = 100 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = some (0, 0)) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = some (0, 0)))))) ∧
    (101 ≤ (u.ctl 0).pc → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc = 101 → u.ref.locks 0 = some (0, 0)) ∧
    ((u.ctl 0).pc ≠ 101 ∧ (u.ctl 0).pc ≠ 100 → u.ref.locks 0 = none))

/-- The phase bundle of an invariant state. -/
theorem pBigPhase_of_inv {u : CSys} (hu : PBigInv u) : PBigPhase u :=
  ⟨hu.ended, hu.pcRange, hu.dom, hu.reg0.1, hu.reg0.2.1, hu.reg0.2.2,
    ⟨hu.regVals.1, hu.regVals.2.1, hu.regVals.2.2.1⟩, hu.regVals.2.2.2,
    hu.capLive1.1, hu.capLive1.2.1, hu.capLive1.2.2.1, hu.capLive1.2.2.2.1,
    hu.capLive1.2.2.2.2, hu.capDistinct, hu.content, hu.marked, hu.askedCount, hu.rel.2,
    hu.noncesStrict, hu.keysUsedStrict, hu.keysOnceStrict, hu.ticketLocks⟩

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
    (hlb : lb = 0) (hpcge : (u.ctl 0).pc ≤ ((l0.set rn val lb).next).pc)
    (hphase : PBigPhase ⟨Step.apply u.ref (.tick c d rd),
      upd u.ctl c ((l0.set rn val lb).next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c ((l0.set rn val lb).next),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hlab0 : ∀ r, ((l0.set rn val lb).next).lab r = 0 := by
    intro r
    by_cases hr : r = rn
    · show (l0.set rn val lb).lab r = 0
      simp only [Ctl.set]
      rw [hr, updAtSelf]
      exact hlb
    · show (l0.set rn val lb).lab r = 0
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
  have hctl0 : ∀ e ∈ ((l0.set rn val lb).next).ctl, e.1 = 0 := by
    intro e he
    have he1 : e ∈ l0.ctl := he
    rw [hl0] at he1
    exact (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he1)
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩, hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_⟩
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
      · show ((l0.set rn val lb).next).capLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.1
      · show ((l0.set rn val lb).next).msgLab r = 0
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
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c (l0.branched rn t),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hentry0 : (l0.lab rn ||| ((l0.ctl.find? fun e => e.2 == l0.pc).map Prod.fst).getD 0) = 0 := by
    have hlab : l0.lab rn = 0 := by
      rw [hl0]
      exact (hu.labs 0 rn).1
    rw [hlab]
    cases hfind : (l0.ctl.find? fun e => e.2 == l0.pc) with
    | none =>
      simp only [Option.map_none, Option.getD_none, Nat.zero_or]
    | some e0 =>
      have he0 : e0 ∈ (u.ctl 0).ctl := by
        rw [hl0] at hfind
        have hmem : e0 ∈ ((u.ctl 0).atJoin code).ctl :=
          List.mem_of_find?_eq_some hfind
        exact atJoin_ctl_subset hmem
      have he01 : e0.1 = 0 := (hu.labs 0 0).2.2.2 e0 he0
      simp only [hfind, Option.map_some, Option.getD_some, Nat.zero_or]
      exact he01
  have hctl0 : ∀ e ∈ (l0.branched rn t).ctl, e.1 = 0 := by
    intro e he
    simp only [Ctl.branched, List.mem_cons, List.mem_filter] at he
    rcases he with rfl | ⟨he', -⟩
    · exact hentry0
    · have he0 : e ∈ (u.ctl 0).ctl := by
        rw [hl0] at he'
        exact atJoin_ctl_subset he'
      exact (hu.labs 0 0).2.2.2 e he0
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩, hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_⟩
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
      · show (l0.branched rn t).lab r = 0
        rw [hl0]
        exact (hu.labs 0 r).1
      · show (l0.branched rn t).capLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.1
      · show (l0.branched rn t).msgLab r = 0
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


/-- The ended clause converts along a program-counter step that does not reach or
    leave the stop address. -/
theorem ended_convert {s : State} {old new : Nat}
    (hs : (∀ c, c ≠ 0 → s.ended c = false) ∧ (old ≠ 112 → s.ended 0 = false) ∧
      (s.ended 0 = true → old = 112))
    (h112 : old ≠ 112) (h112' : new ≠ 112) :
    (∀ c, c ≠ 0 → s.ended c = false) ∧ (new ≠ 112 → s.ended 0 = false) ∧
      (s.ended 0 = true → new = 112) :=
  ⟨hs.1, fun _ => hs.2.1 h112, fun h => (h112 (hs.2.2 h)).elim⟩

/-- The domain clause converts along a program-counter step that crosses neither
    switch boundary. -/
theorem dom_convert {s : State} {old new : Nat}
    (hs : ∀ c, s.dom c = if c = 0 then (if old ≤ 106 then 0 else if old ≤ 107 then 1 else 0)
      else 0)
    (h106 : new ≤ 106 ↔ old ≤ 106) (h107 : new ≤ 107 ↔ old ≤ 107) :
    ∀ c, s.dom c = if c = 0 then (if new ≤ 106 then 0 else if new ≤ 107 then 1 else 0)
      else 0 := by
  intro c'
  rw [hs c']
  by_cases hc' : c' = 0
  · subst hc'
    simp only [↓reduceIte]
    by_cases h1 : new ≤ 106
    · have h2 : old ≤ 106 := h106.mp h1
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : new ≤ 107
      · have hold2 : ¬old ≤ 106 := fun h => h1 (h106.mpr h)
        have hold3 : old ≤ 107 := h107.mp h2
        simp only [h1, h2, hold2, hold3, ↓reduceIte]
      · have hold2 : ¬old ≤ 106 := fun h => h1 (h106.mpr h)
        have hold3 : ¬old ≤ 107 := fun h => h2 (h107.mpr h)
        simp only [h1, h2, hold2, hold3, ↓reduceIte]
  · simp only [hc', ↓reduceIte]


/-- The nonce strictness clause converts along a step that stays outside its window. -/
theorem noncesStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.noncesSeen, ∀ cell, s.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨ (x.1 = capOld ∧ (old = 12 ∨ old = 13)))
    (holdwin : ¬(old = 12 ∨ old = 13)) (hnewin : ¬(new = 12 ∨ new = 13)) :
    ∀ x ∈ s.noncesSeen, ∀ cell, s.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨ (x.1 = capNew ∧ (new = 12 ∨ new = 13)) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The keys-used strictness clause converts along a step outside its window. -/
theorem keysUsedStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.keysUsed, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = capOld ∧ (old = 12 ∨ old = 13 ∨ old = 97)))
    (holdwin : ¬(old = 12 ∨ old = 13 ∨ old = 97))
    (hnewin : ¬(new = 12 ∨ new = 13 ∨ new = 97)) :
    ∀ x ∈ s.keysUsed, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = capNew ∧ (new = 12 ∨ new = 13 ∨ new = 97)) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The keys-once strictness clause converts along a step outside its window. -/
theorem keysOnceStrict_convert {s : State} {old new : Nat} {capOld capNew : Nat × Nat}
    (hold : ∀ x ∈ s.keysOnce, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨ (x = capOld ∧ old = 97))
    (holdwin : ¬old = 97) (hnewin : ¬new = 97) :
    ∀ x ∈ s.keysOnce, ∀ cell, s.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨ (x = capNew ∧ new = 97) := by
  intro x hx cell hcell
  rcases hold x hx cell hcell with h | h | ⟨-, hpc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (holdwin hpc).elim

/-- The ticket and lock clauses convert along a step that crosses no lock boundary. -/
theorem ticket_convert {s : State} {old new : Nat}
    (hold : ((old ≤ 98 → s.ticket 0 0 = none) ∧
      (old ≤ 98 → s.nextTicket 0 = s.serving 0) ∧
      ((old = 99 ∨ old = 100) →
        ((old = 99 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = none) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = none))) ∨
        (old = 100 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = some (0, 0)) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = some (0, 0)))))) ∧
      (101 ≤ old → s.ticket 0 0 = none) ∧
      (old = 101 → s.locks 0 = some (0, 0)) ∧
      (old ≠ 101 ∧ old ≠ 100 → s.locks 0 = none)))
    (h98 : new ≤ 98 ↔ old ≤ 98) (h99c : (new = 99 ∨ new = 100) ↔ (old = 99 ∨ old = 100))
    (h99 : new = 99 ↔ old = 99) (h100 : new = 100 ↔ old = 100)
    (h101 : 101 ≤ new ↔ 101 ≤ old) (h101' : new = 101 ↔ old = 101) :
    ((new ≤ 98 → s.ticket 0 0 = none) ∧
      (new ≤ 98 → s.nextTicket 0 = s.serving 0) ∧
      ((new = 99 ∨ new = 100) →
        ((new = 99 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = none) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = none))) ∨
        (new = 100 ∧
          ((s.ticket 0 0 = none ∧ s.nextTicket 0 = s.serving 0 ∧
            s.locks 0 = some (0, 0)) ∨
          (s.ticket 0 0 = some (s.serving 0) ∧
            s.nextTicket 0 = s.serving 0 + 1 ∧ s.locks 0 = some (0, 0)))))) ∧
      (101 ≤ new → s.ticket 0 0 = none) ∧
      (new = 101 → s.locks 0 = some (0, 0)) ∧
      (new ≠ 101 ∧ new ≠ 100 → s.locks 0 = none)) :=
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
      exact Nat.pow_le_pow_right (by omega) (by omega)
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
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.lt_of_lt_of_le h1 h2

/-- Assemble the phase bundle at a state from its components at a named program counter
    `q`: every component is stated with `q` in place of `(v.ctl 0).pc`, so a segment step
    discharges each component once, by transfer from the old invariant, by vacuity at the
    concrete `q`, or by the fact the step establishes. -/
theorem pBigPhase_intro {v : CSys} {q : Nat} (hpc : (v.ctl 0).pc = q)
    (hended : (∀ c, c ≠ 0 → v.ref.ended c = false) ∧ (q ≠ 112 → v.ref.ended 0 = false) ∧
      (v.ref.ended 0 = true → q = 112))
    (hpcRange : 3 ≤ q ∧ q ≤ 112 ∧ ∀ c, c ≠ 0 → (v.ctl c).pc = 3)
    (hdom : ∀ c, v.ref.dom c =
      if c = 0 then (if q ≤ 106 then 0 else if q ≤ 107 then 1 else 0) else 0)
    (hreg0 : ((q ≤ 7 ∨ q = 20 ∨ q = 21) → (v.ctl 0).reg 0 = 0) ∧
      (((8 ≤ q ∧ q ≤ 19) ∨ (22 ≤ q ∧ q ≤ 106)) → (v.ctl 0).reg 0 = 512) ∧
      (107 ≤ q → (v.ctl 0).reg 0 = 0))
    (hregVals : ((24 ≤ q ∧ q ≤ 27) ∨ (31 ≤ q ∧ q ≤ 34) ∨ (41 ≤ q ∧ q ≤ 43) ∨
        (47 ≤ q ∧ q ≤ 50) ∨ (54 ≤ q ∧ q ≤ 57) ∨ (61 ≤ q ∧ q ≤ 63) ∨
        (67 ≤ q ∧ q ≤ 69) ∨ (83 ≤ q ∧ q ≤ 88) ∨ (96 ≤ q ∧ q ≤ 97) →
        (v.ctl 0).reg 2 = 7) ∧
      (((25 ≤ q ∧ q ≤ 26) ∨ (32 ≤ q ∧ q ≤ 33) ∨ q = 42 ∨ (48 ≤ q ∧ q ≤ 49) ∨
        (55 ≤ q ∧ q ≤ 56) ∨ q = 62 ∨ q = 68 ∨ (84 ≤ q ∧ q ≤ 86)) →
        (v.ctl 0).reg 3 = 0) ∧
      ((q = 73 ∨ q = 77) → (v.ctl 0).reg 3 = 1))
    (hreg5 : (q = 4 ∨ q = 105) → (v.ctl 0).reg 5 = 1)
    (hcapLive : ((q = 18 ∨ (23 ≤ q ∧ q ≤ 27) ∨ (30 ≤ q ∧ q ≤ 34) ∨ q = 37 ∨
        (40 ≤ q ∧ q ≤ 43) ∨ (46 ≤ q ∧ q ≤ 50) ∨ (53 ≤ q ∧ q ≤ 57) ∨
        (60 ≤ q ∧ q ≤ 63) ∨ (66 ≤ q ∧ q ≤ 69) ∨ (72 ≤ q ∧ q ≤ 73) ∨
        (76 ≤ q ∧ q ≤ 78) ∨ (81 ≤ q ∧ q ≤ 87)) → CapLive v.ref ((v.ctl 0).cap 1) .data 0) ∧
      (((9 ≤ q ∧ q ≤ 13) ∨ (95 ≤ q ∧ q ≤ 97)) → CapLive v.ref ((v.ctl 0).cap 1) .key 3) ∧
      (82 ≤ q ∧ q ≤ 88 → CapLive v.ref ((v.ctl 0).cap 4) .data 0) ∧
      (10 ≤ q ∧ q ≤ 14 → CapLive v.ref ((v.ctl 0).cap 2) .nonce 0) ∧
      (11 ≤ q ∧ q ≤ 15 → CapLive v.ref ((v.ctl 0).cap 3) .data 0))
    (hcapDist : (10 ≤ q ∧ q ≤ 13 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 2).loc) ∧
      (11 ≤ q ∧ q ≤ 13 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 3).loc) ∧
      (11 ≤ q ∧ q ≤ 14 → ((v.ctl 0).cap 2).loc ≠ ((v.ctl 0).cap 3).loc) ∧
      (82 ≤ q ∧ q ≤ 87 → ((v.ctl 0).cap 1).loc ≠ ((v.ctl 0).cap 4).loc))
    (hcontent : ((85 ≤ q ∧ q ≤ 86) → v.ref.word ((v.ctl 0).cap 1).loc = 7 ∧
        (q = 86 → v.ref.word ((v.ctl 0).cap 4).loc = 7)) ∧
      ((q = 10 ∨ q = 11) → v.ref.word ((v.ctl 0).cap 2).loc = 0))
    (hmarked : 103 ≤ q → 0 ∈ v.ref.marked)
    (hasked : q ≤ 108 → v.ref.askedBy.count (0, 0) = 0)
    (hrel6 : 87 ≤ q ∧ q ≤ 89 → (v.ctl 0).rel 6 = true ∧ (v.ctl 0).reg 6 < 2 ^ 64)
    (hnonces : ∀ x ∈ v.ref.noncesSeen, ∀ cell, v.ref.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x.1 = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧ (q = 12 ∨ q = 13)))
    (hkeysU : ∀ x ∈ v.ref.keysUsed, ∀ cell, v.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧
          (q = 12 ∨ q = 13 ∨ q = 97)))
    (hkeysO : ∀ x ∈ v.ref.keysOnce, ∀ cell, v.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((v.ctl 0).cap 1).loc, ((v.ctl 0).cap 1).gen) ∧ q = 97))
    (hticket : ((q ≤ 98 → v.ref.ticket 0 0 = none) ∧
      (q ≤ 98 → v.ref.nextTicket 0 = v.ref.serving 0) ∧
      ((q = 99 ∨ q = 100) →
        ((q = 99 ∧
          ((v.ref.ticket 0 0 = none ∧ v.ref.nextTicket 0 = v.ref.serving 0 ∧
            v.ref.locks 0 = none) ∨
          (v.ref.ticket 0 0 = some (v.ref.serving 0) ∧
            v.ref.nextTicket 0 = v.ref.serving 0 + 1 ∧ v.ref.locks 0 = none))) ∨
        (q = 100 ∧
          ((v.ref.ticket 0 0 = none ∧ v.ref.nextTicket 0 = v.ref.serving 0 ∧
            v.ref.locks 0 = some (0, 0)) ∨
          (v.ref.ticket 0 0 = some (v.ref.serving 0) ∧
            v.ref.nextTicket 0 = v.ref.serving 0 + 1 ∧ v.ref.locks 0 = some (0, 0)))))) ∧
      (101 ≤ q → v.ref.ticket 0 0 = none) ∧
      (q = 101 → v.ref.locks 0 = some (0, 0)) ∧
      (q ≠ 101 ∧ q ≠ 100 → v.ref.locks 0 = none))) :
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
