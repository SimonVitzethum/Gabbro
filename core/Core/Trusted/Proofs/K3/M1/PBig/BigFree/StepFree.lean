module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.PhaseFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Preservation by a set-shaped silent instruction (`const`, `arith`, `hash`,
    `msgPayload`): the control is `l0.set rn val lb` advanced by one, the reference state
    only ticks, and the phase bundle at the new state is supplied by the segment lemma. -/
theorem inv_setStepFree {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {rn val lb d w : Nat}
    {rd : Bool} (hu : PBigInvFree u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hlb : lb = 0) (hpcge : (u.ctl 0).pc ≤ ((l0.set rn val lb).next).pc)
    (hphase : PBigPhaseFree ⟨Step.apply u.ref (.tick c d rd),
      upd u.ctl c ((l0.set rn val lb).next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInvFree ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c ((l0.set rn val lb).next),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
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
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail,
    by exact hu.shapeLab, hu.devPending⟩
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
theorem inv_branchFree {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {rn t d w : Nat}
    {rd : Bool} (hu : PBigInvFree u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hpcge : (u.ctl 0).pc ≤ t)
    (hphase : PBigPhaseFree ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c (l0.branched rn t),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInvFree ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c (l0.branched rn t),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hentry0 : (l0.lab rn ||| ((l0.ctl.find? fun e => e.2 == l0.pc).map Prod.fst).getD 0) = 0 := by
    have hlab : l0.lab rn = 0 := by
      rw [hl0]
      exact (hu.labs 0 rn).1
    have hfindmem : ((l0.ctl.find? fun e => e.2 == l0.pc).map Prod.fst).getD 0 = 0 := by
      cases hfind : (l0.ctl.find? fun e => e.2 == l0.pc) with
      | none =>
        rfl
      | some e0 =>
        have he0 : e0 ∈ (u.ctl 0).ctl := by
          rw [hl0] at hfind
          have hmem : e0 ∈ ((u.ctl 0).atJoin code).ctl :=
            List.mem_of_find?_eq_some hfind
          exact atJoin_ctl_subset hmem
        have he01 : e0.1 = 0 := (hu.labs 0 0).2.2.2 e0 he0
        simp only [hfind, Option.map_some, Option.getD_some]
        exact he01
    exact joinLabel_eq_zero hlab hfindmem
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
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail,
    by exact hu.shapeLab, hu.devPending⟩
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

end Gabbro.Core.Goal.M1
