module

public import Core.Trusted.Proofs.K3.M1.Big.SegHelp3

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Preservation helpers for the later segments of `p_big` (assignment K3-W3, step 2): the
  invariant after one instruction step, for every step shape the remaining segments emit.
  Each lemma is general in the emitted step (`st`) and in the control shape: the caller
  supplies the phase bundle at the new state, the fields of the reference state the step
  leaves unchanged, and the facts the step's own effect needs; the remaining fields
  carry through by the definitions of `Step.apply` on those steps.
-/

/-- The other contexts keep program counter `3` after a control update at context `0`. -/
theorem pcRange_other {u : CSys} {X : Ctl} (hu : PBigInv u) {c : Ctx} (hc : c ≠ 0) :
    ((upd u.ctl 0 X) c).pc = 3 := by
  rw [updAtOther _ _ hc]
  exact hu.pcRange.2.2 c hc

/-- Preservation by an instruction whose reference step leaves the cells, started,
    start domain, durable region, receipt list and the three key lists unchanged and
    whose control is the joined control advanced by one (`fence`, `send`, `require`,
    `assert`, `erase`, `persist`, `protect`, `grant`, `share`, a `store`): the phase
    bundle at the new state is supplied by the caller. -/
theorem inv_nextStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {st : Step} {d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hfcells : (Step.apply u.ref st).cells = u.ref.cells)
    (hfstarted : (Step.apply u.ref st).started = u.ref.started)
    (hfstartDom : (Step.apply u.ref st).startDom = u.ref.startDom)
    (hfdur : (Step.apply u.ref st).durRegion = u.ref.durRegion)
    (hfnonces : (Step.apply u.ref st).noncesSeen = u.ref.noncesSeen)
    (hfkeysU : (Step.apply u.ref st).keysUsed = u.ref.keysUsed)
    (hfkeysO : (Step.apply u.ref st).keysOnce = u.ref.keysOnce)
    (hfreceived : (Step.apply u.ref st).received = u.ref.received)
    (hpcge : (u.ctl 0).pc ≤ (l0.next).pc)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref st) (.tick c d rd),
      upd u.ctl c (l0.next), upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply (Step.apply u.ref st) (.tick c d rd), upd u.ctl c (l0.next),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hcellsT : ∀ b cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells b = some cell →
      u.ref.cells b = some cell := by
    intro b cell hb
    have hb' : (Step.apply u.ref st).cells b = some cell := hb
    rwa [hfcells] at hb'
  have hstartedT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).started c' =
      decide (c' = 0) := by
    intro c'
    show (Step.apply u.ref st).started c' = decide (c' = 0)
    rw [hfstarted]
    exact hu.started c'
  have hstartDomT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).startDom c' = 0 := by
    intro c'
    show (Step.apply u.ref st).startDom c' = 0
    rw [hfstartDom]
    exact hu.startDom c'
  have hdurT : (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).durRegion = none := by
    show (Step.apply u.ref st).durRegion = none
    rw [hfdur]
    exact hu.durRegion
  have hweakNT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).noncesSeen,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1.1 = some cell ∧
        x.1.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).noncesSeen := hx
    rw [hfnonces] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.noncesWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1.1 = some cell
    rw [hfcells]
    exact hc0
  have hweakKUT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysUsed,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysUsed := hx
    rw [hfkeysU] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.keysUsedWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1 = some cell
    rw [hfcells]
    exact hc0
  have hweakKOT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysOnce,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysOnce := hx
    rw [hfkeysO] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.keysOnceWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1 = some cell
    rw [hfcells]
    exact hc0
  refine ⟨hstartedT, hEnded, hPc, hDom, hstartDomT, ?_, ?_, ?_, hdurT, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩, hCapDist, hContent, hMarked, hAsked, hweakNT, hNoncesS,
    hweakKUT, hKeysUS, hweakKOT, hKeysOS, hTicket, ?_, ?_⟩
  · intro b cell hb
    exact hu.cells b cell (hcellsT b cell hb)
  · intro b b' cell cell' hb hb' hne hst hst'
    exact hu.disjoint b b' cell cell' (hcellsT b cell hb) (hcellsT b' cell' hb') hne hst hst'
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ (l0.next).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell (hcellsT b cell hb) hst
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (l0.next).lab r = 0
        rw [hl0]
        exact (hu.labs 0 r).1
      · show (l0.next).capLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.1
      · show (l0.next).msgLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.2.1
      · intro e he
        have he' : e ∈ (u.ctl 0).ctl := by
          have hmem : e ∈ (l0.next).ctl := he
          rw [hl0] at hmem
          exact atJoin_ctl_subset hmem
        exact (hu.labs 0 0).2.2.2 e he'
    · simp only [updAtOther _ _ hc']
      exact hu.labs c' r
  · refine ⟨?_, hRel6⟩
    intro c' r hr6
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      show (l0.next).rel r = false
      rw [hl0]
      exact hu.rel.1 0 r hr6
    · simp only [updAtOther _ _ hc']
      exact hu.rel.1 c' r hr6
  · intro p hp
    have hp' : p ∈ (Step.apply u.ref st).received := hp
    rw [hfreceived] at hp'
    exact hu.received p hp'
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm

/-- Preservation by an instruction whose control is the joined control itself (`stop`,
    a lock wait), with the same reference-field hypotheses as `inv_nextStep`. -/
theorem inv_sameStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {st : Step} {d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hfcells : (Step.apply u.ref st).cells = u.ref.cells)
    (hfstarted : (Step.apply u.ref st).started = u.ref.started)
    (hfstartDom : (Step.apply u.ref st).startDom = u.ref.startDom)
    (hfdur : (Step.apply u.ref st).durRegion = u.ref.durRegion)
    (hfnonces : (Step.apply u.ref st).noncesSeen = u.ref.noncesSeen)
    (hfkeysU : (Step.apply u.ref st).keysUsed = u.ref.keysUsed)
    (hfkeysO : (Step.apply u.ref st).keysOnce = u.ref.keysOnce)
    (hfreceived : (Step.apply u.ref st).received = u.ref.received)
    (hpcge : (u.ctl 0).pc ≤ l0.pc)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref st) (.tick c d rd),
      upd u.ctl c l0, upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply (Step.apply u.ref st) (.tick c d rd), upd u.ctl c l0,
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hcellsT : ∀ b cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells b = some cell →
      u.ref.cells b = some cell := by
    intro b cell hb
    have hb' : (Step.apply u.ref st).cells b = some cell := hb
    rwa [hfcells] at hb'
  have hstartedT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).started c' =
      decide (c' = 0) := by
    intro c'
    show (Step.apply u.ref st).started c' = decide (c' = 0)
    rw [hfstarted]
    exact hu.started c'
  have hstartDomT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).startDom c' = 0 := by
    intro c'
    show (Step.apply u.ref st).startDom c' = 0
    rw [hfstartDom]
    exact hu.startDom c'
  have hdurT : (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).durRegion = none := by
    show (Step.apply u.ref st).durRegion = none
    rw [hfdur]
    exact hu.durRegion
  have hweakNT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).noncesSeen,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1.1 = some cell ∧
        x.1.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).noncesSeen := hx
    rw [hfnonces] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.noncesWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1.1 = some cell
    rw [hfcells]
    exact hc0
  have hweakKUT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysUsed,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysUsed := hx
    rw [hfkeysU] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.keysUsedWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1 = some cell
    rw [hfcells]
    exact hc0
  have hweakKOT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysOnce,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysOnce := hx
    rw [hfkeysO] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.keysOnceWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1 = some cell
    rw [hfcells]
    exact hc0
  refine ⟨hstartedT, hEnded, hPc, hDom, hstartDomT, ?_, ?_, ?_, hdurT, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩, hCapDist, hContent, hMarked, hAsked, hweakNT, hNoncesS,
    hweakKUT, hKeysUS, hweakKOT, hKeysOS, hTicket, ?_, ?_⟩
  · intro b cell hb
    exact hu.cells b cell (hcellsT b cell hb)
  · intro b b' cell cell' hb hb' hne hst hst'
    exact hu.disjoint b b' cell cell' (hcellsT b cell hb) (hcellsT b' cell' hb') hne hst hst'
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ l0.pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell (hcellsT b cell hb) hst
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show l0.lab r = 0
        rw [hl0]
        exact (hu.labs 0 r).1
      · show l0.capLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.1
      · show l0.msgLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.2.1
      · intro e he
        have he' : e ∈ (u.ctl 0).ctl := by
          rw [hl0] at he
          exact atJoin_ctl_subset he
        exact (hu.labs 0 0).2.2.2 e he'
    · simp only [updAtOther _ _ hc']
      exact hu.labs c' r
  · refine ⟨?_, hRel6⟩
    intro c' r hr6
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      show l0.rel r = false
      rw [hl0]
      exact hu.rel.1 0 r hr6
    · simp only [updAtOther _ _ hc']
      exact hu.rel.1 c' r hr6
  · intro p hp
    have hp' : p ∈ (Step.apply u.ref st).received := hp
    rw [hfreceived] at hp'
    exact hu.received p hp'
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm

/-- Preservation by a set-shaped instruction with an emitted step (`load`, `swap`): the
    control is `l0.set rn val lb` advanced by one, the reference step is `st` leaving
    the listed fields unchanged, and the stored label is `0`. -/
theorem inv_setStepGen {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {st : Step}
    {rn val lb d w : Nat} {rd : Bool} (hu : PBigInv u) (hc0 : c = 0)
    (hl0 : l0 = (u.ctl c).atJoin code) (hlb : lb = 0)
    (hfcells : (Step.apply u.ref st).cells = u.ref.cells)
    (hfstarted : (Step.apply u.ref st).started = u.ref.started)
    (hfstartDom : (Step.apply u.ref st).startDom = u.ref.startDom)
    (hfdur : (Step.apply u.ref st).durRegion = u.ref.durRegion)
    (hfnonces : (Step.apply u.ref st).noncesSeen = u.ref.noncesSeen)
    (hfkeysU : (Step.apply u.ref st).keysUsed = u.ref.keysUsed)
    (hfkeysO : (Step.apply u.ref st).keysOnce = u.ref.keysOnce)
    (hfreceived : (Step.apply u.ref st).received = u.ref.received)
    (hpcge : (u.ctl 0).pc ≤ ((l0.set rn val lb).next).pc)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref st) (.tick c d rd),
      upd u.ctl c ((l0.set rn val lb).next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply (Step.apply u.ref st) (.tick c d rd),
      upd u.ctl c ((l0.set rn val lb).next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hcellsT : ∀ b cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells b = some cell →
      u.ref.cells b = some cell := by
    intro b cell hb
    have hb' : (Step.apply u.ref st).cells b = some cell := hb
    rwa [hfcells] at hb'
  have hstartedT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).started c' =
      decide (c' = 0) := by
    intro c'
    show (Step.apply u.ref st).started c' = decide (c' = 0)
    rw [hfstarted]
    exact hu.started c'
  have hstartDomT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).startDom c' = 0 := by
    intro c'
    show (Step.apply u.ref st).startDom c' = 0
    rw [hfstartDom]
    exact hu.startDom c'
  have hdurT : (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).durRegion = none := by
    show (Step.apply u.ref st).durRegion = none
    rw [hfdur]
    exact hu.durRegion
  have hweakNT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).noncesSeen,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1.1 = some cell ∧
        x.1.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).noncesSeen := hx
    rw [hfnonces] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.noncesWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1.1 = some cell
    rw [hfcells]
    exact hc0
  have hweakKUT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysUsed,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysUsed := hx
    rw [hfkeysU] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.keysUsedWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1 = some cell
    rw [hfcells]
    exact hc0
  have hweakKOT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysOnce,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysOnce := hx
    rw [hfkeysO] at hx'
    obtain ⟨cell, hc0, hgen⟩ := hu.keysOnceWeak x hx'
    refine ⟨cell, ?_, hgen⟩
    show (Step.apply u.ref st).cells x.1 = some cell
    rw [hfcells]
    exact hc0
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
  refine ⟨hstartedT, hEnded, hPc, hDom, hstartDomT, ?_, ?_, ?_, hdurT, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩, hCapDist, hContent, hMarked, hAsked, hweakNT, hNoncesS,
    hweakKUT, hKeysUS, hweakKOT, hKeysOS, hTicket, ?_, ?_⟩
  · intro b cell hb
    exact hu.cells b cell (hcellsT b cell hb)
  · intro b b' cell cell' hb hb' hne hst hst'
    exact hu.disjoint b b' cell cell' (hcellsT b cell hb) (hcellsT b' cell' hb') hne hst hst'
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ ((l0.set rn val lb).next).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell (hcellsT b cell hb) hst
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
  · intro p hp
    have hp' : p ∈ (Step.apply u.ref st).received := hp
    rw [hfreceived] at hp'
    exact hu.received p hp'
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm

/-- Preservation by a releasing set-shaped instruction (`ctEq`, `mac`) into register `6`:
    the control is `l0.setRel rn val lb` with `rn = 6` advanced by one, the reference
    step is `st` leaving the listed fields unchanged, the stored label is `0`, and the
    three weak list facts at the named step state are supplied by the caller. -/
theorem inv_setRelStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {st : Step}
    {rn val lb d w : Nat} {rd : Bool} (hu : PBigInv u) (hc0 : c = 0)
    (hl0 : l0 = (u.ctl c).atJoin code) (hlb : lb = 0) (hr6 : rn = 6)
    (hfcells : (Step.apply u.ref st).cells = u.ref.cells)
    (hfstarted : (Step.apply u.ref st).started = u.ref.started)
    (hfstartDom : (Step.apply u.ref st).startDom = u.ref.startDom)
    (hfdur : (Step.apply u.ref st).durRegion = u.ref.durRegion)
    (hfreceived : (Step.apply u.ref st).received = u.ref.received)
    (hweakN : ∀ x ∈ (Step.apply u.ref st).noncesSeen, ∃ cell,
      (Step.apply u.ref st).cells x.1.1 = some cell ∧ x.1.2 ≤ cell.gen)
    (hweakKU : ∀ x ∈ (Step.apply u.ref st).keysUsed, ∃ cell,
      (Step.apply u.ref st).cells x.1 = some cell ∧ x.2 ≤ cell.gen)
    (hweakKO : ∀ x ∈ (Step.apply u.ref st).keysOnce, ∃ cell,
      (Step.apply u.ref st).cells x.1 = some cell ∧ x.2 ≤ cell.gen)
    (hpcge : (u.ctl 0).pc ≤ ((l0.setRel rn val lb).next).pc)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref st) (.tick c d rd),
      upd u.ctl c ((l0.setRel rn val lb).next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply (Step.apply u.ref st) (.tick c d rd),
      upd u.ctl c ((l0.setRel rn val lb).next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hcellsT : ∀ b cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells b = some cell →
      u.ref.cells b = some cell := by
    intro b cell hb
    have hb' : (Step.apply u.ref st).cells b = some cell := hb
    rwa [hfcells] at hb'
  have hstartedT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).started c' =
      decide (c' = 0) := by
    intro c'
    show (Step.apply u.ref st).started c' = decide (c' = 0)
    rw [hfstarted]
    exact hu.started c'
  have hstartDomT : ∀ c', (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).startDom c' = 0 := by
    intro c'
    show (Step.apply u.ref st).startDom c' = 0
    rw [hfstartDom]
    exact hu.startDom c'
  have hdurT : (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).durRegion = none := by
    show (Step.apply u.ref st).durRegion = none
    rw [hfdur]
    exact hu.durRegion
  have hweakNT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).noncesSeen,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1.1 = some cell ∧
        x.1.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).noncesSeen := hx
    exact hweakN x hx'
  have hweakKUT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysUsed,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysUsed := hx
    exact hweakKU x hx'
  have hweakKOT : ∀ x ∈ (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).keysOnce,
      ∃ cell, (Step.apply (Step.apply u.ref st) (.tick 0 d rd)).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysOnce := hx
    exact hweakKO x hx'
  have hlab0 : ∀ r, ((l0.setRel rn val lb).next).lab r = 0 := by
    intro r
    by_cases hr : r = rn
    · show (l0.setRel rn val lb).lab r = 0
      simp only [Ctl.setRel, Ctl.set]
      rw [hr, updAtSelf]
      exact hlb
    · show (l0.setRel rn val lb).lab r = 0
      simp only [Ctl.setRel, Ctl.set]
      rw [updAtOther _ _ hr, hl0]
      exact (hu.labs 0 r).1
  have hrel0 : ∀ r, r ≠ 6 → ((l0.setRel rn val lb).next).rel r = false := by
    intro r hr6'
    by_cases hr : r = rn
    · exact (hr6' (hr.trans hr6)).elim
    · show (l0.setRel rn val lb).rel r = false
      simp only [Ctl.setRel, Ctl.set]
      rw [updAtOther _ _ hr, hl0]
      exact hu.rel.1 0 r hr6'
  have hctl0 : ∀ e ∈ ((l0.setRel rn val lb).next).ctl, e.1 = 0 := by
    intro e he
    have he1 : e ∈ l0.ctl := he
    rw [hl0] at he1
    exact (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he1)
  refine ⟨hstartedT, hEnded, hPc, hDom, hstartDomT, ?_, ?_, ?_, hdurT, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩, hCapDist, hContent, hMarked, hAsked, hweakNT, hNoncesS,
    hweakKUT, hKeysUS, hweakKOT, hKeysOS, hTicket, ?_, ?_⟩
  · intro b cell hb
    exact hu.cells b cell (hcellsT b cell hb)
  · intro b b' cell cell' hb hb' hne hst hst'
    exact hu.disjoint b b' cell cell' (hcellsT b cell hb) (hcellsT b' cell' hb') hne hst hst'
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ ((l0.setRel rn val lb).next).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell (hcellsT b cell hb) hst
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨hlab0 r, ?_, ?_, hctl0⟩
      · show ((l0.setRel rn val lb).next).capLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.1
      · show ((l0.setRel rn val lb).next).msgLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.2.1
    · simp only [updAtOther _ _ hc']
      exact hu.labs c' r
  · refine ⟨?_, hRel6⟩
    intro c' r hr6'
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      exact hrel0 r hr6'
    · simp only [updAtOther _ _ hc']
      exact hu.rel.1 c' r hr6'
  · intro p hp
    have hp' : p ∈ (Step.apply u.ref st).received := hp
    rw [hfreceived] at hp'
    exact hu.received p hp'
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm

/-- Preservation by a failed allocation: the reference step is the identity, the control
    gains the empty handle at `k` and advances by one, and the phase bundle at the new
    state is supplied by the caller. -/
theorem inv_allocFailStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {k sizeR label kind
    purpose d w : Nat} {layout : Nat → Option (Nat × Nat)} {execFlag : Bool} {rd : Bool}
    (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hpcge : (u.ctl 0).pc ≤ ((l0.withCap k noCap).withCapLab k
      (joinLabel (l0.lab sizeR) l0.ctlLab)).pc)
    (hphase : PBigPhase ⟨Step.apply u.ref (.tick c d rd),
      upd u.ctl c ((l0.withCap k noCap).withCapLab k (joinLabel (l0.lab sizeR) l0.ctlLab)),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply u.ref (.tick c d rd),
      upd u.ctl c ((l0.withCap k noCap).withCapLab k (joinLabel (l0.lab sizeR) l0.ctlLab)),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hctlLab : l0.ctlLab = 0 := by
    rw [hl0]
    exact ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩, hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    exact hu.cells b cell hb
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ ((l0.withCap k noCap).withCapLab k
        (joinLabel (l0.lab sizeR) l0.ctlLab)).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell hb hst
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ((l0.withCap k noCap).withCapLab k (joinLabel (l0.lab sizeR) l0.ctlLab)).lab r = 0
        rw [hl0]
        exact (hu.labs 0 r).1
      · show ((l0.withCap k noCap).withCapLab k (joinLabel (l0.lab sizeR) l0.ctlLab)).capLab r = 0
        by_cases hr : r = k
        · show upd ((l0.withCap k noCap).capLab) k (joinLabel (l0.lab sizeR) l0.ctlLab) r = 0
          rw [hr, updAtSelf]
          have hlab0 : l0.lab sizeR = 0 := by
            rw [hl0]
            exact (hu.labs 0 sizeR).1
          rw [hlab0, hctlLab]
          exact joinLabel_zero_zero
        · show upd ((l0.withCap k noCap).capLab) k (joinLabel (l0.lab sizeR) l0.ctlLab) r = 0
          rw [updAtOther _ _ hr, hl0]
          exact (hu.labs 0 r).2.1
      · show ((l0.withCap k noCap).withCapLab k (joinLabel (l0.lab sizeR) l0.ctlLab)).msgLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.2.1
      · intro e he
        have he' : e ∈ (u.ctl 0).ctl := by
          have hmem : e ∈ ((l0.withCap k noCap).withCapLab k
              (joinLabel (l0.lab sizeR) l0.ctlLab)).ctl := he
          rw [hl0] at hmem
          exact atJoin_ctl_subset hmem
        exact (hu.labs 0 0).2.2.2 e he'
    · simp only [updAtOther _ _ hc']
      exact hu.labs c' r
  · refine ⟨?_, hRel6⟩
    intro c' r hr6
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      show ((l0.withCap k noCap).withCapLab k (joinLabel (l0.lab sizeR) l0.ctlLab)).rel r = false
      rw [hl0]
      exact hu.rel.1 0 r hr6
    · simp only [updAtOther _ _ hc']
      exact hu.rel.1 c' r hr6
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm

end Gabbro.Core.Goal.M1
