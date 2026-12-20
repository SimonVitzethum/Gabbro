module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp6

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Further preservation helpers for the later segments of `p_big` (assignment K3-W3,
  step 2): cell-state steps (`quarantine`, `revoke`), a domain switch, a `take`, the
  strictness transfer over a cell-state update, and preservation by a crash, which
  restarts every context at its entry.
-/

/-- A strictness clause transfers over a cell-state update at `loc0` to a non-live
    state, outside its old window: at `loc0` the new cell is not live, elsewhere it is
    the old cell. -/
theorem strict_map_transfer {α : Type} {cellsOld cellsNew : Nat → Option Cell} {loc0 : Nat}
    {ns : CellState} {l : List α} {loc gen : α → Nat} {pold pnew : α → Prop}
    (hcells : ∀ b, cellsNew b = upd cellsOld loc0
      ((cellsOld loc0).map fun cell => { cell with state := ns }) b)
    (hns : ns ≠ .live)
    (hold : ∀ x ∈ l, ∀ cell, cellsOld (loc x) = some cell →
      gen x < cell.gen ∨ cell.state ≠ .live ∨ pold x)
    (hpold : ∀ x ∈ l, ¬ pold x)
    {x : α} (hx : x ∈ l) {cell : Cell} (hcell : cellsNew (loc x) = some cell) :
    gen x < cell.gen ∨ cell.state ≠ .live ∨ pnew x := by
  rw [hcells] at hcell
  by_cases h1 : loc x = loc0
  · rw [h1, updAtSelf] at hcell
    cases hcv : cellsOld loc0 with
    | none =>
      rw [hcv] at hcell
      simp only [Option.map_none] at hcell
      cases hcell
    | some c0 =>
      rw [hcv] at hcell
      simp only [Option.map_some, Option.some.injEq] at hcell
      subst hcell
      exact Or.inr (Or.inl hns)
  · rw [updAtOther _ _ h1] at hcell
    rcases hold x hx cell hcell with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (hpold x hx h).elim

/-- Preservation by a step that sets the cell at a handle to the quarantined state
    (`quarantine`, `revoke`), the cell being live before: the control advances by one,
    and the phase bundle at the new state is supplied by the caller. -/
theorem inv_stateStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {st : Step} {k d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hpcge : (u.ctl 0).pc ≤ (l0.next).pc)
    (hcells : ∀ b, (Step.apply u.ref st).cells b = upd u.ref.cells (l0.cap k).loc
      ((u.ref.cells (l0.cap k).loc).map fun cell => { cell with state := .quarantined }) b)
    (hfstarted : (Step.apply u.ref st).started = u.ref.started)
    (hfstartDom : (Step.apply u.ref st).startDom = u.ref.startDom)
    (hfdur : (Step.apply u.ref st).durRegion = u.ref.durRegion)
    (hfnonces : (Step.apply u.ref st).noncesSeen = u.ref.noncesSeen)
    (hfkeysU : (Step.apply u.ref st).keysUsed = u.ref.keysUsed)
    (hfkeysO : (Step.apply u.ref st).keysOnce = u.ref.keysOnce)
    (hfreceived : (Step.apply u.ref st).received = u.ref.received)
    (hfdpend : (Step.apply u.ref st).devPending = u.ref.devPending)
    (hlive : ∃ c0, u.ref.cells (l0.cap k).loc = some c0 ∧ c0.state = .live)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref st) (.tick c d rd),
      upd u.ctl c (l0.next), upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩)
    (hfshape : (Step.apply u.ref st).shapeLab = u.ref.shapeLab := by rfl) :
    PBigInv ⟨Step.apply (Step.apply u.ref st) (.tick c d rd), upd u.ctl c (l0.next),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  obtain ⟨cl0, hcl0, hlivest⟩ := hlive
  have hne0 : cl0.state ≠ .freed := by
    rw [hlivest]
    intro h
    cases h
  have hweakN : ∀ x ∈ u.ref.noncesSeen, ∃ cell,
      (Step.apply u.ref st).cells x.1.1 = some cell ∧ x.1.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.noncesWeak x hx
    by_cases hx1 : x.1.1 = (l0.cap k).loc
    · rw [hx1] at hc0
      refine ⟨{ c0 with state := .quarantined }, ?_, hgen⟩
      rw [hcells, hx1, updAtSelf, hc0]
      rfl
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hweakKU : ∀ x ∈ u.ref.keysUsed, ∃ cell,
      (Step.apply u.ref st).cells x.1 = some cell ∧ x.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysUsedWeak x hx
    by_cases hx1 : x.1 = (l0.cap k).loc
    · rw [hx1] at hc0
      refine ⟨{ c0 with state := .quarantined }, ?_, hgen⟩
      rw [hcells, hx1, updAtSelf, hc0]
      rfl
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hweakKO : ∀ x ∈ u.ref.keysOnce, ∃ cell,
      (Step.apply u.ref st).cells x.1 = some cell ∧ x.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysOnceWeak x hx
    by_cases hx1 : x.1 = (l0.cap k).loc
    · rw [hx1] at hc0
      refine ⟨{ c0 with state := .quarantined }, ?_, hgen⟩
      rw [hcells, hx1, updAtSelf, hc0]
      rfl
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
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
  refine ⟨hstartedT, hEnded, hPc, hDom, hstartDomT, ?_, ?_, ?_, hdurT, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, ?_, hNoncesS, ?_, hKeysUS,
    ?_, hKeysOS, hTicket, ?_, ?_, hFail, hfshape.trans hu.shapeLab,
    by show (Step.apply u.ref st).devPending = []; rw [hfdpend]; exact hu.devPending⟩
  · intro b cell hb
    have hb' : (Step.apply u.ref st).cells b = some cell := hb
    rw [hcells] at hb'
    by_cases hb1 : b = (l0.cap k).loc
    · subst hb1
      rw [updAtSelf] at hb'
      cases hcv : u.ref.cells (l0.cap k).loc with
      | none =>
        rw [hcv] at hb'
        cases hb'
      | some c0 =>
        rw [hcv] at hb'
        simp only [Option.map_some, Option.some.injEq] at hb'
        subst hb'
        exact hu.cells _ c0 hcv
    · rw [updAtOther _ _ hb1] at hb'
      exact hu.cells b cell hb'
  · intro b b' cell cell' hb hb' hne hst hst'
    have hb1' : (Step.apply u.ref st).cells b = some cell := hb
    have hb2' : (Step.apply u.ref st).cells b' = some cell' := hb'
    rw [hcells] at hb1' hb2'
    by_cases hb1 : b = (l0.cap k).loc
    · subst hb1
      rw [updAtSelf] at hb1'
      rw [hcl0] at hb1'
      simp only [Option.map_some, Option.some.injEq] at hb1'
      subst hb1'
      by_cases hb2 : b' = (l0.cap k).loc
      · exact (hne (by rw [hb2])).elim
      · rw [updAtOther _ _ hb2] at hb2'
        exact hu.disjoint _ b' cl0 cell' hcl0 hb2' hne hne0 hst'
    · by_cases hb2 : b' = (l0.cap k).loc
      · subst hb2
        rw [updAtSelf] at hb2'
        rw [hcl0] at hb2'
        simp only [Option.map_some, Option.some.injEq] at hb2'
        subst hb2'
        rw [updAtOther _ _ hb1] at hb1'
        exact hu.disjoint b _ cell cl0 hb1' hcl0 hne hst hne0
      · rw [updAtOther _ _ hb1] at hb1'
        rw [updAtOther _ _ hb2] at hb2'
        exact hu.disjoint b b' cell cell' hb1' hb2' hne hst hst'
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ (l0.next).pc
      omega
    · intro b cell hb hst
      have hb' : (Step.apply u.ref st).cells b = some cell := hb
      rw [hcells] at hb'
      by_cases hb1 : b = (l0.cap k).loc
      · subst hb1
        rw [updAtSelf] at hb'
        rw [hcl0] at hb'
        simp only [Option.map_some, Option.some.injEq] at hb'
        subst hb'
        exact hSuppLive _ cl0 hcl0 hne0
      · rw [updAtOther _ _ hb1] at hb'
        exact hSuppLive b cell hb' hst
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
  · intro x hx
    have hx' : x ∈ (Step.apply u.ref st).noncesSeen := hx
    rw [hfnonces] at hx'
    exact hweakN x hx'
  · intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysUsed := hx
    rw [hfkeysU] at hx'
    exact hweakKU x hx'
  · intro x hx
    have hx' : x ∈ (Step.apply u.ref st).keysOnce := hx
    rw [hfkeysO] at hx'
    exact hweakKO x hx'
  · intro p hp
    have hp' : p ∈ (Step.apply u.ref st).received := hp
    rw [hfreceived] at hp'
    exact hu.received p hp'
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm

/-- Preservation by a domain switch: the control is cleared and advanced by one, the
    reference domain changes, and the phase bundle at the new state is supplied by the
    caller. -/
theorem inv_switchStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {domv d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hpcge : (u.ctl 0).pc ≤ l0.cleared.pc)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.switchDomain c domv l0.ctlLab)) (.tick c d rd),
      upd u.ctl c l0.cleared, upd u.uarch c w,
      u.timeline ++ [(c, (Step.apply u.ref (.switchDomain c domv l0.ctlLab)).dom c, d)]⟩) :
    PBigInv ⟨Step.apply (Step.apply u.ref (.switchDomain c domv l0.ctlLab)) (.tick c d rd),
      upd u.ctl c l0.cleared, upd u.uarch c w,
      u.timeline ++ [(c, (Step.apply u.ref (.switchDomain c domv l0.ctlLab)).dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail, by
      have hlab0 : l0.ctlLab = 0 :=
        ctlLab_eq_zero_of_all_zero (l := l0) (fun e he => (hu.labs 0 0).2.2.2 e (by
          rw [hl0] at he; exact (List.mem_filter.mp he).1))
      rw [show ((Step.apply (Step.apply u.ref (.switchDomain 0 domv l0.ctlLab))
          (.tick 0 d rd)).shapeLab) = u.ref.shapeLab ||| l0.ctlLab from rfl, hlab0,
        hu.shapeLab], hu.devPending⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    exact hu.cells b cell hb
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ l0.cleared.pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell hb hst
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro e he
      cases he
    · simp only [updAtOther _ _ hc']
      exact hu.labs c' r
  · refine ⟨?_, hRel6⟩
    intro c' r hr6
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      rfl
    · simp only [updAtOther _ _ hc']
      exact hu.rel.1 c' r hr6
  · intro m hm
    cases hm


end Gabbro.Core.Goal.M1
