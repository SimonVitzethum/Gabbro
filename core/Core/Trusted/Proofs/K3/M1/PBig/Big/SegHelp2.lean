module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelpPhase

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Preservation by the nonce-carrying `crypto` of the cryptographic segment (program
    counter `11`): the key and nonce handles are `1` and `2`, the purpose is `3`, no
    algorithm is cited, and the phase bundle at the new state is supplied by the caller.
    Also returns the step form of the emitted crypto step. -/
theorem inv_cryptoStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hpc11 : (u.ctl 0).pc = pBigBase + 14) (hpcge : (u.ctl 0).pc ≤ (l0.next).pc)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref
        (.crypto c (l0.cap 1) (some ((l0.cap 2).loc)) 3 none d)) (.tick c d rd),
      upd u.ctl c (l0.next), upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply (Step.apply u.ref
        (.crypto c (l0.cap 1) (some ((l0.cap 2).loc)) 3 none d)) (.tick c d rd),
      upd u.ctl c (l0.next), upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ ∧
    PBigForm u.ref (.crypto c (l0.cap 1) (some ((l0.cap 2).loc)) 3 none d) := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hcapEq : ∀ r, (l0.cap r) = ((u.ctl 0).cap r) := by
    intro r
    rw [hl0]
    exact congrFun atJoin_fields.2.2.2.2.1 r
  have hcapkey := hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
  have hcapnonce := hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨⟨-, cellk, hcellk, hlivek, hgenk⟩, -, cellk2, hcellk2, hkindk, hpurpk, hsizek⟩ := hcapkey
  obtain ⟨husableN, -, celln, hcelln, hkindn, -, hsizen⟩ := hcapnonce
  have hcellkk : cellk2 = cellk := Option.some.inj (hcellk2.symm.trans hcellk)
  rw [hcellkk] at hcellk2 hkindk hpurpk hsizek
  have hfresh : (((l0.cap 1).loc, (l0.cap 1).gen), u.ref.word ((l0.cap 2).loc)) ∉
      u.ref.noncesSeen := by
    intro hmem
    rw [hcapEq 1] at hmem
    have hns := hu.noncesStrict _ hmem cellk hcellk
    rcases hns with hlt | hne | ⟨-, hpc⟩
    · change ((u.ctl 0).cap 1).gen < cellk.gen at hlt
      omega
    · exact hne hlivek
    · omega
  have hkeyonce : ((l0.cap 1).loc, (l0.cap 1).gen) ∉ u.ref.keysOnce := by
    intro hmem
    rw [hcapEq 1] at hmem
    have hns := hu.keysOnceStrict _ hmem cellk hcellk
    rcases hns with hlt | hne | ⟨-, hpc⟩
    · change ((u.ctl 0).cap 1).gen < cellk.gen at hlt
      omega
    · exact hne hlivek
    · omega
  refine ⟨⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, ?_, hNoncesS, ?_, hKeysUS,
    hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail, by exact hu.shapeLab, hu.devPending, ?_⟩, ?_⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    exact hu.cells b cell hb
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ (l0.next).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell hb hst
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
    have hx' : x ∈ (((l0.cap 1).loc, (l0.cap 1).gen), u.ref.word ((l0.cap 2).loc)) ::
        u.ref.noncesSeen := hx
    simp only [List.mem_cons] at hx'
    rcases hx' with rfl | hxold
    · refine ⟨cellk, ?_, ?_⟩
      · rw [hcapEq 1]
        exact hcellk
      · rw [hcapEq 1, hgenk]
    · exact hu.noncesWeak x hxold
  · intro x hx
    have hx' : x ∈ ((l0.cap 1).loc, (l0.cap 1).gen) :: u.ref.keysUsed := hx
    simp only [List.mem_cons] at hx'
    rcases hx' with rfl | hxold
    · refine ⟨cellk, ?_, ?_⟩
      · rw [hcapEq 1]
        exact hcellk
      · rw [hcapEq 1, hgenk]
    · exact hu.keysUsedWeak x hxold
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm
  · intro b cell hb
    exact hu.creator0 b cell hb
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))
    refine ⟨l0.cap 1, (l0.cap 2).loc, 3, none, d, cellk, celln, (u.ctl 0).cap 2, rfl, rfl, rfl,
      ?_, ?_, hkindk, hpurpk, hsizek, ?_, hkindn, hsizen, ?_, ?_, ?_, ?_⟩
    · rw [hcapEq 1]
      exact (hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)).1
    · rw [hcapEq 1]
      exact hcellk
    · rw [hcapEq 2]
      exact hcelln
    · exact husableN
    · rw [hcapEq 2]
    · exact hfresh
    · exact hkeyonce


/-- Preservation by a `free`: the cell at the handle becomes freed and the handle leaves
    the held list; every other cell, generation and list is unchanged, the control
    advances by one, and the phase bundle at the new state is supplied by the caller. -/
theorem inv_freeStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {k d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hpcge : (u.ctl 0).pc ≤ (l0.next).pc)
    (hcell : ∃ cell, u.ref.cells (l0.cap k).loc = some cell ∧ cell.gen = (l0.cap k).gen ∧
      cell.state ≠ .freed)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.free c (l0.cap k) d
      (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))) (.tick c d rd),
      upd u.ctl c (l0.next), upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply (Step.apply u.ref (.free c (l0.cap k) d
      (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))) (.tick c d rd),
      upd u.ctl c (l0.next), upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hcells : ∀ b, (Step.apply u.ref (.free 0 (l0.cap k) d
    (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells b =
      upd u.ref.cells (l0.cap k).loc
        ((u.ref.cells (l0.cap k).loc).map fun cell => { cell with state := .freed }) b :=
    fun b => rfl
  have hweakN : ∀ x ∈ u.ref.noncesSeen, ∃ cell,
      (Step.apply u.ref (.free 0 (l0.cap k) d
        (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells x.1.1 = some cell ∧
        x.1.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.noncesWeak x hx
    by_cases hx1 : x.1.1 = (l0.cap k).loc
    · rw [hx1] at hc0
      refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
      rw [hcells, hx1, updAtSelf, hc0]
      rfl
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hweakKU : ∀ x ∈ u.ref.keysUsed, ∃ cell,
      (Step.apply u.ref (.free 0 (l0.cap k) d
        (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysUsedWeak x hx
    by_cases hx1 : x.1 = (l0.cap k).loc
    · rw [hx1] at hc0
      refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
      rw [hcells, hx1, updAtSelf, hc0]
      rfl
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hweakKO : ∀ x ∈ u.ref.keysOnce, ∃ cell,
      (Step.apply u.ref (.free 0 (l0.cap k) d
        (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells x.1 = some cell ∧
        x.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysOnceWeak x hx
    by_cases hx1 : x.1 = (l0.cap k).loc
    · rw [hx1] at hc0
      refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
      rw [hcells, hx1, updAtSelf, hc0]
      rfl
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hctlLab : l0.ctlLab = 0 := by
    rw [hl0]
    exact ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hshp0 : joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab = 0 := by
    have hcell0 : cellLabel u.ref (l0.cap k) = 0 := by
      obtain ⟨cell, hcellEq, hgenEq, hneEq⟩ := hcell
      show (match u.ref.cells (l0.cap k).loc with
        | some cell => if cell.gen = (l0.cap k).gen ∧ cell.state ≠ .freed then cell.label
          else 1 <<< 64
        | none => 1 <<< 64) = 0
      rw [hcellEq]
      dsimp only
      rw [if_pos ⟨hgenEq, hneEq⟩]
      exact (hu.cells _ cell hcellEq).2.1
    have hcap0 : l0.capLab k = 0 := by
      rw [hl0]
      exact (hu.labs 0 k).2.1
    exact joinLabel_eq_zero (joinLabel_eq_zero hcell0 hcap0) hctlLab
  have hshape0 : (Step.apply (Step.apply u.ref
      (.free 0 (l0.cap k) d (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k))
        l0.ctlLab))) (.tick 0 d rd)).shapeLab = 0 := by
    show u.ref.shapeLab ||| joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k))
        l0.ctlLab = 0
    rw [hu.shapeLab, hshp0, Nat.zero_or]
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, ?_, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, ?_, hNoncesS, ?_, hKeysUS,
    ?_, hKeysOS, hTicket, hu.received, ?_, hFail, hshape0, hu.devPending, ?_⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    have hb' : (Step.apply u.ref (.free 0 (l0.cap k) d
      (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells b = some cell := hb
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
    have hb1' : (Step.apply u.ref (.free 0 (l0.cap k) d
      (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells b = some cell := hb
    have hb2' : (Step.apply u.ref (.free 0 (l0.cap k) d
      (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells b' = some cell' := hb'
    rw [hcells] at hb1' hb2'
    by_cases hb1 : b = (l0.cap k).loc
    · subst hb1
      rw [updAtSelf] at hb1'
      cases hcv : u.ref.cells (l0.cap k).loc with
      | none =>
        rw [hcv] at hb1'
        cases hb1'
      | some c0 =>
        rw [hcv] at hb1'
        simp only [Option.map_some, Option.some.injEq] at hb1'
        subst hb1'
        exact (hst rfl).elim
    · by_cases hb2 : b' = (l0.cap k).loc
      · subst hb2
        rw [updAtSelf] at hb2'
        cases hcv : u.ref.cells (l0.cap k).loc with
        | none =>
          rw [hcv] at hb2'
          cases hb2'
        | some c0 =>
          rw [hcv] at hb2'
          simp only [Option.map_some, Option.some.injEq] at hb2'
          subst hb2'
          exact (hst' rfl).elim
      · rw [updAtOther _ _ hb1] at hb1'
        rw [updAtOther _ _ hb2] at hb2'
        exact hu.disjoint b b' cell cell' hb1' hb2' hne hst hst'
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ (l0.next).pc
      omega
    · intro b cell hb hst
      have hb' : (Step.apply u.ref (.free 0 (l0.cap k) d
        (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells b = some cell := hb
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
          exact (hst rfl).elim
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
    exact hweakN x hx
  · intro x hx
    exact hweakKU x hx
  · intro x hx
    exact hweakKO x hx
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm



  · intro b cell hb
    have hb' : (Step.apply u.ref (.free 0 (l0.cap k) d
      (joinLabel (joinLabel (cellLabel u.ref (l0.cap k)) (l0.capLab k)) l0.ctlLab))).cells b =
        some cell := hb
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
        exact hu.creator0 _ c0 hcv
    · rw [updAtOther _ _ hb1] at hb'
      exact hu.creator0 b cell hb'

/-- Preservation by a `wrap`: the reference step is the identity, the control advances by
    one, and the phase bundle at the new state is supplied by the segment lemma. -/
theorem inv_wrapStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {key dest : Cap}
    {d w : Nat} {rd : Bool} (hu : PBigInv u) (hc0 : c = 0)
    (hl0 : l0 = (u.ctl c).atJoin code) (hpcge : (u.ctl 0).pc ≤ (l0.next).pc)
    (hphase : PBigPhase ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c (l0.next),
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩) :
    PBigInv ⟨Step.apply u.ref (.tick c d rd), upd u.ctl c (l0.next), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail, by exact hu.shapeLab, hu.devPending, hu.creator0⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    exact hu.cells b cell hb
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ (l0.next).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell hb hst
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
  · intro m hm
    apply hu.msgFacts m
    rw [hl0] at hm
    exact hm


end Gabbro.Core.Goal.M1
