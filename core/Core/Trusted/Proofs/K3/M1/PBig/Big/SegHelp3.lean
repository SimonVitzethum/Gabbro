module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp2
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp8
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp3a

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Preservation by a successful `allocS`/`allocP` of a cell of at most 512 words with
    status register `st` set to `1`: the allocation of `inv_allocStep`, then the status
    register is set with label `joinLabel (1 <<< 64) ctlLab`. The phase bundle at the
    post-set control and the stored-label fact are supplied by the caller. Also returns
    the step form of the alloc step. -/
theorem inv_allocSStepGen {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {st : Nat} {k sizeR label kind
    purpose base d w : Nat} {layout : Nat → Option (Nat × Nat)} {execFlag : Bool}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    {sz : Nat} (hsz : 0 < sz ∧ sz ≤ 512) (hlabel : label = 0)
    (hkind : (kindOf kind = .data ∧ purpose = 0) ∨ (kindOf kind = .key ∧ purpose = 3) ∨
      (kindOf kind = .nonce ∧ purpose = 0))
    (hlayout : ∀ off, off < sz → layout off = some (0, 1)) (hexec : execFlag = false)
    (hdisj : ∀ b cell0, u.ref.cells b = some cell0 → cell0.state ≠ .freed →
      b + cell0.size ≤ base ∨ base + sz ≤ b)
    (hfreebase : ∀ cell0, u.ref.cells base = some cell0 → cell0.state = .freed)
    (hfit : base + sz ≤ 2 ^ 64)
    (hlb : joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab = 0)
    (hphase : PBigPhase ⟨Step.apply (Step.apply u.ref
        (.alloc c base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab)))
        (.tick c d rd),
      upd u.ctl c (((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).set st 1
        (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩)
    (hsz9 : sizeR ≠ 9 := by decide) :
    PBigInv ⟨Step.apply (Step.apply u.ref
        (.alloc c base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab)))
        (.tick c d rd),
      upd u.ctl c (((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).set st 1
        (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)), upd u.uarch c w,
      u.timeline ++ [(c, u.ref.dom c, d)]⟩ ∧
    PBigForm u.ref (.alloc c base sz label (kindOf kind) purpose d layout
      execFlag (joinLabel (l0.lab sizeR) l0.ctlLab)) := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hcells : ∀ b, (Step.apply u.ref
      (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab))).cells b =
      upd u.ref.cells base (some
          { size := sz, owner := u.ref.dom 0,
            gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), label := label,
            kind := kindOf kind, purpose := purpose, state := .live, layout := layout,
            exec := execFlag }) b :=
    fun b => rfl
  have hctlLab : l0.ctlLab = 0 := by
    rw [hl0]
    exact ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hweakN : ∀ x ∈ u.ref.noncesSeen, ∃ cell,
      (Step.apply u.ref
        (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab))).cells
        x.1.1 = some cell ∧ x.1.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.noncesWeak x hx
    by_cases hx1 : x.1.1 = base
    · rw [hcells, hx1, updAtSelf]
      refine ⟨{
          size := sz, owner := u.ref.dom 0,
            gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), label := label,
            kind := kindOf kind, purpose := purpose, state := .live, layout := layout,
            exec := execFlag }, rfl, ?_⟩
      rw [hx1] at hc0
      cases hcv : u.ref.cells base with
      | none =>
        rw [hcv] at hc0
        cases hc0
      | some c1 =>
        have hc01 : c0 = c1 := Option.some.inj (hc0.symm.trans hcv)
        subst hc01
        simp only [hcv, Option.elim_some]
        omega
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hweakKU : ∀ x ∈ u.ref.keysUsed, ∃ cell,
      (Step.apply u.ref
        (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab))).cells
        x.1 = some cell ∧ x.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysUsedWeak x hx
    by_cases hx1 : x.1 = base
    · rw [hcells, hx1, updAtSelf]
      refine ⟨{
          size := sz, owner := u.ref.dom 0,
            gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), label := label,
            kind := kindOf kind, purpose := purpose, state := .live, layout := layout,
            exec := execFlag }, rfl, ?_⟩
      rw [hx1] at hc0
      cases hcv : u.ref.cells base with
      | none =>
        rw [hcv] at hc0
        cases hc0
      | some c1 =>
        have hc01 : c0 = c1 := Option.some.inj (hc0.symm.trans hcv)
        subst hc01
        simp only [hcv, Option.elim_some]
        omega
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hweakKO : ∀ x ∈ u.ref.keysOnce, ∃ cell,
      (Step.apply u.ref
        (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab))).cells
        x.1 = some cell ∧ x.2 ≤ cell.gen := by
    intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysOnceWeak x hx
    by_cases hx1 : x.1 = base
    · rw [hcells, hx1, updAtSelf]
      refine ⟨{
          size := sz, owner := u.ref.dom 0,
            gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), label := label,
            kind := kindOf kind, purpose := purpose, state := .live, layout := layout,
            exec := execFlag }, rfl, ?_⟩
      rw [hx1] at hc0
      cases hcv : u.ref.cells base with
      | none =>
        rw [hcv] at hc0
        cases hc0
      | some c1 =>
        have hc01 : c0 = c1 := Option.some.inj (hc0.symm.trans hcv)
        subst hc01
        simp only [hcv, Option.elim_some]
        omega
    · refine ⟨c0, ?_, hgen⟩
      rw [hcells, updAtOther _ _ hx1]
      exact hc0
  have hshp0 : joinLabel (l0.lab sizeR) l0.ctlLab = 0 := by
    have h1 : l0.lab sizeR = 0 := by
      rw [hl0]
      exact (hu.labs 0 sizeR).1
    exact joinLabel_eq_zero h1 hctlLab
  have hshape0 : (Step.apply (Step.apply u.ref
      (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag
        (joinLabel (l0.lab sizeR) l0.ctlLab))) (.tick 0 d rd)).shapeLab = 0 := by
    show u.ref.shapeLab ||| joinLabel (l0.lab sizeR) l0.ctlLab = 0
    rw [hu.shapeLab, hshp0, Nat.zero_or]
  refine ⟨⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, ?_, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩,
    ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, ?_, hNoncesS, ?_, hKeysUS,
    ?_, hKeysOS, hTicket, hu.received, ?_, hFail, hshape0, hu.devPending, ?_⟩, ?_⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    have hb' : (Step.apply u.ref
        (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab))).cells b =
        some cell := hb
    rw [hcells] at hb'
    by_cases hb1 : b = base
    · subst hb1
      rw [updAtSelf] at hb'
      simp only [Option.some.injEq] at hb'
      subst hb'
      refine ⟨hsz, hlabel, hexec, hlayout, ?_, hkind⟩
      exact hfit
    · rw [updAtOther _ _ hb1] at hb'
      exact hu.cells b cell hb'
  · intro b b' cell cell' hb hb' hne hst hst'
    have hb1' : (Step.apply u.ref
        (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab))).cells b =
        some cell := hb
    have hb2' : (Step.apply u.ref
        (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR)
          l0.ctlLab))).cells b' =
        some cell' := hb'
    rw [hcells] at hb1' hb2'
    by_cases hb1 : b = base
    · by_cases hb2 : b' = base
      · exact (hne (hb1.trans hb2.symm)).elim
      · subst hb1
        rw [updAtSelf] at hb1'
        rw [updAtOther _ _ hb2] at hb2'
        have hcs : cell.size = sz := by
          simp only [Option.some.injEq] at hb1'
          rw [← hb1']
        have hprem := hdisj b' cell' hb2' hst'
        rcases hprem with h | h
        · exact Or.inr h
        · exact Or.inl (by rw [hcs]; exact h)
    · by_cases hb2 : b' = base
      · subst hb2
        rw [updAtSelf] at hb2'
        rw [updAtOther _ _ hb1] at hb1'
        have hcs : cell'.size = sz := by
          simp only [Option.some.injEq] at hb2'
          rw [← hb2']
        have hprem := hdisj b cell hb1' hst
        rcases hprem with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [hcs]; exact h)
      · rw [updAtOther _ _ hb1] at hb1'
        rw [updAtOther _ _ hb2] at hb2'
        exact hu.disjoint b b' cell cell' hb1' hb2' hne hst hst'
  · refine ⟨(base, sz) :: hSuppL.filter (fun p => p.1 ≠ base), ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, hSuppN.filter _⟩
      intro hmem
      have h2 := (List.mem_filter.mp hmem).2
      rw [decide_eq_true_eq] at h2
      exact h2 rfl
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hsz
      · exact hSuppSz p (List.mem_filter.mp hp).1
    · have hflen : (hSuppL.filter (fun p => p.1 ≠ base)).length ≤ hSuppL.length :=
        List.length_filter_le _ _
      show ((base, sz) :: hSuppL.filter (fun p => p.1 ≠ base)).length ≤
        ((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).pc
      simp only [List.length_cons]
      have hpcnew : ((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).pc = l0.pc + 1 := rfl
      rw [hpcnew, hl0]
      have hatpc : ((u.ctl 0).atJoin code).pc = (u.ctl 0).pc := atJoin_fields.1
      rw [hatpc]
      omega
    · intro b cell hb hst
      have hb' : (Step.apply u.ref
          (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR)
            l0.ctlLab))).cells b =
          some cell := hb
      rw [hcells] at hb'
      by_cases hb1 : b = base
      · subst hb1
        rw [updAtSelf] at hb'
        simp only [Option.some.injEq] at hb'
        subst hb'
        exact List.mem_cons_self
      · rw [updAtOther _ _ hb1] at hb'
        have hcell := hu.cells b cell hb'
        have hmem := hSuppLive b cell hb' hst
        exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hmem, decide_eq_true hb1⟩)
  · intro c' r
    by_cases hc' : c' = 0
    · subst hc'
      simp only [updAtSelf]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show upd ((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab)
              u.ref.shapeLab)).lab st (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab) r = 0
        by_cases hr : r = st
        · rw [hr, updAtSelf]
          exact hlb
        · rw [updAtOther _ _ hr, hl0]
          exact (hu.labs 0 r).1
      · show ((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).capLab r = 0
        by_cases hr : r = k
        · show upd ((l0.withCap k ⟨base, (u.ref.cells base).elim 0
            (fun cell0 => cell0.gen + 1), true⟩).capLab) k
            (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab) r = 0
          rw [hr, updAtSelf]
          have hlab0 : l0.lab sizeR = 0 := by
            rw [hl0]
            exact (hu.labs 0 sizeR).1
          exact joinLabel_eq_zero (joinLabel_eq_zero hlab0 hctlLab) hu.shapeLab
        · show upd ((l0.withCap k ⟨base, (u.ref.cells base).elim 0
            (fun cell0 => cell0.gen + 1), true⟩).capLab) k
            (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab) r = 0
          rw [updAtOther _ _ hr, hl0]
          exact (hu.labs 0 r).2.1
      · show ((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).msgLab r = 0
        rw [hl0]
        exact (hu.labs 0 r).2.2.1
      · intro e he
        have he' : e ∈ (u.ctl 0).ctl := by
          have hmem : e ∈ ((l0.withCap k ⟨base, (u.ref.cells base).elim 0
              (fun cell0 => cell0.gen + 1), true⟩).withCapLab k
              (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).ctl := he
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
      show upd ((l0.withCap k ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
        true⟩).withCapLab k (joinLabel (joinLabel (l0.lab sizeR) l0.ctlLab) u.ref.shapeLab)).rel st false r = false
      by_cases hr : r = st
      · rw [hr, updAtSelf]
      · rw [updAtOther _ _ hr, hl0]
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
    have hb' : (Step.apply u.ref
        (.alloc 0 base sz label (kindOf kind) purpose d layout execFlag (joinLabel (l0.lab sizeR) l0.ctlLab))).cells b =
        some cell := hb
    rw [hcells] at hb'
    show (if b = base ∧ cell.gen =
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1) then 0
      else u.ref.creator b cell.gen) = 0
    by_cases hb1 : b = base
    · subst hb1
      rw [updAtSelf] at hb'
      simp only [Option.some.injEq] at hb'
      subst hb'
      rw [if_pos ⟨rfl, rfl⟩]
    · rw [updAtOther _ _ hb1] at hb'
      rw [if_neg (fun h => hb1 h.1)]
      exact hu.creator0 b cell hb'
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    refine ⟨base, sz, label, kindOf kind, purpose, d, layout, execFlag, joinLabel (l0.lab sizeR) l0.ctlLab, rfl,
      hsz, hlabel, hexec, hlayout, ?_, hkind, hdisj, hfreebase,
      hu.durRegion⟩
    exact hfit

end Gabbro.Core.Goal.M1