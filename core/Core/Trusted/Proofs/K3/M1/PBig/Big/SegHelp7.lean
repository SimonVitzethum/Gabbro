module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp5

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The remaining preservation helpers for the later segments of `p_big` (assignment
  K3-W3, step 2): preservation by a `take` and by a crash, which restarts every
  context at its entry.
-/

/-- Preservation by a `take`: no step is emitted, the message register `m` gains the
    newest received answer to the question in `q`, and the phase bundle at the new
    state is supplied by the caller. -/
theorem inv_takeStep {code : Code} {u : CSys} {c : Ctx} {l0 : Ctl} {m q d w : Nat}
    {rd : Bool} (hu : PBigInv u) (hc0 : c = 0) (hl0 : l0 = (u.ctl c).atJoin code)
    (hnew : ∀ mm, newestReceived u.ref 0 (l0.reg q) = some mm →
      mm.label = 0 ∧ mm.payload < 2 ^ 64)
    (hpcge : (u.ctl 0).pc ≤ ({ l0 with
      msg := upd l0.msg m (newestReceived u.ref c (l0.reg q)),
      msgLab := upd l0.msgLab m (joinLabel (joinLabel (l0.lab q)
        ((newestReceived u.ref c (l0.reg q)).elim 0 Msg.label)) l0.ctlLab),
      taken := upd l0.taken m u.ref.received.length, pc := l0.pc + 1 }).pc)
    (hphase : PBigPhase ⟨Step.apply u.ref (.tick c d rd),
      upd u.ctl c { l0 with
        msg := upd l0.msg m (newestReceived u.ref c (l0.reg q)),
        msgLab := upd l0.msgLab m (joinLabel (joinLabel (l0.lab q)
          ((newestReceived u.ref c (l0.reg q)).elim 0 Msg.label)) l0.ctlLab),
        taken := upd l0.taken m u.ref.received.length, pc := l0.pc + 1 },
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩)
    (hq9 : q ≠ 9 := by decide) :
    PBigInv ⟨Step.apply u.ref (.tick c d rd),
      upd u.ctl c { l0 with
        msg := upd l0.msg m (newestReceived u.ref c (l0.reg q)),
        msgLab := upd l0.msgLab m (joinLabel (joinLabel (l0.lab q)
          ((newestReceived u.ref c (l0.reg q)).elim 0 Msg.label)) l0.ctlLab),
        taken := upd l0.taken m u.ref.received.length, pc := l0.pc + 1 },
      upd u.uarch c w, u.timeline ++ [(c, u.ref.dom c, d)]⟩ := by
  subst hc0
  obtain ⟨hEnded, hPc, hDom, hReg0a, hReg0b, hReg0c, hRegVals, hReg5, hCap1, hCapKey, hCap4, hCap2,
    hCap3, hCapDist, hContent, hMarked, hAsked, hRel6, hNoncesS, hKeysUS, hKeysOS,
    hTicket, hFail⟩ := hphase
  obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
  have hctlLab : l0.ctlLab = 0 := by
    rw [hl0]
    exact ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  refine ⟨?_, hEnded, hPc, hDom, hu.startDom, ?_, hu.disjoint, ?_, hu.durRegion, ?_, ?_,
    ⟨hReg0a, hReg0b, hReg0c⟩, ⟨hRegVals.1, hRegVals.2.1, hRegVals.2.2, hReg5⟩, ⟨hCap1, hCapKey, hCap4, hCap2, hCap3⟩,
    hCapDist, hContent, hMarked, hAsked, hu.noncesWeak, hNoncesS,
    hu.keysUsedWeak, hKeysUS, hu.keysOnceWeak, hKeysOS, hTicket, hu.received, ?_, hFail, by exact hu.shapeLab, hu.devPending, hu.creator0⟩
  · intro c'
    exact hu.started c'
  · intro b cell hb
    exact hu.cells b cell hb
  · refine ⟨hSuppL, hSuppN, hSuppSz, ?_, ?_⟩
    · show hSuppL.length ≤ ({ l0 with
        msg := upd l0.msg m (newestReceived u.ref 0 (l0.reg q)),
        msgLab := upd l0.msgLab m (joinLabel (joinLabel (l0.lab q)
          ((newestReceived u.ref 0 (l0.reg q)).elim 0 Msg.label)) l0.ctlLab),
        taken := upd l0.taken m u.ref.received.length, pc := l0.pc + 1 }).pc
      omega
    · intro b cell hb hst
      exact hSuppLive b cell hb hst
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
      · by_cases hr : r = m
        · show upd l0.msgLab m (joinLabel (joinLabel (l0.lab q)
            ((newestReceived u.ref 0 (l0.reg q)).elim 0 Msg.label)) l0.ctlLab) r = 0
          rw [hr, updAtSelf]
          have hlab0 : l0.lab q = 0 := by
            rw [hl0]
            exact (hu.labs 0 q).1
          have hlabmsg : ((newestReceived u.ref 0 (l0.reg q)).elim 0 Msg.label) = 0 := by
            cases hnr : newestReceived u.ref 0 (l0.reg q) with
            | none => rfl
            | some mm => exact (hnew mm hnr).1
          exact joinLabel_eq_zero (joinLabel_eq_zero hlab0 hlabmsg) hctlLab
        · show upd l0.msgLab m (joinLabel (joinLabel (l0.lab q)
            ((newestReceived u.ref 0 (l0.reg q)).elim 0 Msg.label)) l0.ctlLab) r = 0
          rw [updAtOther _ _ hr, hl0]
          exact (hu.labs 0 r).2.2.1
      · intro e he
        have he' : e ∈ l0.ctl := he
        rw [hl0] at he'
        exact (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he')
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
  · intro mm hm
    by_cases hm1 : m = 1
    · subst hm1
      have hm' : upd l0.msg 1 (newestReceived u.ref 0 (l0.reg q)) 1 = some mm := hm
      rw [updAtSelf] at hm'
      exact hnew mm hm'
    · have hm' : l0.msg 1 = some mm := by
        have h1 : upd l0.msg m (newestReceived u.ref 0 (l0.reg q)) 1 = some mm := hm
        rw [updAtOther _ _ (fun h => hm1 h.symm)] at h1
        exact h1
      apply hu.msgFacts mm
      rw [hl0] at hm'
      exact hm'

/-- Preservation by a crash: every context restarts at its entry (program counter `3`
    for `p_big`), every cell is freed, and the invariant at `3` is re-established. -/
theorem inv_crash {u : CSys}
    (hu : PBigInv u) (hentry : ∀ c, (Ctl.init (elaborateText p_big) c).pc = pBigBase) :
    PBigInv ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_big), u.uarch,
      u.timeline⟩ := by
  have hcells : ∀ b, (Step.apply u.ref .crash).cells b =
      (u.ref.cells b).map fun cell => { cell with state := .freed } := fun b => rfl
  have hfreed : ∀ b cell, (Step.apply u.ref .crash).cells b = some cell →
      ∃ c0, u.ref.cells b = some c0 ∧ cell = { c0 with state := .freed } := by
    intro b cell hb
    rw [hcells] at hb
    cases hcv : u.ref.cells b with
    | none =>
      rw [hcv] at hb
      cases hb
    | some c0 =>
      rw [hcv] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      exact ⟨c0, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hu.startDom, ?_, ?_, ?_, hu.durRegion, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c'
    rfl
  · refine ⟨fun c _ => rfl, fun _ => rfl, ?_⟩
    intro h
    cases h
  · refine ⟨?_, ?_, ?_⟩
    · rw [hentry 0]
    · rw [hentry 0]
      omega
    · intro c' _
      exact hentry c'
  · intro c'
    show (Step.apply u.ref .crash).dom c' =
      if c' = 0 then (if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 141 then 0
        else if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 142 then 1 else 0) else 0
    show u.ref.startDom c' =
      if c' = 0 then (if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 141 then 0
        else if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 142 then 1 else 0) else 0
    rw [hentry 0, hu.startDom c']
    by_cases hc' : c' = 0
    · subst hc'
      simp only [show (pBigBase ≤ pBigBase + 141) by omega, ↓reduceIte]
    · simp only [hc', ↓reduceIte]
  · intro b cell hb
    obtain ⟨c0, hc0, rfl⟩ := hfreed b cell hb
    exact hu.cells b c0 hc0
  · intro b b' cell cell' hb hb' hne hst _
    obtain ⟨c0, -, rfl⟩ := hfreed b cell hb
    exact (hst rfl).elim
  · refine ⟨[], List.nodup_nil, ?_, Nat.zero_le _, ?_⟩
    · intro p hp
      cases hp
    · intro b cell hb hst
      obtain ⟨c0, -, rfl⟩ := hfreed b cell hb
      exact (hst rfl).elim
  · intro c' r
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro e he
    cases he
  · refine ⟨?_, ?_⟩
    · intro c' r _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_⟩
    · intro _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro _
      rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · intro h
    rw [hentry 0] at h
    exact absurd h (by omega)
  · intro _
    show (Step.apply u.ref .crash).askedBy.count (0, 0) = 0
    exact List.count_nil
  · intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.noncesWeak x hx
    refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
    rw [hcells, hc0]
    rfl
  · intro x hx cell hcell
    obtain ⟨c0, -, rfl⟩ := hfreed x.1.1 cell hcell
    exact Or.inr (Or.inl (fun h => by cases h))
  · intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysUsedWeak x hx
    refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
    rw [hcells, hc0]
    rfl
  · intro x hx cell hcell
    obtain ⟨c0, -, rfl⟩ := hfreed x.1 cell hcell
    exact Or.inr (Or.inl (fun h => by cases h))
  · intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysOnceWeak x hx
    refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
    rw [hcells, hc0]
    rfl
  · intro x hx cell hcell
    obtain ⟨c0, -, rfl⟩ := hfreed x.1 cell hcell
    exact Or.inr (Or.inl (fun h => by cases h))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      rfl
    · intro _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro _
      rfl
  · intro p hp
    cases hp
  · intro m hm
    cases hm
  · unfold PBigFailAt
    rw [hentry 0]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h.1 (by omega),
      fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · exact hu.shapeLab

  · rfl
  · intro b cell hb
    obtain ⟨c0, hc0, rfl⟩ := hfreed b cell hb
    exact hu.creator0 b c0 hc0
end Gabbro.Core.Goal.M1
