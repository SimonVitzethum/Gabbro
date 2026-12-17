module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC18
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the share segment of `p_big` (addresses `74` to `78`): the
  size constant, the allocation, and the destination constants.
-/
/-- Act classification at program counter `74` of `p_big`: the page count `1` in register `3`. -/
theorem act_share74 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 100)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[100]? = some (.const (.num 3) 1) := by
    rw [pBigS_share (show (0 : Nat) < 7 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 100) = some (.const 3 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 101) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), ?_⟩
      intro _
      show ((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.reg 3 = 1
      change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 3 (1 % 2 ^ 64) 3 = 1
      rw [updAtSelf]
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
/-- Act classification at program counter `75` of `p_big`: the page allocation of one page, its status in
    register `9`. On hardware with a page of at most `512` words (row `304`) a page-aligned base is free, so the
    allocation succeeds. -/
theorem act_share75 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 101)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[101]? = some (.allocP (.num 1) (.num 9) (.num 3) 0 0) := by
    rw [pBigS_share (show (1 : Nat) < 7 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 101) = some (.allocP 1 9 3 0 0) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 1 :=
    hu.regVals.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
  obtain ⟨⟨kp, hkp⟩, hple⟩ := hpw
  have hpw0 : 0 < h.pageWords := by
    rw [hkp]
    exact Nat.pow_pos (by decide)
  have hk9 : kp ≤ 9 := by
    have h29 : 2 ^ kp ≤ 2 ^ 9 := by
      rw [← hkp]
      exact hple
    exact (Nat.pow_le_pow_iff_right (by omega)).mp h29
  have hpwdvd : 512 % h.pageWords = 0 := by
    rw [hkp]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk9)
  have hsz : ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) = h.pageWords := by
    rw [hreg3, Nat.one_mul]
  have hszb : 0 < ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) ≤ 512 := by
    rw [hsz]
    exact ⟨hpw0, hple⟩
  cases hexec with
  | allocPFail k st pages label purpose =>
    have hpcnewF : ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc = (u.ctl 0).pc + 1 := rfl
    have hlbF : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailF : PBigFailAt (pBigBase + 102)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inl ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (0 % 2 ^ 64) 9 = 0
          rw [updAtSelf]
        · show upd ((((u.ctl 0).atJoin (elaborateText p_big))).cap) 1 noCap 1 = noCap
          rw [updAtSelf]
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        exact Or.inl (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (0 % 2 ^ 64) 9 = 0
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
    have hphaseF : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 102) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnewF.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    have hpcgeF : (u.ctl 0).pc ≤ ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc := by omega
    refine ⟨inv_allocSFailStepGen (label := 0) (kind := 0) (purpose := 0) (layout := rawLayout (((((u.ctl 0).atJoin (elaborateText p_big)))).reg 3 * h.pageWords)) (execFlag := false) hu rfl rfl hpcgeF hlbF hphaseF, ?_⟩
    intro stt hstt
    simp only [Option.some.injEq] at hstt
    subst hstt
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    exact ⟨((((u.ctl 0).atJoin (elaborateText p_big)))).reg 3 * h.pageWords, 0, .data, 0, d, rawLayout (((((u.ctl 0).atJoin (elaborateText p_big)))).reg 3 * h.pageWords), false, rfl, by omega,
      rfl, rfl, fun off hoff => if_pos hoff, Or.inl ⟨rfl, rfl⟩⟩
  | allocP k st pages label purpose base hpos halign hdisj hfreebase hfit hdur =>
    have hcells75 : ∀ b, ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells b =
        upd u.ref.cells base (some {
          size := ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords), exec := false }) b := fun b => rfl
    have hnewcell75 : ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells
        base = some {
          size := ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords), exec := false } := by rw [hcells75, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hlbS : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailS : PBigFailAt (pBigBase + 102)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (1 % 2 ^ 64) 9 = 1
          rw [updAtSelf]
        · obtain ⟨cell75, hcell75⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells
              base = some cell := ⟨_, hnewcell75⟩
          have hcell75eq := Option.some.inj (hcell75.symm.trans hnewcell75)
          refine ⟨⟨?_, cell75, ?_, ?_, ?_⟩, rfl, cell75, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell75
          · exact congrArg Cell.state hcell75eq
          · exact (congrArg Cell.gen hcell75eq).symm
          · exact hcell75
          · exact congrArg Cell.kind hcell75eq
          · exact congrArg Cell.purpose hcell75eq
          · exact (by rw [congrArg Cell.size hcell75eq]; exact hszb)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        exact Or.inr (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (1 % 2 ^ 64) 9 = 1
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))
        (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 102) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun _ => hreg3⟩
      · exact fun h => absurd h (by omega)
      · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        intro _
        obtain ⟨cell75, hcell75⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells
            base = some cell := ⟨_, hnewcell75⟩
        have hcell75eq := Option.some.inj (hcell75.symm.trans hnewcell75)
        refine ⟨⟨?_, cell75, ?_, ?_, ?_⟩, rfl, cell75, ?_, ?_, ?_, ?_⟩
        · exact List.mem_cons_self
        · exact hcell75
        · exact congrArg Cell.state hcell75eq
        · exact (congrArg Cell.gen hcell75eq).symm
        · exact hcell75
        · exact congrArg Cell.kind hcell75eq
        · exact congrArg Cell.purpose hcell75eq
        · exact (by rw [congrArg Cell.size hcell75eq]; exact hszb)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 102 = pBigBase + 15 ∨ pBigBase + 102 = pBigBase + 16))
          (fun b => hcells75 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 102 = pBigBase + 15 ∨ pBigBase + 102 = pBigBase + 16 ∨ pBigBase + 102 = pBigBase + 133))
          (fun b => hcells75 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            pBigBase + 102 = pBigBase + 133)
          (fun b => hcells75 b) hu.keysOnceWeak hu.keysOnceStrict
          (fun x _ hPx => by rw [hpc] at hPx; exact absurd (Nat.add_left_cancel hPx.2) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    have hres := inv_allocSStepGen (kind := 0) (sizeR := 3) (k := 1) hu rfl rfl hszb rfl
      (Or.inl ⟨rfl, rfl⟩) (fun off hoff => by
        show (if off < ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) then some (0, 1) else none) = some (0, 1)
        rw [if_pos hoff]) rfl hdisj hfreebase hfit hlbS hphase
    refine ⟨hres.1, ?_⟩
    intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    exact hres.2
theorem act_shareBranch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 102)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[102]? = some (.branch (.num 9) (pBigBase + 104)) := by
    rw [pBigS_share (show (2 : Nat) < 7 by omega)]
    simp only [pBigShareSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 102) =
      some (.branch 9 (pBigBase + 104)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 (pBigBase + 104)).pc = pBigBase + 104 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 104
      omega
    · refine pBigPhase_intro (q := pBigBase + 104) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun _ => hu.regVals.2.2.1 (by omega)⟩
      · exact fun h => absurd h (by omega)
      · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        intro _
        rcases hu.failCase.2.2.2.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · exact h2
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  | branchNext r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hfailJ : PBigFailAt (pBigBase + 103)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.2.2.2.2.2.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have h01 : (0 : Nat) = 1 := hregn.symm.trans hreg1
          exact absurd h01 (by decide)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        exact Or.inl hregn
      · intro _
        exact hregn
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · exact Nat.le_succ _
    · refine pBigPhase_intro (q := pBigBase + 103) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `29` of `p_big`: the jump past the alloc-free
    segment on allocation failure. -/
/-- Act classification at program counter `29` of `p_big`: the jump past the alloc-free
    segment on allocation failure. -/
theorem act_shareJump {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 103)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[103]? = some (.jump (pBigBase + 107)) := by
    rw [pBigS_share (show (3 : Nat) < 7 by omega)]
    simp only [pBigShareSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 103) =
      some (.jump (pBigBase + 107)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 107}).pc = pBigBase + 107 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 107
    omega
  · refine pBigPhase_intro (q := pBigBase + 107) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `76` of `p_big`: the destination constant. -/
theorem act_share76 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 104)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[104]? = some (.const (.num 3) 1) := by
    rw [pBigS_share (show (4 : Nat) < 7 by omega)]
    simp only [pBigShareSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 104) = some (.const 3 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 105) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), ?_⟩
      intro _
      show ((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.reg 3 = 1
      change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 3 (1 % 2 ^ 64) 3 = 1
      rw [updAtSelf]
    · exact fun h => absurd h (by omega)
    · exact ⟨fun _ => hu.capLive1.1 (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
end Gabbro.Core.Goal.M1
