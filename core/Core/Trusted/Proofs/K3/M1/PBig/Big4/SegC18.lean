module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC17
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp8
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the grant segment of `p_big` (addresses `70` to `73`): the
  size constant, the allocation, and the two destination constants.
-/
/-- Act classification at program counter `70` of `p_big`: the page count `1` in register `3`. -/
theorem act_grant70 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 94)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[94]? = some (.const (.num 3) 1) := by
    rw [pBigS_grant (show (0 : Nat) < 6 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 94) = some (.const 3 1) := by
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
  · refine pBigPhase_intro (q := pBigBase + 95) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at program counter `71` of `p_big`: the page allocation of one page, its status in
    register `9`. On hardware with a page of at most `512` words (row `304`) a page-aligned base is free, so the
    allocation succeeds. -/
theorem act_grant71 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 95)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[95]? = some (.allocP (.num 1) (.num 9) (.num 3) 0 0) := by
    rw [pBigS_grant (show (1 : Nat) < 6 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 95) = some (.allocP 1 9 3 0 0) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 1 := hu.regVals.2.2.1 (Or.inl hpc)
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
    have haF : ((upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))) 0).pc) = pBigBase + 96 := by
      rw [updAtSelf]
      exact hpcnewF.trans (by rw [hpc])
    have hlbF : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailF : PBigFailAt (pBigBase + 96)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro _
        refine Or.inl ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (0 % 2 ^ 64) 9 = 0
          rw [updAtSelf]
        · show upd ((((u.ctl 0).atJoin (elaborateText p_big))).cap) 1 noCap 1 = noCap
          rw [updAtSelf]
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
      · intro _
        exact Or.inl (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (0 % 2 ^ 64) 9 = 0
          rw [updAtSelf])
      · intro h
        exact absurd h (by intro hh; have h1 := haF ▸ hh; omega)
    have hphaseF : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 96) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnewF.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hreg3⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    have hpcgeF : (u.ctl 0).pc ≤ ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc := by omega
    refine ⟨inv_allocSFailStepGen (label := 0) (kind := 0) (purpose := 0) (layout := rawLayout (((((u.ctl 0).atJoin (elaborateText p_big)))).reg 3 * h.pageWords)) (execFlag := false) hu rfl rfl hpcgeF hlbF hphaseF, ?_⟩
    intro stt hstt
    simp only [Option.some.injEq] at hstt
    subst hstt
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    exact ⟨((((u.ctl 0).atJoin (elaborateText p_big)))).reg 3 * h.pageWords, 0, .data, 0, d, rawLayout (((((u.ctl 0).atJoin (elaborateText p_big)))).reg 3 * h.pageWords), false, rfl, by omega,
      rfl, rfl, fun off hoff => if_pos hoff, Or.inl ⟨rfl, rfl⟩⟩
  | allocP k st pages label purpose base hpos halign hdisj hfreebase hfit hdur =>
    have hcells71 : ∀ b, ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells b =
        upd u.ref.cells base (some {
          size := ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords), exec := false }) b := fun b => rfl
    have hnewcell71 : ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells
        base = some {
          size := ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords), exec := false } := by rw [hcells71, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have haS : ((upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))) 0).pc) = pBigBase + 96 := by
      rw [updAtSelf]
      exact hpcnew.trans (by rw [hpc])
    have hlbS : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailS : PBigFailAt (pBigBase + 96)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (1 % 2 ^ 64) 9 = 1
          rw [updAtSelf]
        · obtain ⟨cell71, hcell71⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells
              base = some cell := ⟨_, hnewcell71⟩
          have hcell71eq := Option.some.inj (hcell71.symm.trans hnewcell71)
          refine ⟨⟨?_, cell71, ?_, ?_, ?_⟩, rfl, cell71, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell71
          · exact congrArg Cell.state hcell71eq
          · exact (congrArg Cell.gen hcell71eq).symm
          · exact hcell71
          · exact congrArg Cell.kind hcell71eq
          · exact congrArg Cell.purpose hcell71eq
          · exact (by rw [congrArg Cell.size hcell71eq]; exact hszb)
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
      · intro _
        exact Or.inr (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 9 (1 % 2 ^ 64) 9 = 1
          rw [updAtSelf])
      · intro h
        exact absurd h (by intro hh; have h1 := haS ▸ hh; omega)
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))
        (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 9 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 96) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun _ => hreg3⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · refine ⟨?_, fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
        intro _
        obtain ⟨cell71, hcell71⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))).cells
            base = some cell := ⟨_, hnewcell71⟩
        have hcell71eq := Option.some.inj (hcell71.symm.trans hnewcell71)
        refine ⟨⟨?_, cell71, ?_, ?_, ?_⟩, rfl, cell71, ?_, ?_, ?_, ?_⟩
        · exact List.mem_cons_self
        · exact hcell71
        · exact congrArg Cell.state hcell71eq
        · exact (congrArg Cell.gen hcell71eq).symm
        · exact hcell71
        · exact congrArg Cell.kind hcell71eq
        · exact congrArg Cell.purpose hcell71eq
        · exact (by rw [congrArg Cell.size hcell71eq]; exact hszb)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 96 = pBigBase + 15 ∨ pBigBase + 96 = pBigBase + 16))
          (fun b => hcells71 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 96 = pBigBase + 15 ∨ pBigBase + 96 = pBigBase + 16 ∨ pBigBase + 96 = pBigBase + 133))
          (fun b => hcells71 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            pBigBase + 96 = pBigBase + 133)
          (fun b => hcells71 b) hu.keysOnceWeak hu.keysOnceStrict
          (fun x _ hPx => by rw [hpc] at hPx; exact absurd (Nat.add_left_cancel hPx.2) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    have hres := inv_allocSStepGen (kind := 0) (sizeR := 3) (k := 1) hu rfl rfl hszb rfl
      (Or.inl ⟨rfl, rfl⟩) (fun off hoff => by
        show (if off < ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) then some (0, 1) else none) = some (0, 1)
        rw [if_pos hoff]) rfl hdisj hfreebase hfit hlbS hphase
    refine ⟨hres.1, ?_⟩
    intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    exact hres.2
theorem act_grantBranch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 96)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[96]? = some (.branch (.num 9) (pBigBase + 98)) := by
    rw [pBigS_grant (show (2 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 96) =
      some (.branch 9 (pBigBase + 98)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 (pBigBase + 98)).pc = pBigBase + 98 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 98
      omega
    · refine pBigPhase_intro (q := pBigBase + 98) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by decide), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hu.regVals.2.2.1 (by omega)⟩
      · exact fun h => absurd h (by decide)
      · refine ⟨?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        intro _
        rcases hu.failCase.2.2.2.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · exact h2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by decide)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by decide)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  | branchNext r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hfailJ : PBigFailAt (pBigBase + 97)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by decide)
      · intro h
        exact absurd h (by decide)
      · intro h
        exact absurd h (by decide)
      · intro h
        exact absurd h (by decide)
      · intro h
        exact absurd h (by decide)
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.2.2.2.2.2.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have h01 : (0 : Nat) = 1 := hregn.symm.trans hreg1
          exact absurd h01 (by decide)
      · intro h
        exact absurd h (by decide)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by decide)
      · intro h
        exact absurd h (by decide)
      · intro _
        exact Or.inl hregn
      · intro _
        exact hregn
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · exact Nat.le_succ _
    · refine pBigPhase_intro (q := pBigBase + 97) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by decide), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun _ => hu.regVals.2.2.1 (by omega)⟩
      · exact fun h => absurd h (by decide)
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by decide)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by decide)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `29` of `p_big`: the jump past the alloc-free
    segment on allocation failure. -/
theorem act_grantJump {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 97)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[97]? = some (.jump (pBigBase + 100)) := by
    rw [pBigS_grant (show (3 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 97) =
      some (.jump (pBigBase + 100)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 100}).pc = pBigBase + 100 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 100
    omega
  · refine pBigPhase_intro (q := pBigBase + 100) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by decide), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · exact fun h => absurd h (by decide)
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
    · exact fun h => absurd h (by decide)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by decide)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `72` of `p_big`: the destination constant. -/
theorem act_grant72 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 98)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[98]? = some (.const (.num 3) 1) := by
    rw [pBigS_grant (show (4 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 98) = some (.const 3 1) := by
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
  · refine pBigPhase_intro (q := pBigBase + 99) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at program counter `73` of `p_big`: the final constant, register `3` set to `1` again. -/
theorem act_grant73 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 99)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[99]? = some (.const (.num 3) 1) := by
    rw [pBigS_grant (show (5 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 99) = some (.const 3 1) := by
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
  · refine pBigPhase_intro (q := pBigBase + 100) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at the grant segment of `p_big`. -/
theorem act_grant {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 94 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 99)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  obtain ⟨hpc1, hpc2⟩ := hpc
  rw [pBigBase_eq] at hpc1 hpc2
  interval_cases h : (u.ctl 0).pc
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant70 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant71 hM hu rfl h hinstr' hexec hpw
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grantBranch hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grantJump hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant72 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant73 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
