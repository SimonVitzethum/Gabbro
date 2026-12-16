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
  size constant, the allocation, the destination constant and the grant.
-/
/-- Act classification at program counter `70` of `p_big`: the page count `1` in register `3`. -/
theorem act_grant70 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 67)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[67]? = some (.const (.num 3) 1) := by
    rw [pBigS_grant (show (0 : Nat) < 4 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 67) = some (.const 3 1) := by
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
  · exact ctlLab_eq_zero_of_all_zero
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 68) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    (hpc : (u.ctl 0).pc = pBigBase + 68)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[68]? = some (.allocP (.num 1) (.num 9) (.num 3) 0 0) := by
    rw [pBigS_grant (show (1 : Nat) < 4 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 68) = some (.allocP 1 9 3 0 0) := by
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
  | allocPFail k st pages label purpose hfail =>
    exfalso
    obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
    have hfitB2 : (2 * hSuppL.length + 2) * 512 ≤ 2 ^ 64 := by
      have hlen8 : hSuppL.length ≤ pBigBase + 68 := hSuppLen.trans_eq hpc
      have hlen22 : 2 * hSuppL.length + 2 ≤ 150 := by
        calc 2 * hSuppL.length + 2 ≤ 2 * (pBigBase + 68) + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen8) 2
          _ ≤ 150 := by rw [pBigBase_eq]; try exact Nat.le_of_ble_eq_true rfl
      have hle1 : (2 * hSuppL.length + 2) * 512 ≤ 150 * 512 :=
        Nat.mul_le_mul hlen22 (le_refl 512)
      have hle2 : (150 : Nat) * 512 ≤ 256 * 512 :=
        Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl) (le_refl 512)
      have hle3 : (256 : Nat) * 512 ≤ 2 ^ 64 := by
        rw [show (256 : Nat) * 512 = 2 ^ 17 from rfl]
        exact Nat.pow_le_pow_right (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      exact le_trans hle1 (le_trans hle2 hle3)
    obtain ⟨baseB, halignB, hdisjB, hfreeB, hfitB, -⟩ :=
      allocBasis_exists (pw := h.pageWords) hSuppN
        (fun b cell hb hst => hSuppLive b cell hb hst) hSuppSz hfitB2 hu.durRegion
    rcases hfail with h0 | hnone
    · rw [hreg3] at h0
      cases h0
    · apply hnone
      refine ⟨baseB, halignB hpwdvd, ?_, hfreeB, ?_, ?_⟩
      · intro b cell hb hst
        rw [hsz]
        rcases hdisjB b cell hb hst with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (le_trans (Nat.add_le_add_left hple _) h1)
      · rw [hsz]
        exact le_trans (Nat.add_le_add_left hple _) hfitB
      · intro b n hb
        rw [hu.durRegion] at hb
        cases hb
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
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) 0 (kindOf 0) 0 d (rawLayout ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords)) false))
        (.tick 0 d rd), upd u.ctl 0 (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 69) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 69 = pBigBase + 9 ∨ pBigBase + 69 = pBigBase + 10))
          (fun b => hcells71 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 69 = pBigBase + 9 ∨ pBigBase + 69 = pBigBase + 10 ∨ pBigBase + 69 = pBigBase + 94))
          (fun b => hcells71 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            pBigBase + 69 = pBigBase + 94)
          (fun b => hcells71 b) hu.keysOnceWeak hu.keysOnceStrict
          (fun x _ hPx => by rw [hpc] at hPx; exact absurd (Nat.add_left_cancel hPx.2) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    have hres := inv_allocStep (kind := 0) (sizeR := 3) (k := 1) hu rfl rfl hszb rfl
      (Or.inl ⟨rfl, rfl⟩) (fun off hoff => by
        show (if off < ((((u.ctl 0).atJoin (elaborateText p_big))).reg 3 * h.pageWords) then some (0, 1) else none) = some (0, 1)
        rw [if_pos hoff]) rfl hdisj hfreebase hfit hphase
    refine ⟨pBigInv_set9 hres.1, ?_⟩
    intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    exact hres.2
/-- Act classification at program counter `72` of `p_big`: the destination constant. -/
theorem act_grant72 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 69)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[69]? = some (.const (.num 3) 1) := by
    rw [pBigS_grant (show (2 : Nat) < 4 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 69) = some (.const 3 1) := by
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
  · exact ctlLab_eq_zero_of_all_zero
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 70) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at program counter `73` of `p_big`: the grant. -/
theorem act_grant73 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 70)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[70]? = some (.grant (.num 1) (.num 3) none) := by
    rw [pBigS_grant (show (3 : Nat) < 4 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 70) = some (.grant 1 3 none) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable, hwrite, cellq, hcellq, hkindq, hpurpq, hsizeq⟩ := hcapdata
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 1 := hu.regVals.2.2.1 (by omega)
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  refine ⟨?_, ?_⟩
  · refine inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 71) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))))))))
    exact ⟨(((u.ctl 0).atJoin (elaborateText p_big))).reg 3,
      (((u.ctl 0).atJoin (elaborateText p_big))).cap 1, none, rfl, hreg3, rfl, husable⟩
/-- Act classification at the grant segment of `p_big`. -/
theorem act_grant {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 67 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 70)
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
    exact act_grant72 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant73 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
