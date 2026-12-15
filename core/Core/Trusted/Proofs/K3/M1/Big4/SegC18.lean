module
public import Core.Trusted.Proofs.K3.M1.Big4.SegC17
public import Core.Trusted.Proofs.K3.M1.Big.AllocBasis
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the grant segment of `p_big` (addresses `70` to `73`): the
  size constant, the allocation, the destination constant and the grant.
-/
/-- Act classification at program counter `70` of `p_big`: the size constant. -/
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
  have hs : pBigS[67]? = some (.const (.num 0) 512) := by
    rw [pBigS_grant (show (0 : Nat) < 4 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 67) = some (.const 0 512) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_eq_zero_of_all_zero
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 68) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega)⟩
      intro _
      show ((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.reg 0 = 512
      change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 0 (512 % 2 ^ 64) 0 = 512
      rw [updAtSelf]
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
/-- Act classification at program counter `71` of `p_big`: the data allocation. -/
theorem act_grant71 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 68)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[68]? = some (.alloc (.num 1) (.num 0) 0 0 0 false) := by
    rw [pBigS_grant (show (1 : Nat) < 4 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 68) =
      some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := by
    refine hu.reg0.2.1 (Or.inr ⟨(Nat.add_le_add_left (by decide) pBigBase).trans hpc.ge,
      hpc.le.trans (Nat.le_add_right (pBigBase + 68) 35)⟩)
  cases hexec with
  | allocFail k sizeR label kind purpose layout exec hfail =>
    exfalso
    obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
    have hszB : ∀ p ∈ hSuppL, 0 < p.2 ∧ p.2 ≤ 512 := by
      intro p hp
      have h512 := hSuppSz p hp
      rw [h512]
      exact ⟨Nat.succ_pos 511, le_refl 512⟩
    have hfitB2 : (2 * hSuppL.length + 2) * 512 ≤ 2 ^ 64 := by
      have hlen8 : hSuppL.length ≤ pBigBase + 68 := hSuppLen.trans_eq hpc
      have hlen22 : 2 * hSuppL.length + 2 ≤ 148 := by
        calc 2 * hSuppL.length + 2 ≤ 2 * (pBigBase + 68) + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen8) 2
          _ ≤ 148 := by decide
      have hle1 : (2 * hSuppL.length + 2) * 512 ≤ 148 * 512 :=
        Nat.mul_le_mul hlen22 (le_refl 512)
      have hle2 : (148 : Nat) * 512 ≤ 256 * 512 :=
        Nat.mul_le_mul (by omega) (le_refl 512)
      have hle3 : (256 : Nat) * 512 ≤ 2 ^ 64 := by
        rw [show (256 : Nat) * 512 = 2 ^ 17 from rfl]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans hle1 (le_trans hle2 hle3)
    obtain ⟨baseB, halignB, hdisjB, hfreeB, hfitB, hdurB⟩ :=
      allocBasis_exists (pw := h.pageWords) hSuppN
        (fun b cell hb hst => hSuppLive b cell hb hst) hszB hfitB2 hu.durRegion
    rcases hfail with h0 | hnone
    · exact absurd h0 (by rw [hsize]; exact Nat.succ_ne_zero 511)
    · rw [← hsize] at hdisjB hfitB hdurB
      exact hnone ⟨baseB, fun _ hmod => halignB (hsize ▸ hmod), hdisjB, hfreeB, hfitB, hdurB⟩
  | alloc k sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hcells71 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell71 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
        base = some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells71, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))
        (.tick 0 d rd), upd u.ctl 0 (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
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
          fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        intro _
        obtain ⟨cell71, hcell71⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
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
        · exact (congrArg Cell.size hcell71eq).trans hsize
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
    refine ⟨?_, ?_⟩
    · exact (inv_allocStep hu rfl rfl hsize rfl (Or.inl ⟨rfl, rfl⟩) (fun _ => rfl) rfl
        hdisj hfreebase hfit hphase).1
    · intro st hst
      simp only [Option.some.injEq] at hst
      subst hst
      exact (inv_allocStep hu rfl rfl hsize rfl (Or.inl ⟨rfl, rfl⟩) (fun _ => rfl) rfl
        hdisj hfreebase hfit hphase).2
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
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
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
    exact act_grant71 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant72 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant73 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
