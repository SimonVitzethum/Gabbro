module
public import Core.Trusted.Proofs.K3.M1.Big2.SegB2b
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `10` of `p_big`: the data allocation. -/
theorem act_crypto10 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 7)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[7]? = some (.alloc (.num 3) (.num 0) 0 0 0 false) := by
    rw [pBigS_cryptoWrap (show (3 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 7) = some (.alloc 3 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | allocFail k sizeR label kind purpose layout exec hfail =>
    exfalso
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := by
      refine hu.reg0.2.1 (Or.inl ⟨(Nat.add_le_add_left (by decide) pBigBase).trans hpc.ge,
        hpc.le.trans (Nat.le_add_right (pBigBase + 7) 9)⟩)
    obtain ⟨hSuppL, hSuppN, hSuppSz, hSuppLen, hSuppLive⟩ := hu.support
    have hszB : ∀ p ∈ hSuppL, 0 < p.2 ∧ p.2 ≤ 512 := by
      intro p hp
      have h512 := hSuppSz p hp
      rw [h512]
      exact ⟨Nat.succ_pos 511, le_refl 512⟩
    have hfitB2 : (2 * hSuppL.length + 2) * 512 ≤ 2 ^ 64 := by
      have hlen10 : hSuppL.length ≤ pBigBase + 7 := hSuppLen.trans_eq hpc
      have hlen22 : 2 * hSuppL.length + 2 ≤ 26 := by
        calc 2 * hSuppL.length + 2 ≤ 2 * (pBigBase + 7) + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen10) 2
          _ ≤ 26 := by decide
      have hle1 : (2 * hSuppL.length + 2) * 512 ≤ 26 * 512 :=
        Nat.mul_le_mul hlen22 (le_refl 512)
      have hle2 : (26 : Nat) * 512 ≤ 32 * 512 :=
        Nat.mul_le_mul (by decide) (le_refl 512)
      have hle3 : (32 : Nat) * 512 ≤ 2 ^ 64 := by
        rw [show (32 : Nat) * 512 = 2 ^ 14 from rfl]
        exact Nat.pow_le_pow_right (by decide) (by decide)
      exact le_trans hle1 (le_trans hle2 hle3)
    obtain ⟨baseB, halignB, hdisjB, hfreeB, hfitB, hdurB⟩ :=
      allocBasis_exists (pw := h.pageWords) hSuppN
        (fun b cell hb hst => hSuppLive b cell hb hst) hszB hfitB2 hu.durRegion
    rcases hfail with h0 | hnone
    · exact absurd h0 (by rw [hsize]; exact Nat.succ_ne_zero 511)
    · rw [← hsize] at hdisjB hfitB hdurB
      exact hnone ⟨baseB, fun _ hmod => halignB (hsize ▸ hmod), hdisjB, hfreeB, hfitB, hdurB⟩
  | alloc k sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := by
      refine hu.reg0.2.1 (Or.inl ⟨(Nat.add_le_add_left (by decide) pBigBase).trans hpc.ge,
        hpc.le.trans (Nat.le_add_right (pBigBase + 7) 9)⟩)
    have hcells10 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell10 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells base =
        some {
          size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells10, updAtSelf]
    have hcapkey := hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
    obtain ⟨husablek, hwritek, cellk, hcellk, hkindk, hpurpk, hsizek⟩ := hcapkey
    obtain ⟨hheldk, cellk2, hcellk2, hlivek, hgenk⟩ := husablek
    have hcellkk : cellk2 = cellk := Option.some.inj (hcellk2.symm.trans hcellk)
    rw [hcellkk] at hcellk2 hlivek hgenk
    have hcapnonce := hu.capLive1.2.2.2.1 ⟨by omega, by omega⟩
    obtain ⟨husablen, hwriten, celln, hcelln, hkindn, hpurpn, hsizen⟩ := hcapnonce
    obtain ⟨hheldn, celln2, hcelln2, hliven, hgenn⟩ := husablen
    have hcellnn : celln2 = celln := Option.some.inj (hcelln2.symm.trans hcelln)
    rw [hcellnn] at hcelln2 hliven hgenn
    have hhlivekne : base ≠ ((u.ctl 0).cap 1).loc := by
      intro heq
      have hprem := hdisj ((u.ctl 0).cap 1).loc cellk hcellk (fun hs => by rw [hlivek] at hs; cases hs)
      rw [hsizek, hsize] at hprem
      rw [heq] at hprem
      rcases hprem with h | h
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 1).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 1).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
    have hbase3ne2 : base ≠ ((u.ctl 0).cap 2).loc := by
      intro heq
      have hprem := hdisj ((u.ctl 0).cap 2).loc celln hcelln (fun hs => by rw [hliven] at hs; cases hs)
      rw [hsizen, hsize] at hprem
      rw [heq] at hprem
      rcases hprem with h | h
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 2).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
      · have hle : (512 : Nat) ≤ 0 := by
          rw [← Nat.add_le_add_iff_left (n := ((u.ctl 0).cap 2).loc)]
          exact h
        exact absurd (Nat.eq_zero_of_le_zero hle) (Nat.succ_ne_zero 511)
    have hprem3 := hdisj ((u.ctl 0).cap 2).loc celln hcelln (fun hs => by rw [hliven] at hs; cases hs)
    rw [hsizen, hsize] at hprem3
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
        (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel ((((u.ctl 0).atJoin (elaborateText
        p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 (((((u.ctl
        0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen
        + 1), true⟩).withCapLab 3 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab))), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        change ((upd u.ctl 0
          (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base,
          (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel
            ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
            ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))) c').pc = pBigBase
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega), ?_, ?_⟩
        · intro _
          have hcellk' : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1))
            false))).cells ((u.ctl 0).cap 1).loc = some cellk := by
            rw [hcells10, updAtOther _ _ (Ne.symm hhlivekne)]
            exact hcellk
          refine ⟨⟨?_, cellk, ?_, hlivek, hgenk⟩, hwritek, cellk, ?_, hkindk, hpurpk, hsizek⟩
          · exact List.mem_cons_of_mem _ hheldk
          · exact hcellk'
          · exact hcellk'
        · intro _
          have hcelln' : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1))
            false))).cells ((u.ctl 0).cap 2).loc = some celln := by
            rw [hcells10, updAtOther _ _ (Ne.symm hbase3ne2)]
            exact hcelln
          refine ⟨⟨?_, celln, ?_, hliven, hgenn⟩, hwriten, celln, ?_, hkindn, hpurpn, hsizen⟩
          · exact List.mem_cons_of_mem _ hheldn
          · exact hcelln'
          · exact hcelln'
        · intro _
          obtain ⟨cell10, hcell10⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1))
          false))).cells base = some cell := ⟨_, hnewcell10⟩
          have hcell10eq := Option.some.inj (hcell10.symm.trans hnewcell10)
          refine ⟨⟨?_, cell10, ?_, ?_, ?_⟩, rfl, cell10, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell10
          · exact congrArg Cell.state hcell10eq
          · exact (congrArg Cell.gen hcell10eq).symm
          · exact hcell10
          · exact congrArg Cell.kind hcell10eq
          · exact congrArg Cell.purpose hcell10eq
          · exact (congrArg Cell.size hcell10eq).trans hsize
      · exact ⟨fun _ => hu.capDistinct.1 (by omega), fun _ => Ne.symm hhlivekne,
          fun _ => Ne.symm hbase3ne2, fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), ?_⟩
        intro _
        show ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).word ((u.ctl 0).cap 2).loc = 0
        simp only [Step.apply]
        rw [if_neg]
        · exact hu.content.2 (Or.inl (by omega))
        · intro hcond
          obtain ⟨_, hb1, hb2⟩ := hcond
          rw [hsize] at hb2
          rcases hprem3 with h | h
          · exact absurd (lt_of_le_of_lt (le_trans h hb1)
              (Nat.lt_add_of_pos_right (Nat.succ_pos 511))) (Nat.lt_irrefl _)
          · exact absurd (lt_of_le_of_lt h hb2) (Nat.lt_irrefl _)
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 8 = pBigBase + 9 ∨ pBigBase + 8 = pBigBase + 10))
          (fun b => hcells10 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 8 = pBigBase + 9 ∨ pBigBase + 8 = pBigBase + 10 ∨ pBigBase + 8 = pBigBase + 94))
          (fun b => hcells10 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ pBigBase + 8 = pBigBase + 94)
          (fun b => hcells10 b) hu.keysOnceWeak hu.keysOnceStrict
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
end Gabbro.Core.Goal.M1
