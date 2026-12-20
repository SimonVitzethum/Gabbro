module
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegB2c
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp4
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp6
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `10` of `p_big`: the data allocation. -/
theorem act_crypto10 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 11)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[11]? = some (.allocS (.num 3) (.num 8) (.num 0) 0 0 0 false) := by
    rw [pBigS_cryptoWrap (show (7 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 11) = some (.allocS 3 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | allocSFail k st sizeR label kind purpose layout exec =>
    have hpcnewF : ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 noCap).withCapLab 3
        (joinLabel (joinLabel ((((u.ctl
        0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))
            u.ref.shapeLab))).pc = (u.ctl
            0).pc + 1 := rfl
    have hlbF : joinLabel (joinLabel (((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)) (((((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab))) u.ref.shapeLab = 0 := by
      have h1 : (((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)) = 0 := (hu.labs 0 0).1
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) = 0 :=
        ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
      exact joinLabel_eq_zero (joinLabel_eq_zero h1 h2) hu.shapeLab
    have hfailF : PBigFailAt (pBigBase + 12)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3
            noCap).withCapLab 3 (joinLabel (joinLabel ((((u.ctl 0).atJoin
                (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).set 8 0
                    (joinLabel (joinLabel (((((u.ctl 0).atJoin (elaborateText
                    p_big))).lab 0)) (((((u.ctl 0).atJoin (elaborateText
                    p_big))).ctlLab))) u.ref.shapeLab)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inl ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 noCap).withCapLab 3
            (joinLabel (joinLabel ((((u.ctl
            0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))
                u.ref.shapeLab))).reg 8 (0 %
                2 ^ 64) 8 = 0
          rw [updAtSelf]
        · show upd ((((u.ctl 0).atJoin (elaborateText p_big))).cap) 3 noCap 3 = noCap
          rw [updAtSelf]
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inl (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 noCap).withCapLab 3
              (joinLabel (joinLabel ((((u.ctl
              0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))
                  u.ref.shapeLab))).reg 8 (0 %
              2 ^ 64) 8 = 0
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphaseF : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText
        p_big))).withCap 3 noCap).withCapLab 3 (joinLabel (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl
            0).atJoin (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).set 8 0
                (joinLabel (joinLabel (((((u.ctl 0).atJoin
                (elaborateText p_big))).lab 0)) (((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab))) u.ref.shapeLab)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 12) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega), ?_,
          fun h => absurd h (by omega)⟩
        · intro _
          exact hu.capLive1.2.1 (by omega)
        · intro _
          refine hu.capLive1.2.2.2.1 (Or.inl ⟨?_, ?_⟩)
          · rw [hpc]
          · rw [hpc]
            exact Nat.add_le_add_left (by decide) _
      · exact ⟨fun _ => hu.capDistinct.1 (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega),
          fun h => absurd h.2 (by
            intro hh
            simp only [CSys.ctl, Ctl.set, updAtSelf, Nat.zero_mod] at hh
            exact absurd hh (by decide))⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    have hpcgeF : (u.ctl 0).pc ≤ ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 noCap).withCapLab 3
        (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText
            p_big))).ctlLab)) u.ref.shapeLab))).pc := by omega
    refine ⟨inv_allocSFailStepGen (label := 0) (kind := 0) (purpose := 0) (layout := fun _ => some (0, 1)) (execFlag
        := false) hu rfl rfl hpcgeF hlbF hphaseF, ?_⟩
    intro stt hstt
    simp only [Option.some.injEq] at hstt
    subst hstt
    have hsizeF : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    exact ⟨((((u.ctl 0).atJoin (elaborateText p_big)))).reg 0, 0, kindOf 0, 0, d, (fun _ => some (0, 1)), false, rfl,
        by omega,
      rfl, rfl, fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
  | allocS k st sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
    have hcells10 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell10 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))))).cells base =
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
    have hcapnonce := hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩)
    obtain ⟨husablen, hwriten, celln, hcelln, hkindn, hpurpn, hsizen⟩ := hcapnonce
    obtain ⟨hheldn, celln2, hcelln2, hliven, hgenn⟩ := husablen
    have hcellnn : celln2 = celln := Option.some.inj (hcelln2.symm.trans hcelln)
    rw [hcellnn] at hcelln2 hliven hgenn
    have hhlivekne : base ≠ ((u.ctl 0).cap 1).loc := by
      intro heq
      have hprem := hdisj ((u.ctl 0).cap 1).loc cellk hcellk (fun hs => by rw [hlivek] at hs; cases hs)
      rw [heq, hsize] at hprem
      have hpos := hsizek.1
      rcases hprem with h | h
      · exact absurd h (Nat.not_le.mpr (Nat.lt_add_of_pos_right hpos))
      · exact absurd h (Nat.not_le.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos 511)))
    have hbase3ne2 : base ≠ ((u.ctl 0).cap 2).loc := by
      intro heq
      have hprem := hdisj ((u.ctl 0).cap 2).loc celln hcelln (fun hs => by rw [hliven] at hs; cases hs)
      rw [heq, hsize] at hprem
      have hpos := hsizen.1
      rcases hprem with h | h
      · exact absurd h (Nat.not_le.mpr (Nat.lt_add_of_pos_right hpos))
      · exact absurd h (Nat.not_le.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos 511)))
    have hprem3 := hdisj ((u.ctl 0).cap 2).loc celln hcelln (fun hs => by rw [hliven] at hs; cases hs)
    rw [hsize] at hprem3
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0
        (fun cell0 => cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText
        p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))
            u.ref.shapeLab)).pc = (u.ctl 0).pc + 1 := rfl
    have hlbS : joinLabel (joinLabel (((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)) (((((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab))) u.ref.shapeLab = 0 := by
      have h1 : (((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)) = 0 := (hu.labs 0 0).1
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) = 0 :=
        ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
      exact joinLabel_eq_zero (joinLabel_eq_zero h1 h2) hu.shapeLab
    have hfailS : PBigFailAt (pBigBase + 12)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab)))) (.tick 0 d rd), upd u.ctl 0
            ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 =>
                cell0.gen + 1), true⟩).withCapLab 3 (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText
                    p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).set 8 1
                        (joinLabel (joinLabel (((((u.ctl
                        0).atJoin (elaborateText p_big))).lab 0)) (((((u.ctl
                        0).atJoin (elaborateText p_big))).ctlLab))) u.ref.shapeLab)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
            => cell0.gen + 1), true⟩).withCapLab 3
                (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                    (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf]
        · obtain ⟨cell10, hcell10⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))))).cells
              base = some cell := ⟨_, hnewcell10⟩
          have hcell10eq := Option.some.inj (hcell10.symm.trans hnewcell10)
          refine ⟨⟨?_, cell10, ?_, ?_, ?_⟩, rfl, cell10, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell10
          · exact congrArg Cell.state hcell10eq
          · exact (congrArg Cell.gen hcell10eq).symm
          · exact hcell10
          · exact congrArg Cell.kind hcell10eq
          · exact congrArg Cell.purpose hcell10eq
          · exact (by rw [(congrArg Cell.size hcell10eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inr (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0
              => cell0.gen + 1), true⟩).withCapLab 3
                  (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                      (elaborateText p_big))).ctlLab)) u.ref.shapeLab))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin (elaborateText
            p_big))).lab 0) ((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab)))) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl
        0).atJoin (elaborateText p_big))).withCap 3 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen
        + 1), true⟩).withCapLab 3 (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).set 8 1
            (joinLabel (joinLabel (((((u.ctl 0).atJoin (elaborateText
            p_big)))).lab 0) (((((u.ctl 0).atJoin (elaborateText
            p_big)))).ctlLab)) u.ref.shapeLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 12) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega), ?_, ?_⟩
        · intro _
          have hcellk' : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1))
            false (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab))))).cells ((u.ctl 0).cap 1).loc = some cellk := by
            rw [hcells10, updAtOther _ _ (Ne.symm hhlivekne)]
            exact hcellk
          refine ⟨⟨?_, cellk, ?_, hlivek, hgenk⟩, hwritek, cellk, ?_, hkindk, hpurpk, hsizek⟩
          · exact List.mem_cons_of_mem _ hheldk
          · exact hcellk'
          · exact hcellk'
        · intro _
          have hcelln' : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1))
            false (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab))))).cells ((u.ctl 0).cap 2).loc = some celln := by
            rw [hcells10, updAtOther _ _ (Ne.symm hbase3ne2)]
            exact hcelln
          refine ⟨⟨?_, celln, ?_, hliven, hgenn⟩, hwriten, celln, ?_, hkindn, hpurpn, hsizen⟩
          · exact List.mem_cons_of_mem _ hheldn
          · exact hcelln'
          · exact hcelln'
        · intro _
          obtain ⟨cell10, hcell10⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1))
          false (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
              (elaborateText p_big))).ctlLab))))).cells base = some cell := ⟨_, hnewcell10⟩
          have hcell10eq := Option.some.inj (hcell10.symm.trans hnewcell10)
          refine ⟨⟨?_, cell10, ?_, ?_, ?_⟩, rfl, cell10, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell10
          · exact congrArg Cell.state hcell10eq
          · exact (congrArg Cell.gen hcell10eq).symm
          · exact hcell10
          · exact congrArg Cell.kind hcell10eq
          · exact congrArg Cell.purpose hcell10eq
          · exact (by rw [(congrArg Cell.size hcell10eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · exact ⟨fun _ => hu.capDistinct.1 (by omega), fun _ => Ne.symm hhlivekne,
          fun _ => Ne.symm hbase3ne2, fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), ?_⟩
        intro _
        show ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab))))).word ((u.ctl 0).cap 2).loc = 0
        simp only [Step.apply]
        rw [if_neg]
        · have hreg8old : (u.ctl 0).reg 8 = 1 := by
            rcases hu.failCase.2.2.1 (by omega) with ⟨-, hcap2⟩ | ⟨hreg1, -⟩
            · exfalso
              obtain ⟨-, hwrite2, -⟩ := hu.capLive1.2.2.2.1 (Or.inl ⟨by omega, by omega⟩)
              rw [hcap2] at hwrite2
              exact absurd hwrite2 (by decide)
            · exact hreg1
          exact hu.content.2 ⟨⟨by omega, by omega⟩, hreg8old⟩
        · intro hcond
          obtain ⟨_, hb1, hb2⟩ := hcond
          rw [hsize] at hb2
          rcases hprem3 with h | h
          · exact absurd (lt_of_le_of_lt (le_trans h hb1)
              (Nat.lt_add_of_pos_right hsizen.1)) (Nat.lt_irrefl _)
          · exact absurd (lt_of_le_of_lt h hb2) (Nat.lt_irrefl _)
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 12 = pBigBase + 15 ∨ pBigBase + 12 = pBigBase + 16))
          (fun b => hcells10 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 12 = pBigBase + 15 ∨ pBigBase + 12 = pBigBase + 16 ∨ pBigBase + 12 = pBigBase + 133))
          (fun b => hcells10 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ pBigBase + 12 = pBigBase + 133)
          (fun b => hcells10 b) hu.keysOnceWeak hu.keysOnceStrict
          (fun x _ hPx => by rw [hpc] at hPx; exact absurd (Nat.add_left_cancel hPx.2) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    refine ⟨?_, ?_⟩
    · exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inl ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase).1
    · intro st hst
      simp only [Option.some.injEq] at hst
      subst hst
      exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inl ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase).2
end Gabbro.Core.Goal.M1
