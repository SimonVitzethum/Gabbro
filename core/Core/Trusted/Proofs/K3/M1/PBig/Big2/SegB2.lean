module
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegB1
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp4
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp6
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `8` of `p_big`: the key allocation. -/
theorem act_crypto8 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 5)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[5]? = some (.allocS (.num 1) (.num 8) (.num 0) 0 1 3 false) := by
    rw [pBigS_cryptoWrap (show (1 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 5) = some (.allocS 1 8 0 0 1 3 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | allocSFail k st sizeR label kind purpose layout exec =>
    have hpcnewF : ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1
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
    have hfailF : PBigFailAt (pBigBase + 6)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
            noCap).withCapLab 1 (joinLabel (joinLabel ((((u.ctl 0).atJoin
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
      · intro _
        refine Or.inl ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1
            (joinLabel (joinLabel ((((u.ctl
            0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))
                u.ref.shapeLab))).reg 8 (0 %
                2 ^ 64) 8 = 0
          rw [updAtSelf]
        · show upd ((((u.ctl 0).atJoin (elaborateText p_big))).cap) 1 noCap 1 = noCap
          rw [updAtSelf]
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
      · intro h
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inl (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1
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
        p_big))).withCap 1 noCap).withCapLab 1 (joinLabel (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl
            0).atJoin (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).set 8 0
                (joinLabel (joinLabel (((((u.ctl 0).atJoin
                (elaborateText p_big))).lab 0)) (((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab))) u.ref.shapeLab)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 6) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    have hpcgeF : (u.ctl 0).pc ≤ ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1
        (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText
            p_big))).ctlLab)) u.ref.shapeLab))).pc := by omega
    refine ⟨inv_allocSFailStepGen (label := 0) (kind := 1) (purpose := 3) (layout := fun _ => some (0, 1)) (execFlag
        := false) hu rfl rfl hpcgeF hlbF hphaseF, ?_⟩
    intro stt hstt
    simp only [Option.some.injEq] at hstt
    subst hstt
    have hsizeF : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    exact ⟨((((u.ctl 0).atJoin (elaborateText p_big)))).reg 0, 0, kindOf 1, 3, d, (fun _ => some (0, 1)), false, rfl,
        by omega,
      rfl, rfl, fun _ _ => rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | allocS k st sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
    have hcells8 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 1) 3 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 1, purpose := 3, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell8 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 1) 3 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))))).cells base =
        some {
          size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 1, purpose := 3, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells8, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
          (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
              (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                  (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).pc = (u.ctl 0).pc + 1 := rfl
    have hlbS : joinLabel (joinLabel (((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)) (((((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab))) u.ref.shapeLab = 0 := by
      have h1 : (((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)) = 0 := (hu.labs 0 0).1
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) = 0 :=
        ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
      exact joinLabel_eq_zero (joinLabel_eq_zero h1 h2) hu.shapeLab
    have hfailS : PBigFailAt (pBigBase + 6)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 1) 3 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                (elaborateText p_big))).ctlLab)))) (.tick 0 d rd), upd u.ctl 0
            ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 =>
                cell0.gen + 1), true⟩).withCapLab 1 (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText
                    p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).set 8 1
                        (joinLabel (joinLabel (((((u.ctl
                        0).atJoin (elaborateText p_big))).lab 0)) (((((u.ctl
                        0).atJoin (elaborateText p_big))).ctlLab))) u.ref.shapeLab)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0
            => cell0.gen + 1), true⟩).withCapLab 1
                (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                    (elaborateText p_big))).ctlLab)) u.ref.shapeLab)).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf]
        · obtain ⟨cell8, hcell8⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 1) 3 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))))).cells
              base = some cell := ⟨_, hnewcell8⟩
          have hcell8eq := Option.some.inj (hcell8.symm.trans hnewcell8)
          refine ⟨⟨?_, cell8, ?_, ?_, ?_⟩, rfl, cell8, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell8
          · exact congrArg Cell.state hcell8eq
          · exact (congrArg Cell.gen hcell8eq).symm
          · exact hcell8
          · exact congrArg Cell.kind hcell8eq
          · exact congrArg Cell.purpose hcell8eq
          · exact (by rw [(congrArg Cell.size hcell8eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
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
      · intro h
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inr (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0
              => cell0.gen + 1), true⟩).withCapLab 1
                  (joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
                      (elaborateText p_big))).ctlLab)) u.ref.shapeLab))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 1) 3 d (fun _ => some (0, 1)) false (joinLabel ((((u.ctl 0).atJoin
            (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))) (.tick 0 d rd),
        upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
          (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel (joinLabel ((((u.ctl
              0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))
                  u.ref.shapeLab)).set 8 1 (joinLabel (joinLabel (((((u.ctl 0).atJoin
                (elaborateText p_big)))).lab 0) (((((u.ctl 0).atJoin
                (elaborateText p_big)))).ctlLab)) u.ref.shapeLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 6) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        intro _
        obtain ⟨cell8, hcell8⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 1) 3 d (fun _ => some (0, 1))
          false (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin
              (elaborateText p_big))).ctlLab))))).cells base = some cell := ⟨_, hnewcell8⟩
        have hcell8eq := Option.some.inj (hcell8.symm.trans hnewcell8)
        refine ⟨⟨?_, cell8, ?_, ?_, ?_⟩, rfl, cell8, ?_, ?_, ?_, ?_⟩
        · exact List.mem_cons_self
        · exact hcell8
        · exact congrArg Cell.state hcell8eq
        · exact (congrArg Cell.gen hcell8eq).symm
        · exact hcell8
        · exact congrArg Cell.kind hcell8eq
        · exact congrArg Cell.purpose hcell8eq
        · exact (by rw [(congrArg Cell.size hcell8eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 6 = pBigBase + 15 ∨ pBigBase + 6 = pBigBase + 16))
          (fun b => hcells8 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 6 = pBigBase + 15 ∨ pBigBase + 6 = pBigBase + 16 ∨ pBigBase + 6 = pBigBase + 133))
          (fun b => hcells8 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            pBigBase + 6 = pBigBase + 133)
          (fun b => hcells8 b) hu.keysOnceWeak hu.keysOnceStrict
          (fun x _ hPx => by rw [hpc] at hPx; exact absurd (Nat.add_left_cancel hPx.2) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    refine ⟨?_, ?_⟩
    · exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase).1
    · intro st hst
      simp only [Option.some.injEq] at hst
      subst hst
      exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase).2
theorem act_cryptoBranch1 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 6)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[6]? = some (.branch (.num 8) (pBigBase + 8)) := by
    rw [pBigS_cryptoWrap (show (2 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 6) =
      some (.branch 8 (pBigBase + 8)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase + 8)).pc = pBigBase + 8 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 8
      omega
    · refine pBigPhase_intro (q := pBigBase + 8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h =>
          absurd h (by omega)⟩
        intro _
        rcases hu.failCase.2.1 (by omega) with ⟨h1, -⟩ | ⟨-, h2⟩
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
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl 0).atJoin (elaborateText
        p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hfailJ : PBigFailAt (pBigBase + 7)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl
            0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.2.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have h01 : (0 : Nat) = 1 := hregn.symm.trans hreg1
          exact absurd h01 (by decide)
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
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        exact hregn
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · exact Nat.le_succ _
    · refine pBigPhase_intro (q := pBigBase + 7) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem act_cryptoJump1 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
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
  have hs : pBigS[7]? = some (.jump (pBigBase + 22)) := by
    rw [pBigS_cryptoWrap (show (3 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 7) =
      some (.jump (pBigBase + 22)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 22}).pc = pBigBase + 22 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 22
    omega
  · refine pBigPhase_intro (q := pBigBase + 22) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

end Gabbro.Core.Goal.M1
