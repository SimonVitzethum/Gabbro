module
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegB2
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp4
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp6
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `9` of `p_big`: the nonce allocation. -/
theorem act_crypto9 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 8)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[8]? = some (.allocS (.num 2) (.num 8) (.num 0) 0 2 0 false) := by
    rw [pBigS_cryptoWrap (show (4 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 8) = some (.allocS 2 8 0 0 2 0 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | allocSFail k st sizeR label kind purpose layout exec =>
    have hpcnewF : ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc = (u.ctl 0).pc + 1 := rfl
    have ha9 : ((upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))) 0).pc) = pBigBase + 9 := by
      rw [updAtSelf]
      exact hpcnewF.trans (by rw [hpc])
    have hreg0 : ((upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))) 0).reg 8) = 0 := by
      simp only [Ctl.set, updAtSelf, Nat.zero_mod]
    have hlbF : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailF : PBigFailAt (pBigBase + 9)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inl ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (0 % 2 ^ 64) 8 = 0
          rw [updAtSelf]
        · show upd ((((u.ctl 0).atJoin (elaborateText p_big))).cap) 2 noCap 2 = noCap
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
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inl (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (0 % 2 ^ 64) 8 = 0
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphaseF : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 9) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        intro _
        exact hu.capLive1.2.1 (Or.inl ⟨by rw [hpc], by rw [hpc]; exact Nat.add_le_add_left (by decide) _⟩)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), ?_⟩
        intro h
        simp only [CSys.ctl, Ctl.set, updAtSelf, Nat.zero_mod] at h
        exact absurd h.2 (by decide)
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    have hpcgeF : (u.ctl 0).pc ≤ ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 noCap).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc := by omega
    refine ⟨inv_allocSFailStepGen (label := 0) (kind := 2) (purpose := 0) (layout := fun _ => some (0, 1)) (execFlag := false) hu rfl rfl hpcgeF hlbF hphaseF, ?_⟩
    intro stt hstt
    simp only [Option.some.injEq] at hstt
    subst hstt
    have hsizeF : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    exact ⟨((((u.ctl 0).atJoin (elaborateText p_big)))).reg 0, 0, kindOf 2, 0, d, (fun _ => some (0, 1)), false, rfl, by omega,
      rfl, rfl, fun _ _ => rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  | allocS k st sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
    have hcells9 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1)) false))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 2, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell9 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1)) false))).cells base =
        some {
          size := (((u.ctl 0).atJoin (elaborateText p_big))).reg 0,
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 2, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells9, updAtSelf]
    have hcapkey := hu.capLive1.2.1 (Or.inl ⟨by omega, by omega⟩)
    obtain ⟨husablek, hwritek, cellk, hcellk, hkindk, hpurpk, hsizek⟩ := hcapkey
    obtain ⟨hheldk, cellk2, hcellk2, hlivek, hgenk⟩ := husablek
    have hcellkk : cellk2 = cellk := Option.some.inj (hcellk2.symm.trans hcellk)
    rw [hcellkk] at hcellk2 hlivek hgenk
    have hhlivekne : base ≠ ((u.ctl 0).cap 1).loc := by
      intro heq
      have hprem := hdisj ((u.ctl 0).cap 1).loc cellk hcellk (fun hs => by rw [hlivek] at hs; cases hs)
      rw [heq, hsize] at hprem
      have hpos := hsizek.1
      rcases hprem with h | h
      · exact absurd h (Nat.not_le.mpr (Nat.lt_add_of_pos_right hpos))
      · exact absurd h (Nat.not_le.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos 511)))
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 ⟨base,
          (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 2 (joinLabel
            ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
            ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hkeep : u.ref.keeps 0 base (((u.ctl 0).atJoin (elaborateText p_big)).reg 0) 0 (kindOf 2) false = false := by
      simp only [State.keeps, hu.durRegion]
    have hlbS : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailS : PBigFailAt (pBigBase + 9)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf]
        · obtain ⟨cell9, hcell9⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1)) false))).cells
              base = some cell := ⟨_, hnewcell9⟩
          have hcell9eq := Option.some.inj (hcell9.symm.trans hnewcell9)
          refine ⟨⟨?_, cell9, ?_, ?_, ?_⟩, rfl, cell9, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell9
          · exact congrArg Cell.state hcell9eq
          · exact (congrArg Cell.gen hcell9eq).symm
          · exact hcell9
          · exact congrArg Cell.kind hcell9eq
          · exact congrArg Cell.purpose hcell9eq
          · exact (by rw [(congrArg Cell.size hcell9eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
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
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 2 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl
            0).atJoin (elaborateText p_big))).withCap 2 ⟨base, (u.ref.cells base).elim 0 (fun cell0 =>
                cell0.gen + 1), true⟩).withCapLab 2 (joinLabel ((((u.ctl 0).atJoin (elaborateText
                    p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 9) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), ?_, fun h => absurd h (by omega), ?_,
          fun h => absurd h (by omega)⟩
        · intro _
          have hcellk' : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1))
            false))).cells ((u.ctl 0).cap 1).loc = some cellk := by
            rw [hcells9, updAtOther _ _ (Ne.symm hhlivekne)]
            exact hcellk
          refine ⟨⟨?_, cellk, ?_, hlivek, hgenk⟩, hwritek, cellk, ?_, hkindk, hpurpk, hsizek⟩
          · exact List.mem_cons_of_mem _ hheldk
          · exact hcellk'
          · exact hcellk'
        · intro _
          obtain ⟨cell9, hcell9⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1))
          false))).cells base = some cell := ⟨_, hnewcell9⟩
          have hcell9eq := Option.some.inj (hcell9.symm.trans hnewcell9)
          refine ⟨⟨?_, cell9, ?_, ?_, ?_⟩, rfl, cell9, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell9
          · exact congrArg Cell.state hcell9eq
          · exact (congrArg Cell.gen hcell9eq).symm
          · exact hcell9
          · exact congrArg Cell.kind hcell9eq
          · exact congrArg Cell.purpose hcell9eq
          · exact (by rw [(congrArg Cell.size hcell9eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · exact ⟨fun _ => Ne.symm hhlivekne, fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), ?_⟩
        intro _
        show ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 2) 0 d (fun _ => some (0, 1)) false))).word base = 0
        simp only [Step.apply]
        rw [if_pos ⟨hkeep, Nat.le_refl _, by rw [hsize]; exact Nat.lt_add_of_pos_right (Nat.succ_pos 511)⟩]
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 9 = pBigBase + 15 ∨ pBigBase + 9 = pBigBase + 16))
          (fun b => hcells9 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 9 = pBigBase + 15 ∨ pBigBase + 9 = pBigBase + 16 ∨ pBigBase + 9 = pBigBase + 133))
          (fun b => hcells9 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ pBigBase + 9 = pBigBase + 133)
          (fun b => hcells9 b) hu.keysOnceWeak hu.keysOnceStrict
          (fun x _ hPx => by rw [hpc] at hPx; exact absurd (Nat.add_left_cancel hPx.2) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    refine ⟨?_, ?_⟩
    · exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase).1
    · intro st hst
      simp only [Option.some.injEq] at hst
      subst hst
      exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase).2
theorem act_cryptoBranch2 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 9)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[9]? = some (.branch (.num 8) (pBigBase + 11)) := by
    rw [pBigS_cryptoWrap (show (5 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 9) =
      some (.branch 8 (pBigBase + 11)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase + 11)).pc = pBigBase + 11 := rfl
    have hfailT : PBigFailAt (pBigBase + 11)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase + 11)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro _
        rcases hu.failCase.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨hreg1, hcap2⟩
        · exact (hregn h1).elim
        · exact Or.inr ⟨hreg1, hcap2⟩
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h.1 (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 11
      omega
    · refine pBigPhase_intro (q := pBigBase + 11) (hfail := hfailT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨fun h => absurd h (by omega), fun _ => hu.capLive1.2.1 (Or.inl ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩), fun h => absurd h (by omega), ?_, fun h => absurd h (by omega)⟩
        intro _
        rcases hu.failCase.2.2.1 (by rw [hpc]; exact Or.inl rfl) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · exact h2
      · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
        intro _
        rcases hu.failCase.2.2.1 (by rw [hpc]; exact Or.inl rfl) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · obtain ⟨-, -, cell1, hcell1, hkind1, -, -⟩ :=
            hu.capLive1.2.1 (Or.inl ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩)
          obtain ⟨-, -, cell2, hcell2, hkind2, -, -⟩ := h2
          intro heq
          have heq2 : ((u.ctl 0).cap 1).loc = ((u.ctl 0).cap 2).loc := heq
          rw [← heq2] at hcell2
          have hceq : cell1 = cell2 := Option.some.inj (hcell1.symm.trans hcell2)
          rw [hceq] at hkind1
          exact absurd (hkind1.symm.trans hkind2) (by decide)
      · refine ⟨fun h => absurd h (by omega), ?_⟩
        intro _
        have hreg8 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 8 = 1 := by
          rcases hu.failCase.2.2.2.2.2.2.2.2.1 (by omega) with h | h
          · exact absurd h hregn
          · exact h
        exact hu.content.2 ⟨⟨by rw [hpc], by rw [hpc]; exact Nat.add_le_add_left (by decide) _⟩, hreg8⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        rcases hu.noncesStrict x hx cell hcell with h | h | ⟨-, hwin⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hwin (by omega)
      · intro x hx cell hcell
        rcases hu.keysUsedStrict x hx cell hcell with h | h | ⟨-, hwin⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hwin (by omega)
      · intro x hx cell hcell
        rcases hu.keysOnceStrict x hx cell hcell with h | h | ⟨-, hwin⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd hwin (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  | branchNext r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hpcA : (((u.ctl 0).atJoin (elaborateText p_big))).pc = (u.ctl 0).pc := rfl
    have hfailJ : PBigFailAt (pBigBase + 10)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.2.2.1 (by rw [hpc]; exact Or.inl rfl) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have h01 : (0 : Nat) = 1 := hregn.symm.trans hreg1
          exact absurd h01 (by decide)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro _
        exact hregn
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · intro h
        exact absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · exact Nat.le_succ _
    · refine pBigPhase_intro (q := pBigBase + 10) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.capLive1.2.1 (Or.inl ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd (hregn.symm.trans h.2) (by decide)⟩
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `29` of `p_big`: the jump past the alloc-free
    segment on allocation failure. -/
theorem act_cryptoJump2 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 10)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[10]? = some (.jump (pBigBase + 21)) := by
    rw [pBigS_cryptoWrap (show (6 : Nat) < 18 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 10) =
      some (.jump (pBigBase + 21)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 21}).pc = pBigBase + 21 := rfl
  have hfailJ : PBigFailAt (pBigBase + 21)
      ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 21}),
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
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
    · intro h
      refine Or.inl ?_
      rcases hu.failCase.2.2.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
      · exact hcap
      · have hreg0 : ((((u.ctl 0).atJoin (elaborateText p_big)))).reg 8 = 0 := hu.failCase.2.2.2.2.2.2.2.2.2.1 (by omega)
        have h01 : (0 : Nat) = 1 := hreg0.symm.trans hreg1
        exact absurd h01 (by decide)
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
    · intro h
      exact absurd h (by omega)
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 21
    omega
  · refine pBigPhase_intro (q := pBigBase + 21) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
    · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
        fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
    · exact fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)
    · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega), fun _ => hu.capLive1.2.1 (Or.inl ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩),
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

end Gabbro.Core.Goal.M1
