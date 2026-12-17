module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC20
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the ctEq segment of `p_big` (addresses `79` to `81`): the
  size constant and the two data allocations.
-/
/-- Act classification at program counter `79` of `p_big`: the size constant. -/
theorem act_ctEq79 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 107)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[107]? = some (.const (.num 0) 512) := by
    rw [pBigS_ctEq (show (0 : Nat) < 16 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 107) = some (.const 0 512) := by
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
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 108) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at program counter `80` of `p_big`: the first data allocation. -/
theorem act_ctEq80 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 108)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[108]? = some (.allocS (.num 1) (.num 8) (.num 0) 0 0 0 false) := by
    rw [pBigS_ctEq (show (1 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 108) =
      some (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
  cases hexec with
  | allocSFail k st sizeR label kind purpose layout exec =>
    have hpcnewF : ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc = (u.ctl 0).pc + 1 := rfl
    have hlbF : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailF : PBigFailAt (pBigBase + 109)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        refine Or.inl ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (0 % 2 ^ 64) 8 = 0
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
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inl (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (0 % 2 ^ 64) 8 = 0
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphaseF : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 109) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    have hpcgeF : (u.ctl 0).pc ≤ ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc := by omega
    refine ⟨inv_allocSFailStepGen (label := 0) (kind := 0) (purpose := 0) (layout := fun _ => some (0, 1)) (execFlag := false) hu rfl rfl hpcgeF hlbF hphaseF, ?_⟩
    intro stt hstt
    simp only [Option.some.injEq] at hstt
    subst hstt
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    exact ⟨((((u.ctl 0).atJoin (elaborateText p_big)))).reg 0, 0, kindOf 0, 0, d, (fun _ => some (0, 1)), false, rfl, by omega,
      rfl, rfl, fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
  | allocS k st sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hcells80 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell80 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
        base = some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells80, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hlbS : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailS : PBigFailAt (pBigBase + 109)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf]
        · obtain ⟨cell80, hcell80⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
              base = some cell := ⟨_, hnewcell80⟩
          have hcell80eq := Option.some.inj (hcell80.symm.trans hnewcell80)
          refine ⟨⟨?_, cell80, ?_, ?_, ?_⟩, rfl, cell80, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell80
          · exact congrArg Cell.state hcell80eq
          · exact (congrArg Cell.gen hcell80eq).symm
          · exact hcell80
          · exact congrArg Cell.kind hcell80eq
          · exact congrArg Cell.purpose hcell80eq
          · exact (by rw [(congrArg Cell.size hcell80eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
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
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inr (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))
        (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 109) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        obtain ⟨cell80, hcell80⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
            base = some cell := ⟨_, hnewcell80⟩
        have hcell80eq := Option.some.inj (hcell80.symm.trans hnewcell80)
        refine ⟨⟨?_, cell80, ?_, ?_, ?_⟩, rfl, cell80, ?_, ?_, ?_, ?_⟩
        · exact List.mem_cons_self
        · exact hcell80
        · exact congrArg Cell.state hcell80eq
        · exact (congrArg Cell.gen hcell80eq).symm
        · exact hcell80
        · exact congrArg Cell.kind hcell80eq
        · exact congrArg Cell.purpose hcell80eq
        · exact (by rw [(congrArg Cell.size hcell80eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 109 = pBigBase + 15 ∨ pBigBase + 109 = pBigBase + 16))
          (fun b => hcells80 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 109 = pBigBase + 15 ∨ pBigBase + 109 = pBigBase + 16 ∨ pBigBase + 109 = pBigBase + 133))
          (fun b => hcells80 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            pBigBase + 109 = pBigBase + 133)
          (fun b => hcells80 b) hu.keysOnceWeak hu.keysOnceStrict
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
/-- Act classification at program counter `81` of `p_big`: the second allocation. -/
theorem act_ctEq81 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 111)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[111]? = some (.allocS (.num 4) (.num 8) (.num 0) 0 0 0 false) := by
    rw [pBigS_ctEq (show (4 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 111) =
      some (.allocS 4 8 0 0 0 0 (fun _ => some (0, 1)) false) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have hsize : (((u.ctl 0).atJoin (elaborateText p_big))).reg 0 = 512 := hu.reg0.2.1 (by omega)
  cases hexec with
  | allocSFail k st sizeR label kind purpose layout exec =>
    have hpcnewF : ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 noCap).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc = (u.ctl 0).pc + 1 := rfl
    have hlbF : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailF : PBigFailAt (pBigBase + 112)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 noCap).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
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
      · intro _
        refine Or.inl ⟨?_, ?_⟩
        · show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 noCap).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (0 % 2 ^ 64) 8 = 0
          rw [updAtSelf]
        · show upd ((((u.ctl 0).atJoin (elaborateText p_big))).cap) 4 noCap 4 = noCap
          rw [updAtSelf]
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inl (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 noCap).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (0 % 2 ^ 64) 8 = 0
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphaseF : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 noCap).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 112) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    have hpcgeF : (u.ctl 0).pc ≤ ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 noCap).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).pc := by omega
    refine ⟨inv_allocSFailStepGen (label := 0) (kind := 0) (purpose := 0) (layout := fun _ => some (0, 1)) (execFlag := false) hu rfl rfl hpcgeF hlbF hphaseF, ?_⟩
    intro stt hstt
    simp only [Option.some.injEq] at hstt
    subst hstt
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    exact ⟨((((u.ctl 0).atJoin (elaborateText p_big)))).reg 0, 0, kindOf 0, 0, d, (fun _ => some (0, 1)), false, rfl, by omega,
      rfl, rfl, fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
  | allocS k st sizeR label kind purpose layout exec base hpos halign hdisj hfreebase hfit hdur =>
    have hcells81 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell81 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
        base = some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells81, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 4
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hcap1data := hu.capLive1.1 (by omega)
    obtain ⟨husable1, hwrite1, cell1, hcell1, hkind1, hpurp1, hsize1⟩ := hcap1data
    obtain ⟨cell1u, hcell1u, hstate1, hgen1⟩ := husable1.2
    have heqcell1 : cell1u = cell1 := Option.some.inj (hcell1u.symm.trans hcell1)
    subst heqcell1
    have hbase1 : base ≠ ((u.ctl 0).cap 1).loc := by
      intro heq
      have hf : cell1u.state = .freed := hfreebase cell1u (heq.symm ▸ hcell1)
      rw [hstate1] at hf
      cases hf
    have hlbS : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailS : PBigFailAt (pBigBase + 112)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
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
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf]
        · obtain ⟨cell81, hcell81⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
              base = some cell := ⟨_, hnewcell81⟩
          have hcell81eq := Option.some.inj (hcell81.symm.trans hnewcell81)
          refine ⟨⟨?_, cell81, ?_, ?_, ?_⟩, rfl, cell81, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell81
          · exact congrArg Cell.state hcell81eq
          · exact (congrArg Cell.gen hcell81eq).symm
          · exact hcell81
          · exact congrArg Cell.kind hcell81eq
          · exact congrArg Cell.purpose hcell81eq
          · exact (by rw [(congrArg Cell.size hcell81eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h.1 (by omega)
      · intro _
        exact Or.inr (by
          show upd ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 4 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))
        (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 4
        ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 4
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab)), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 112) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨?_, fun h => absurd h (by omega), ?_,
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        · intro _
          refine ⟨⟨?_, cell1u, ?_, hstate1, hgen1⟩, hwrite1, cell1u, ?_, hkind1, hpurp1,
            hsize1⟩
          · exact List.mem_cons_of_mem _ husable1.1
          · have hb' : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
                (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
                ((u.ctl 0).cap 1).loc = some cell1u := by
              rw [hcells81, updAtOther _ _ (Ne.symm hbase1)]
              exact hcell1
            exact hb'
          · have hb' : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
                (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
                ((u.ctl 0).cap 1).loc = some cell1u := by
              rw [hcells81, updAtOther _ _ (Ne.symm hbase1)]
              exact hcell1
            exact hb'
        · intro _
          obtain ⟨cell81, hcell81⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
              (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
              base = some cell := ⟨_, hnewcell81⟩
          have hcell81eq := Option.some.inj (hcell81.symm.trans hnewcell81)
          refine ⟨⟨?_, cell81, ?_, ?_, ?_⟩, rfl, cell81, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell81
          · exact congrArg Cell.state hcell81eq
          · exact (congrArg Cell.gen hcell81eq).symm
          · exact hcell81
          · exact congrArg Cell.kind hcell81eq
          · exact congrArg Cell.purpose hcell81eq
          · exact (by rw [(congrArg Cell.size hcell81eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), ?_⟩
        intro _
        show ((u.ctl 0).cap 1).loc ≠ base
        exact Ne.symm hbase1
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 112 = pBigBase + 15 ∨ pBigBase + 112 = pBigBase + 16))
          (fun b => hcells81 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            (pBigBase + 112 = pBigBase + 15 ∨ pBigBase + 112 = pBigBase + 16 ∨ pBigBase + 112 = pBigBase + 133))
          (fun b => hcells81 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
            pBigBase + 112 = pBigBase + 133)
          (fun b => hcells81 b) hu.keysOnceWeak hu.keysOnceStrict
          (fun x _ hPx => by rw [hpc] at hPx; exact absurd (Nat.add_left_cancel hPx.2) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
    refine ⟨?_, ?_⟩
    · exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inl ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hphase).1
    · intro st hst
      simp only [Option.some.injEq] at hst
      subst hst
      exact (inv_allocSStepGen hu rfl rfl (sz512_of_eq hsize) rfl (Or.inl ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hlbS hphase (fun _ _ => rfl) rfl
        hdisj hfreebase hfit hphase).2
end Gabbro.Core.Goal.M1
