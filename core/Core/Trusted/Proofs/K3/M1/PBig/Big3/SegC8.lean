module
public import Core.Trusted.Proofs.K3.M1.PBig.Big3.SegC7
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the quarantine segment of `p_big` (addresses `38` to `43`):
  an allocation pair ending in the quarantine of its cell, with no free.
-/
/-- Act classification at program counter `38` of `p_big`: the size constant. -/
theorem act_quarantine38 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 52)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[52]? = some (.const (.num 0) 512) := by
    rw [pBigS_quarantine (show (0 : Nat) < 8 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 52) = some (.const 0 512) := by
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
  · refine pBigPhase_intro (q := pBigBase + 53) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at program counter `39` of `p_big`: the data allocation. -/
theorem act_quarantine39 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 53)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[53]? = some (.allocS (.num 1) (.num 8) (.num 0) 0 0 0 false) := by
    rw [pBigS_quarantine (show (1 : Nat) < 8 by omega)]
    simp only [pBigQuarantineSeg, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 53) =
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
    have hfailF : PBigFailAt (pBigBase + 54)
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
      refine pBigPhase_intro (q := pBigBase + 54) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    have hcells39 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell39 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
        base = some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells39, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hlbS : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailS : PBigFailAt (pBigBase + 54)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf]
        · obtain ⟨cell39, hcell39⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
              base = some cell := ⟨_, hnewcell39⟩
          have hcell39eq := Option.some.inj (hcell39.symm.trans hnewcell39)
          refine ⟨⟨?_, cell39, ?_, ?_, ?_⟩, rfl, cell39, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell39
          · exact congrArg Cell.state hcell39eq
          · exact (congrArg Cell.gen hcell39eq).symm
          · exact hcell39
          · exact congrArg Cell.kind hcell39eq
          · exact congrArg Cell.purpose hcell39eq
          · exact (by rw [(congrArg Cell.size hcell39eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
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
      refine pBigPhase_intro (q := pBigBase + 54) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        obtain ⟨cell39, hcell39⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
            base = some cell := ⟨_, hnewcell39⟩
        have hcell39eq := Option.some.inj (hcell39.symm.trans hnewcell39)
        refine ⟨⟨?_, cell39, ?_, ?_, ?_⟩, rfl, cell39, ?_, ?_, ?_, ?_⟩
        · exact List.mem_cons_self
        · exact hcell39
        · exact congrArg Cell.state hcell39eq
        · exact (congrArg Cell.gen hcell39eq).symm
        · exact hcell39
        · exact congrArg Cell.kind hcell39eq
        · exact congrArg Cell.purpose hcell39eq
        · exact (by rw [(congrArg Cell.size hcell39eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 54 = pBigBase + 15 ∨ pBigBase + 54 = pBigBase + 16))
          (fun b => hcells39 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 54 = pBigBase + 15 ∨ pBigBase + 54 = pBigBase + 16 ∨ pBigBase + 54 = pBigBase + 133))
          (fun b => hcells39 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            pBigBase + 54 = pBigBase + 133)
          (fun b => hcells39 b) hu.keysOnceWeak hu.keysOnceStrict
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
/-- Act classification at program counter `17` of `p_big`: the data allocation. -/
theorem act_allocFree17 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 23)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[23]? = some (.allocS (.num 1) (.num 8) (.num 0) 0 0 0 false) := by
    rw [pBigS_quarantine (show (1 : Nat) < 5 by omega)]
    simp only [pBigQuarantineSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 23) =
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
    have hfailF : PBigFailAt (pBigBase + 54)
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
          show upd (((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))))).reg 8 (0 % 2 ^ 64) 8 = 0
          rw [updAtSelf])
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
    have hphaseF : PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 noCap).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 0 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      refine pBigPhase_intro (q := pBigBase + 54) (hfail := hfailF) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    have hcells17 : ∀ b, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells b =
        upd u.ref.cells base (some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false }) b := fun b => rfl
    have hnewcell17 : ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
        base = some {
          size := (((u.ctl 0).atJoin (elaborateText p_big)).reg 0),
          owner := u.ref.dom 0, gen := (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1),
          label := 0, kind := kindOf 0, purpose := 0, state := .live,
          layout := fun _ => some (0, 1), exec := false } := by rw [hcells17, updAtSelf]
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base,
        (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1
        (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0)
        ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).pc = (u.ctl 0).pc + 1 := rfl
    have hlbS : joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨
        joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 :=
      joinLabel_mem (Or.inr rfl) (ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he)))
    have hfailS : PBigFailAt (pBigBase + 54)
        ⟨Step.apply (Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false)) (.tick 0 d rd), upd u.ctl 0 ((((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).set 8 1 (joinLabel (1 <<< 64) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        refine Or.inr ⟨?_, ?_⟩
        · show upd (((((u.ctl 0).atJoin (elaborateText p_big))).withCap 1 ⟨base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1), true⟩).withCapLab 1 (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 0) ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).reg 8 (1 % 2 ^ 64) 8 = 1
          rw [updAtSelf]
        · obtain ⟨cell17, hcell17⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
              base = some cell := ⟨_, hnewcell17⟩
          have hcell17eq := Option.some.inj (hcell17.symm.trans hnewcell17)
          refine ⟨⟨?_, cell17, ?_, ?_, ?_⟩, rfl, cell17, ?_, ?_, ?_, ?_⟩
          · exact List.mem_cons_self
          · exact hcell17
          · exact congrArg Cell.state hcell17eq
          · exact (congrArg Cell.gen hcell17eq).symm
          · exact hcell17
          · exact congrArg Cell.kind hcell17eq
          · exact congrArg Cell.purpose hcell17eq
          · exact (by rw [(congrArg Cell.size hcell17eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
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
      refine pBigPhase_intro (q := pBigBase + 54) (hfail := hfailS) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        obtain ⟨cell17, hcell17⟩ : ∃ cell, ((Step.apply u.ref (.alloc 0 base (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 0) 0 (kindOf 0) 0 d (fun _ => some (0, 1)) false))).cells
            base = some cell := ⟨_, hnewcell17⟩
        have hcell17eq := Option.some.inj (hcell17.symm.trans hnewcell17)
        refine ⟨⟨?_, cell17, ?_, ?_, ?_⟩, rfl, cell17, ?_, ?_, ?_, ?_⟩
        · exact List.mem_cons_self
        · exact hcell17
        · exact congrArg Cell.state hcell17eq
        · exact (congrArg Cell.gen hcell17eq).symm
        · exact hcell17
        · exact congrArg Cell.kind hcell17eq
        · exact congrArg Cell.purpose hcell17eq
        · exact (by rw [(congrArg Cell.size hcell17eq).trans hsize]; exact ⟨Nat.succ_pos 511, le_refl 512⟩)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · exact fun h => absurd h (by omega)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by omega)
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x.1 = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 54 = pBigBase + 15 ∨ pBigBase + 54 = pBigBase + 16))
          (fun b => hcells17 b) hu.noncesWeak hu.noncesStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            (pBigBase + 54 = pBigBase + 15 ∨ pBigBase + 54 = pBigBase + 16 ∨ pBigBase + 54 = pBigBase + 133))
          (fun b => hcells17 b) hu.keysUsedWeak hu.keysUsedStrict
          (fun x _ hPx => by
            rw [hpc] at hPx; rcases hPx.2 with h | h | h <;> exact absurd (Nat.add_left_cancel h) (by decide))
          (fun cell0 hc0 => by rw [hc0]; rfl) hx hcell
      · intro x hx cell hcell
        exact strict_upd_transfer
          (pnew := fun x => x = (base, (u.ref.cells base).elim 0 (fun cell0 => cell0.gen + 1)) ∧
            pBigBase + 54 = pBigBase + 133)
          (fun b => hcells17 b) hu.keysOnceWeak hu.keysOnceStrict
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
theorem act_quarantineBranch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 54)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[54]? = some (.branch (.num 8) (pBigBase + 56)) := by
    rw [pBigS_quarantine (show (2 : Nat) < 8 by omega)]
    simp only [pBigQuarantineSeg, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 54) =
      some (.branch 8 (pBigBase + 56)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 (pBigBase + 56)).pc = pBigBase + 56 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 56
      omega
    · refine pBigPhase_intro (q := pBigBase + 56) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        intro _
        rcases hu.failCase.1 (by omega) with ⟨h1, -⟩ | ⟨-, h2⟩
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
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hfailJ : PBigFailAt (pBigBase + 55)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 8 ((((u.ctl 0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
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
    · refine pBigPhase_intro (q := pBigBase + 55) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem act_quarantineJump {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 55)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[55]? = some (.jump (pBigBase + 60)) := by
    rw [pBigS_quarantine (show (3 : Nat) < 8 by omega)]
    simp only [pBigQuarantineSeg, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 55) =
      some (.jump (pBigBase + 60)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 60}).pc = pBigBase + 60 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 60
    omega
  · refine pBigPhase_intro (q := pBigBase + 60) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

/-- Act classification at program counter `40` of `p_big`: the value constant. -/
theorem act_quarantine40 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 56)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[56]? = some (.const (.num 2) 7) := by
    rw [pBigS_quarantine (show (4 : Nat) < 8 by omega)]
    simp only [pBigQuarantineSeg, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 56) = some (.const 2 7) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 2 7 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 2 7 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 57) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · refine ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      intro _
      show ((((u.ctl 0).atJoin (elaborateText p_big))).set 2 7 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.reg 2 = 7
      change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 2 (7 % 2 ^ 64) 2 = 7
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
/-- Act classification at program counter `41` of `p_big`: the offset constant. -/
theorem act_quarantine41 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 57)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[57]? = some (.const (.num 3) 0) := by
    rw [pBigS_quarantine (show (5 : Nat) < 8 by omega)]
    simp only [pBigQuarantineSeg, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 57) = some (.const 3 0) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 0 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 3 0 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro (q := pBigBase + 58) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · refine ⟨fun _ => hu.regVals.1 (by omega), ?_, fun h => absurd h (by omega)⟩
      intro _
      show ((((u.ctl 0).atJoin (elaborateText p_big))).set 3 0 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.reg 3 = 0
      change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 3 (0 % 2 ^ 64) 3 = 0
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
