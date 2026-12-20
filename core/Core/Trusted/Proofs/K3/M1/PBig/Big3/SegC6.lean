module
public import Core.Trusted.Proofs.K3.M1.PBig.Big3.SegC5
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the swap segment of `p_big` (addresses `32` to `34`): the
  store, the swap and the free of the data cell, and the segment dispatch.
-/
/-- Act classification at program counter `32` of `p_big`: the store. -/
theorem act_swap32 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 44)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[44]? = some (.store (.num 1) (.num 3) (.num 2) .sc 0 1 none) := by
    rw [pBigS_swap (show (6 : Nat) < 9 by omega)]
    simp only [pBigSwapSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 44) = some (.store 1 3 2 .sc 0 1 none) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable, hwrite, cell, hcell, hkind, hpurp, hsize⟩ := hcapdata
  obtain ⟨-, hlabel, hexecf, hlayout, hfit, -⟩ := hu.cells _ cell hcell
  have hreg2 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 2 = 7 := hu.regVals.1 (by omega)
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 0 := hu.regVals.2.1 (by omega)
  have hloclt : ((u.ctl 0).cap 1).loc < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hsize.1) hfit
  have haddr : (((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3 =
      (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc := by
    show wrapLoc ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc +
      (((u.ctl 0).atJoin (elaborateText p_big))).reg 3) = _
    rw [hreg3, Nat.add_zero]
    exact Nat.mod_eq_of_lt hloclt
  have hl2 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 = 0 := (hu.labs 0 2).1
  have hl3 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 3 = 0 := (hu.labs 0 3).1
  have hcapLab1 : (((u.ctl 0).atJoin (elaborateText p_big))).capLab 1 = 0 := (hu.labs 0 1).2.1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 :=
    ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.access 0 (((u.ctl 0).atJoin
      (elaborateText p_big)).cap 1) ⟨0, .write, (((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3,
      .sc, (((u.ctl 0).atJoin (elaborateText p_big))).reg 2, none, 1, 0,
      joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 2)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))⟩ none d)) (.tick 0 d rd),
      upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 45) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun _ => hu.regVals.1 (by omega), fun _ => hu.regVals.2.1 (by omega),
        fun h => absurd h (by omega)⟩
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
  refine ⟨?_, ?_⟩
  · exact inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    refine ⟨(((u.ctl 0).atJoin (elaborateText p_big))).cap 1, ⟨0, .write,
      (((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3, .sc,
      (((u.ctl 0).atJoin (elaborateText p_big))).reg 2, none, 1, 0,
      joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 2)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))⟩, none, d, cell, rfl, rfl, husable,
      hcell, hkind, hsize, hlabel, hexecf, ?_, haddr, rfl, rfl, rfl, ?_, ?_, hu.durRegion⟩
    · rw [haddr]
      show cell.layout ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc -
        (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc) = some (0, 1)
      simp only [Nat.sub_self]
      exact hlayout 0 hsize.1
    · exact joinLabel_eq_zero (joinLabel_eq_zero hl2 hl3) (joinLabel_eq_zero hcapLab1 hctlLab0)
    · intro _
      exact hreg2
/-- Act classification at program counter `33` of `p_big`: the swap. -/
theorem act_swap33 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 45)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[45]? = some (.swap (.num 4) (.num 1) (.num 3) (.num 2) .sc 0 1) := by
    rw [pBigS_swap (show (7 : Nat) < 9 by omega)]
    simp only [pBigSwapSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 45) = some (.swap 4 1 3 2 .sc 0 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable, hwrite, cell, hcell, hkind, hpurp, hsize⟩ := hcapdata
  obtain ⟨-, hlabel, hexecf, hlayout, hfit, -⟩ := hu.cells _ cell hcell
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 0 := hu.regVals.2.1 (by omega)
  have hloclt : ((u.ctl 0).cap 1).loc < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hsize.1) hfit
  have haddr : (((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3 =
      (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc := by
    show wrapLoc ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc +
      (((u.ctl 0).atJoin (elaborateText p_big))).reg 3) = _
    rw [hreg3, Nat.add_zero]
    exact Nat.mod_eq_of_lt hloclt
  have hl3 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 3 = 0 := (hu.labs 0 3).1
  have hcapLab1 : (((u.ctl 0).atJoin (elaborateText p_big))).capLab 1 = 0 := (hu.labs 0 1).2.1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 :=
    ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hcellLabel : cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1) = 0 := by
    have hcell' : u.ref.cells (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc = some cell := hcell
    have hgen : cell.gen = ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1).gen := by
      obtain ⟨-, cellu, hcellu, -, hgenu⟩ := husable
      have hcc : cellu = cell := Option.some.inj (hcellu.symm.trans hcell)
      rw [← hcc]
      exact hgenu.symm
    have hne : cell.state ≠ .freed := by
      obtain ⟨-, cellu, hcellu, hstateu, -⟩ := husable
      have hcc : cellu = cell := Option.some.inj (hcellu.symm.trans hcell)
      rw [← hcc, hstateu]
      intro h
      cases h
    have hcond : cell.gen = ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1).gen ∧
        cell.state ≠ .freed := ⟨hgen, hne⟩
    simp only [cellLabel, hcell', Option.elim_some, if_pos hcond]
    exact hlabel
  have hlb : (joinLabel (joinLabel (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1))
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))) = 0 := by
    exact joinLabel_eq_zero (joinLabel_eq_zero hcellLabel hl3) (joinLabel_eq_zero hcapLab1 hctlLab0)
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 4
      (u.ref.word ((((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3))
      (joinLabel (joinLabel (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1))
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).next).pc = (u.ctl 0).pc + 1 := rfl
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 4
      (u.ref.word ((((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3))
      (joinLabel (joinLabel (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1))
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).next).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.access 0 (((u.ctl 0).atJoin
      (elaborateText p_big)).cap 1) ⟨0, .rmw, (((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3,
      .sc, (((u.ctl 0).atJoin (elaborateText p_big))).reg 2,
      readsFrom u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3), 1, 0,
      joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 2)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))⟩ none d)) (.tick 0 d rd),
      upd u.ctl 0 (((((u.ctl 0).atJoin (elaborateText p_big))).set 4
      (u.ref.word ((((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3))
      (joinLabel (joinLabel (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1))
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).next), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 46) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun _ => hu.regVals.1 (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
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
  refine ⟨?_, ?_⟩
  · exact inv_setStepGen hu rfl rfl hlb rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    refine ⟨(((u.ctl 0).atJoin (elaborateText p_big))).cap 1, ⟨0, .rmw,
      (((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3, .sc,
      (((u.ctl 0).atJoin (elaborateText p_big))).reg 2,
      readsFrom u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).addr 1 3), 1, 0,
      joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 2)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))⟩, none, d, cell, rfl, rfl, husable,
      hcell, hkind, hsize, hlabel, hexecf, ?_, haddr, rfl, rfl, rfl, ?_, ?_, hu.durRegion⟩
    · rw [haddr]
      show cell.layout ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc -
        (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc) = some (0, 1)
      simp only [Nat.sub_self]
      exact hlayout 0 hsize.1
    · have hl2 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 = 0 := (hu.labs 0 2).1
      exact joinLabel_eq_zero (joinLabel_eq_zero hl2 hl3) (joinLabel_eq_zero hcapLab1 hctlLab0)
    · intro h
      cases h
/-- Act classification at program counter `34` of `p_big`: freeing the data cell. -/
theorem act_swap34 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 46)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[46]? = some (.free (.num 1)) := by
    rw [pBigS_swap (show (8 : Nat) < 9 by omega)]
    simp only [pBigSwapSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 46) = some (.free 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcellsF : ∀ b, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d
 (joinLabel (joinLabel (cellLabel u.ref (((u.ctl 0).atJoin (elaborateText p_big)).cap 1))
 (((u.ctl 0).atJoin (elaborateText p_big)).capLab 1)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)))).cells
      b = upd u.ref.cells (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc ((u.ref.cells (((((u.ctl
      0).atJoin (elaborateText p_big))).cap 1)).loc).map fun cell => { cell with state := .freed }) b := fun
      b => rfl
  have hgenstate : ∀ loc cell, ((Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d
 (joinLabel (joinLabel (cellLabel u.ref (((u.ctl 0).atJoin (elaborateText p_big)).cap 1))
 (((u.ctl 0).atJoin (elaborateText p_big)).capLab 1)) (((u.ctl 0).atJoin
     (elaborateText p_big))).ctlLab)))).cells loc = some cell →
      ∃ c0, u.ref.cells loc = some c0 ∧ cell.gen = c0.gen ∧
        (loc = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc → cell.state = .freed) ∧ (loc ≠
            (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc → cell = c0) := by
    intro loc cell hcell
    rw [hcellsF] at hcell
    by_cases h1 : loc = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
    · subst h1
      rw [updAtSelf] at hcell
      cases hcv : u.ref.cells (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc with
      | none => rw [hcv] at hcell; cases hcell
      | some c0 =>
        rw [hcv] at hcell
        simp only [Option.map_some, Option.some.injEq] at hcell
        subst hcell
        exact ⟨c0, rfl, rfl, fun _ => rfl, fun hne => (hne rfl).elim⟩
    · rw [updAtOther _ _ h1] at hcell
      exact ⟨cell, hcell, rfl, fun heq => (h1 heq).elim, fun _ => rfl⟩
  have hcapdata := hu.capLive1.1 (by omega)
  obtain ⟨husable1, hwrite1, cell1, hcell1, hkind1, hpurp1, hsize1⟩ := hcapdata
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.free 0 (((u.ctl 0).atJoin (elaborateText p_big)).cap 1) d
 (joinLabel (joinLabel (cellLabel u.ref (((u.ctl 0).atJoin (elaborateText p_big)).cap 1))
 (((u.ctl 0).atJoin (elaborateText p_big)).capLab 1)) (((u.ctl 0).atJoin
     (elaborateText p_big))).ctlLab))) (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin
         (elaborateText p_big))).next), upd
      u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 47) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1.1) cell hcell
      rcases hu.noncesStrict x hx c0 hc0 with h | h | ⟨-, hwin⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · exact absurd hwin (by omega)
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1) cell hcell
      rcases hu.keysUsedStrict x hx c0 hc0 with h | h | ⟨-, hwin⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · exact absurd hwin (by omega)
    · intro x hx cell hcell
      obtain ⟨c0, hc0, hgen, hfed, hne⟩ := hgenstate (x.1) cell hcell
      rcases hu.keysOnceStrict x hx c0 hc0 with h | h | ⟨-, hwin⟩
      · exact Or.inl (hgen.symm ▸ h)
      · refine Or.inr (Or.inl ?_)
        by_cases hx1 : (x.1) = (((((u.ctl 0).atJoin (elaborateText p_big))).cap 1)).loc
        · intro hliv
          have hf := hfed hx1
          rw [hliv] at hf
          cases hf
        · intro hliv
          exact h (by rw [← hne hx1]; exact hliv)
      · exact absurd hwin (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  refine ⟨?_, ?_⟩
  exact inv_freeStep hu rfl rfl hpcge (by
    obtain ⟨-, cell, hcellEq, hstateEq, hgenEq⟩ := husable1
    exact ⟨cell, hcellEq, hgenEq.symm, by rw [hstateEq]; decide⟩) hphase
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
    refine ⟨((u.ctl 0).atJoin (elaborateText p_big)).cap 1, d, _, rfl, ?_, ?_⟩
    · exact husable1
    · exact Or.inl hwrite1
/-- Act classification at the swap segment of `p_big`. -/
theorem act_swap {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 38 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 46)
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
    exact act_swap28 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swap29 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swapBranch hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swapJump hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swap30 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swap31 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swap32 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swap33 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_swap34 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
