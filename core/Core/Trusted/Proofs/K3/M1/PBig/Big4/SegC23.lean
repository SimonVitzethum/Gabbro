module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC22
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the ctEq segment of `p_big` (addresses `85` and `86`): the
  store into the second data cell, which establishes the second stored word, and
  the constant-time comparison.
-/
/-- Act classification at program counter `85` of `p_big`: the store into the
    second cell. -/
theorem act_ctEq85 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 117)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[117]? = some (.store (.num 4) (.num 3) (.num 2) .sc 0 1 none) := by
    rw [pBigS_ctEq (show (10 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 117) = some (.store 4 3 2 .sc 0 1 none) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc = (u.ctl 0).pc + 1 := rfl
  have hcapdata := hu.capLive1.2.2.1 (by omega)
  obtain ⟨husable, hwrite, cell, hcell, hkind, hpurp, hsize⟩ := hcapdata
  obtain ⟨-, hlabel, hexecf, hlayout, hfit, -⟩ := hu.cells _ cell hcell
  have hreg2 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 2 = 7 := hu.regVals.1 (by omega)
  have hreg3 : (((u.ctl 0).atJoin (elaborateText p_big))).reg 3 = 0 := hu.regVals.2.1 (by omega)
  have hloclt : ((u.ctl 0).cap 4).loc < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hsize.1) hfit
  have haddr : (((u.ctl 0).atJoin (elaborateText p_big))).addr 4 3 =
      (((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc := by
    show wrapLoc ((((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc +
      (((u.ctl 0).atJoin (elaborateText p_big))).reg 3) = _
    rw [hreg3, Nat.add_zero]
    exact Nat.mod_eq_of_lt hloclt
  have hdist : (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc ≠
      (((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc := hu.capDistinct.2.2.2 ⟨by omega, by
        intro hcap4
        obtain ⟨-, hw4, -⟩ := hu.capLive1.2.2.1 (by omega)
        rw [hcap4] at hw4
        exact absurd hw4 (by decide)⟩
  have hl2 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 = 0 := (hu.labs 0 2).1
  have hl3 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 3 = 0 := (hu.labs 0 3).1
  have hcapLab4 : (((u.ctl 0).atJoin (elaborateText p_big))).capLab 4 = 0 := (hu.labs 0 4).2.1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 :=
    ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).next)).pc := by omega
  have hphase : PBigPhase ⟨Step.apply (Step.apply u.ref (.access 0 (((u.ctl 0).atJoin
      (elaborateText p_big)).cap 4) ⟨0, .write, (((u.ctl 0).atJoin (elaborateText p_big))).addr 4 3,
      .sc, (((u.ctl 0).atJoin (elaborateText p_big))).reg 2, none, 1, 0,
      joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 2)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 4)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))⟩ none d)) (.tick 0 d rd),
      upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).next), upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
    refine pBigPhase_intro (q := pBigBase + 118) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        fun _ => hu.capLive1.2.2.1 (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.capDistinct.2.2.2 ⟨by omega, by
          intro hcap4
          obtain ⟨-, hw4, -⟩ := hu.capLive1.2.2.1 (by omega)
          rw [hcap4] at hw4
          exact absurd hw4 (by decide)⟩⟩
    · refine ⟨?_, fun h => absurd h (by omega)⟩
      intro _
      refine ⟨?_, ?_⟩
      · have hb' : upd u.ref.word ((((u.ctl 0).atJoin (elaborateText p_big))).addr 4 3)
          ((((u.ctl 0).atJoin (elaborateText p_big))).reg 2)
          (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc = 7 := by
          rw [haddr, updAtOther _ _ hdist]
          exact (hu.content.1 (by omega)).1
        exact hb'
      · intro _
        have hb' : upd u.ref.word ((((u.ctl 0).atJoin (elaborateText p_big))).addr 4 3)
          ((((u.ctl 0).atJoin (elaborateText p_big))).reg 2)
          (((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc = 7 := by
          rw [haddr, updAtSelf]
          exact hreg2
        exact hb'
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
    refine ⟨(((u.ctl 0).atJoin (elaborateText p_big))).cap 4, ⟨0, .write,
      (((u.ctl 0).atJoin (elaborateText p_big))).addr 4 3, .sc,
      (((u.ctl 0).atJoin (elaborateText p_big))).reg 2, none, 1, 0,
      joinLabel (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).lab 2)
      ((((u.ctl 0).atJoin (elaborateText p_big))).lab 3)) (joinLabel
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 4)
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))⟩, none, d, cell, rfl, rfl, husable,
      hcell, hkind, hsize, hlabel, hexecf, ?_, haddr, rfl, rfl, rfl, ?_, ?_, hu.durRegion⟩
    · rw [haddr]
      show cell.layout ((((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc -
        (((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc) = some (0, 1)
      simp only [Nat.sub_self]
      exact hlayout 0 hsize.1
    · exact joinLabel_eq_zero (joinLabel_eq_zero hl2 hl3) (joinLabel_eq_zero hcapLab4 hctlLab0)
    · intro _
      exact hreg2
/-- Act classification at program counter `86` of `p_big`: the comparison. -/
theorem act_ctEq86 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 118)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[118]? = some (.ctEq (.num 6) (.num 1) (.num 4)) := by
    rw [pBigS_ctEq (show (11 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 118) = some (.ctEq 6 1 4) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hcap1data := hu.capLive1.1 (by omega)
  obtain ⟨husable1, hwrite1, cell1, hcell1, hkind1, hpurp1, hsize1⟩ := hcap1data
  have hcap4data := hu.capLive1.2.2.1 (by omega)
  obtain ⟨husable4, hwrite4, cell4, hcell4, hkind4, hpurp4, hsize4⟩ := hcap4data
  have hlabel1 : cell1.label = 0 := (hu.cells _ cell1 hcell1).2.1
  have hlabel4 : cell4.label = 0 := (hu.cells _ cell4 hcell4).2.1
  have hcellLabel1 : cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1) = 0 := by
    have hcell' : u.ref.cells (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc = some cell1 :=
      hcell1
    have hgen : cell1.gen = ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1).gen := by
      obtain ⟨-, cellu, hcellu, -, hgenu⟩ := husable1
      have hcc : cellu = cell1 := Option.some.inj (hcellu.symm.trans hcell1)
      rw [← hcc]
      exact hgenu.symm
    have hne : cell1.state ≠ .freed := by
      obtain ⟨-, cellu, hcellu, hstateu, -⟩ := husable1
      have hcc : cellu = cell1 := Option.some.inj (hcellu.symm.trans hcell1)
      rw [← hcc, hstateu]
      intro h
      cases h
    have hcond : cell1.gen = ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1).gen ∧
        cell1.state ≠ .freed := ⟨hgen, hne⟩
    simp only [cellLabel, hcell', Option.elim_some, if_pos hcond]
    exact hlabel1
  have hcellLabel4 : cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 4) = 0 := by
    have hcell' : u.ref.cells (((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc = some cell4 :=
      hcell4
    have hgen : cell4.gen = ((((u.ctl 0).atJoin (elaborateText p_big))).cap 4).gen := by
      obtain ⟨-, cellu, hcellu, -, hgenu⟩ := husable4
      have hcc : cellu = cell4 := Option.some.inj (hcellu.symm.trans hcell4)
      rw [← hcc]
      exact hgenu.symm
    have hne : cell4.state ≠ .freed := by
      obtain ⟨-, cellu, hcellu, hstateu, -⟩ := husable4
      have hcc : cellu = cell4 := Option.some.inj (hcellu.symm.trans hcell4)
      rw [← hcc, hstateu]
      intro h
      cases h
    have hcond : cell4.gen = ((((u.ctl 0).atJoin (elaborateText p_big))).cap 4).gen ∧
        cell4.state ≠ .freed := ⟨hgen, hne⟩
    simp only [cellLabel, hcell', Option.elim_some, if_pos hcond]
    exact hlabel4
  have hcapLab1 : (((u.ctl 0).atJoin (elaborateText p_big))).capLab 1 = 0 := (hu.labs 0 1).2.1
  have hcapLab4 : (((u.ctl 0).atJoin (elaborateText p_big))).capLab 4 = 0 := (hu.labs 0 4).2.1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 :=
    ctlLab_eq_zero_of_all_zero (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  have hlb : (joinLabel (joinLabel (joinLabel
      (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1))
      (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 4)))
      (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 4)))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)) = 0 := by
    exact joinLabel_eq_zero (joinLabel_eq_zero (joinLabel_eq_zero hcellLabel1 hcellLabel4)
        (joinLabel_eq_zero
        hcapLab1 hcapLab4)) hctlLab0
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).setRel 6
      (if u.ref.word ((((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc) =
        u.ref.word ((((u.ctl 0).atJoin (elaborateText p_big)).cap 4).loc) then 1 else 0)
      (joinLabel (joinLabel (joinLabel
      (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 1))
      (cellLabel u.ref ((((u.ctl 0).atJoin (elaborateText p_big))).cap 4)))
      (joinLabel ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 1)
      ((((u.ctl 0).atJoin (elaborateText p_big))).capLab 4)))
      ((((u.ctl 0).atJoin (elaborateText p_big))).ctlLab))).next).pc := by
    show (u.ctl 0).pc ≤ (u.ctl 0).pc + 1
    omega
  refine ⟨?_, ?_⟩
  · refine inv_setRelStep hu rfl rfl hlb rfl rfl rfl rfl rfl rfl rfl
      (fun x hx => hu.noncesWeak x hx) (fun x hx => hu.keysUsedWeak x hx)
      (fun x hx => hu.keysOnceWeak x hx) hpcge ?_
    refine pBigPhase_intro (q := pBigBase + 119) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show (u.ctl 0).pc + 1 = pBigBase + 119
      omega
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
        fun _ => hu.capLive1.2.2.1 (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.capDistinct.2.2.2 ⟨by omega, by
          intro hcap4
          obtain ⟨-, hw4, -⟩ := hu.capLive1.2.2.1 (by omega)
          rw [hcap4] at hw4
          exact absurd hw4 (by decide)⟩⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact fun h => absurd h (by omega)
    · exact fun _ => hu.askedCount (by omega)
    · intro _
      refine ⟨rfl, ?_⟩
      show upd (((u.ctl 0).atJoin (elaborateText p_big))).reg 6 _ 6 < 2 ^ 64
      rw [updAtSelf]
      split
      · exact Nat.mod_lt _ (by omega)
      · exact Nat.mod_lt _ (by omega)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  · intro st hst
    simp only [Option.some.injEq] at hst
    subst hst
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ?_)))))))))))))))))))
    exact ⟨(((u.ctl 0).atJoin (elaborateText p_big))).cap 1,
      (((u.ctl 0).atJoin (elaborateText p_big))).cap 4, d, rfl,
      ⟨cell1, hcell1, hkind1, hsize1⟩, ⟨cell4, hcell4, hkind4, hsize4⟩,
      (hu.content.1 (by omega)).1, (hu.content.1 (by omega)).2 hpc⟩
end Gabbro.Core.Goal.M1
