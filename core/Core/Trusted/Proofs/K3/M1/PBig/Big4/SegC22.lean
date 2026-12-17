module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4a.SegC21b
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the ctEq segment of `p_big` (addresses `82` to `84`): the two
  value constants, and the store into the first data cell, which establishes the
  first stored word of the content clause.
-/
/-- Act classification at program counter `82` of `p_big`: the value constant. -/
theorem act_ctEq82 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 114)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[114]? = some (.const (.num 2) 7) := by
    rw [pBigS_ctEq (show (7 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 114) = some (.const 2 7) := by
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
  · refine pBigPhase_intro (q := pBigBase + 115) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        fun _ => hu.capLive1.2.2.1 (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega),
        fun _ => hu.capDistinct.2.2.2 ⟨by omega, by
          intro hcap4
          obtain ⟨-, hw4, -⟩ := hu.capLive1.2.2.1 (by omega)
          rw [hcap4] at hw4
          exact absurd hw4 (by decide)⟩⟩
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
/-- Act classification at program counter `83` of `p_big`: the offset constant. -/
theorem act_ctEq83 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 115)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[115]? = some (.const (.num 3) 0) := by
    rw [pBigS_ctEq (show (8 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 115) = some (.const 3 0) := by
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
  · refine pBigPhase_intro (q := pBigBase + 116) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        fun _ => hu.capLive1.2.2.1 (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega),
        fun _ => hu.capDistinct.2.2.2 ⟨by omega, by
          intro hcap4
          obtain ⟨-, hw4, -⟩ := hu.capLive1.2.2.1 (by omega)
          rw [hcap4] at hw4
          exact absurd hw4 (by decide)⟩⟩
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
/-- Act classification at program counter `84` of `p_big`: the store into the first
    cell. -/
theorem act_ctEq84 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 116)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[116]? = some (.store (.num 1) (.num 3) (.num 2) .sc 0 1 none) := by
    rw [pBigS_ctEq (show (9 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 116) = some (.store 1 3 2 .sc 0 1 none) := by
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
  have hl2 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 2 =
      1 <<< 64 := (hu.labs 0 2).1
  have hl3 : (((u.ctl 0).atJoin (elaborateText p_big))).lab 3 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 3 =
      1 <<< 64 := (hu.labs 0 3).1
  have hcapLab1 : (((u.ctl 0).atJoin (elaborateText p_big))).capLab 1 = 0 ∨ (((u.ctl 0).atJoin (elaborateText
      p_big))).capLab 1 = 1 <<< 64 := (hu.labs 0 1).2.1
  have hctlLab0 : (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab = 0 ∨ (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab = 1 <<< 64 :=
    ctlLab_mem_of_mem (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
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
    refine pBigPhase_intro (q := pBigBase + 117) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
        fun h => absurd h (by omega),
        fun _ => hu.capDistinct.2.2.2 ⟨by omega, by
          intro hcap4
          obtain ⟨-, hw4, -⟩ := hu.capLive1.2.2.1 (by omega)
          rw [hcap4] at hw4
          exact absurd hw4 (by decide)⟩⟩
    · refine ⟨?_, fun h => absurd h (by omega)⟩
      intro _
      refine ⟨?_, fun h => absurd h (by omega)⟩
      show upd u.ref.word _ _ (((u.ctl 0).atJoin (elaborateText p_big)).cap 1).loc = 7
      rw [haddr, updAtSelf]
      exact hreg2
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
  · exact inv_nextStep hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpcge hphase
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
    · exact joinLabel_mem (joinLabel_mem hl2 hl3) (joinLabel_mem hcapLab1 hctlLab0)
    · intro _
      exact hreg2
end Gabbro.Core.Goal.M1
