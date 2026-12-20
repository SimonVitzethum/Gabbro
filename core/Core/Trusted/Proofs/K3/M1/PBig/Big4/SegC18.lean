module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.SegC17
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp8
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.K3.M1.PBig.Big4a.SegC18a
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the grant segment of `p_big` (addresses `70` to `73`): the
  size constant, the allocation, and the two destination constants.
-/
theorem act_grantBranch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 96)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[96]? = some (.branch (.num 9) (pBigBase + 98)) := by
    rw [pBigS_grant (show (2 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 96) =
      some (.branch 9 (pBigBase + 98)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec with
  | branchTaken r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 (pBigBase + 98)).pc = pBigBase + 98 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 98
      omega
    · refine pBigPhase_intro (q := pBigBase + 98) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide)⟩
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun _ => hu.regVals.2.2.1 (by omega)⟩
      · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
      · refine ⟨?_, fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
              fun h => absurd h (by (try simp only [pBigBase_eq]); decide)⟩
        intro _
        rcases hu.failCase.2.2.2.2.2.1 (by omega) with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact (hregn h1).elim
        · exact h2
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
              fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
              fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
  | branchNext r t hregn =>
    have hpcnew : ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 ((((u.ctl 0).atJoin (elaborateText
        p_big))).pc + 1)).pc = (u.ctl 0).pc + 1 := rfl
    have hfailJ : PBigFailAt (pBigBase + 97)
        ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 9 ((((u.ctl
            0).atJoin (elaborateText p_big))).pc + 1)),
        upd u.uarch 0 w, u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
      unfold PBigFailAt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro _
        refine Or.inl ⟨hregn, ?_⟩
        rcases hu.failCase.2.2.2.2.2.1 (by omega) with ⟨-, hcap⟩ | ⟨hreg1, -⟩
        · exact hcap
        · have h01 : (0 : Nat) = 1 := hregn.symm.trans hreg1
          exact absurd h01 (by decide)
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro h
        exact absurd h.1 (by omega)
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro h
        exact absurd h (by (try simp only [pBigBase_eq]); decide)
      · intro _
        exact Or.inl hregn
      · intro _
        exact hregn
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · exact Nat.le_succ _
    · refine pBigPhase_intro (q := pBigBase + 97) (hfail := hfailJ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew.trans (by omega)
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide), fun _ => hu.reg0.2.1 (by omega),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide)⟩
      · exact ⟨fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega),
          fun _ => hu.regVals.2.2.1 (by omega)⟩
      · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
              fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide)⟩
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
              fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
      · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
      · exact fun _ => hu.askedCount (by omega)
      · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
              fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
          fun h => absurd h (by (try simp only [pBigBase_eq]); decide), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `29` of `p_big`: the jump past the alloc-free
    segment on allocation failure. -/
theorem act_grantJump {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 97)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[97]? = some (.jump (pBigBase + 100)) := by
    rw [pBigS_grant (show (3 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 97) =
      some (.jump (pBigBase + 100)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : ({(((u.ctl 0).atJoin (elaborateText p_big))) with pc := pBigBase + 100}).pc = pBigBase + 100 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_jumpStep0 hu rfl rfl ?_ ?_
  · show (u.ctl 0).pc ≤ pBigBase + 100
    omega
  · refine pBigPhase_intro (q := pBigBase + 100) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      exact pcRange_other hu hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide), fun _ => hu.reg0.2.1 (by omega),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide)⟩
    · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide)⟩
    · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
    · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
            fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide)⟩
    · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
            fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
    · exact ⟨fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by intro hh; simp only [pBigBase_eq] at hh; omega)⟩
    · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
    · exact fun _ => hu.askedCount (by omega)
    · exact fun h => absurd h (by (try simp only [pBigBase_eq]); decide)
    · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
            fun h => absurd h (by (try simp only [pBigBase_eq]); decide),
        fun h => absurd h (by (try simp only [pBigBase_eq]); decide), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩

/-- Act classification at program counter `72` of `p_big`: the destination constant. -/
theorem act_grant72 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 98)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[98]? = some (.const (.num 3) 1) := by
    rw [pBigS_grant (show (4 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 98) = some (.const 3 1) := by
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
  · refine pBigPhase_intro (q := pBigBase + 99) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at program counter `73` of `p_big`: the final constant, register `3` set to `1` again. -/
theorem act_grant73 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 99)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[99]? = some (.const (.num 3) 1) := by
    rw [pBigS_grant (show (5 : Nat) < 6 by omega)]
    simp only [pBigGrantSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 99) = some (.const 3 1) := by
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
  · refine pBigPhase_intro (q := pBigBase + 100) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
/-- Act classification at the grant segment of `p_big`. -/
theorem act_grant {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : pBigBase + 94 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 99)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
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
    exact act_grant71 hM hu rfl h hinstr' hexec hpw
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grantBranch hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grantJump hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant72 hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_grant73 hM hu rfl h hinstr' hexec
end Gabbro.Core.Goal.M1
