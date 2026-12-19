module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.StepFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegA5
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegB1
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Act classification of the entry segment of `p_big` at a free invariant state:
  the constant, the taken branch, the skipped division and the addition of the
  branch segment (pushing register `0` through untouched, since none of these
  instructions reads or writes it), and the size constant at `pBigBase + 4`,
  which writes register `0` and so re-establishes the canonical clause from
  there on. The proofs are the canonical segment proofs with the free phase
  bundle and the free preservation helpers; the register-5 fact at the branch
  comes from the invariant, whose register-5 clause the constant establishes.
-/

/-- The phase bundle at program counter `6` of `p_big` after its segment step. -/
theorem phase_branch5Free {u : CSys} {d w : Nat} {rd : Bool} (hu : PBigInvFree u)
    (hpc : (u.ctl 0).pc = pBigBase + 2)
    (hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.div.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1) :
    PBigPhaseFree ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
        (ArithOp.div.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl
        0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next,
        upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
  refine pBigPhase_intro_free (q := pBigBase + 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hpcnew.trans (by omega)
  · exact ended_convert hu.ended (by omega) (by omega)
  · refine ⟨by omega, by omega, ?_⟩
    intro c' hc'
    change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.div.eval (((u.ctl
        0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
        (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next) c').pc = pBigBase
    rw [updAtOther _ _ hc']
    exact hu.pcRange.2.2 c' hc'
  · exact dom_convert hu.dom (by omega) (by omega)
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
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
/-- The phase bundle at program counter `7` of `p_big` after its segment step. -/
theorem phase_branch6Free {u : CSys} {d w : Nat} {rd : Bool} (hu : PBigInvFree u)
    (hpc : (u.ctl 0).pc = pBigBase + 3)
    (hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1) :
    PBigPhaseFree ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
        (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl
        0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next,
        upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
  refine pBigPhase_intro_free (q := pBigBase + 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hpcnew.trans (by omega)
  · exact ended_convert hu.ended (by omega) (by omega)
  · refine ⟨by omega, by omega, ?_⟩
    intro c' hc'
    change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
        0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
        (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next) c').pc = pBigBase
    rw [updAtOther _ _ hc']
    exact hu.pcRange.2.2 c' hc'
  · exact dom_convert hu.dom (by omega) (by omega)
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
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
/-- Act classification at program counter `3` of `p_big`: the constant. -/
theorem act_branch3Free {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInvFree u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInvFree ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[0]? = some (.const (.num 5) 1) := by
    rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase) = some (.const 5 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStepFree hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_eq_zero_of_all_zero
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro_free (q := pBigBase + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      change ((upd u.ctl 0 (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next)) c').pc = pBigBase
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · exact fun _ => by
        change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 5 (1 % 2 ^ 64) 5 = 1
        rw [updAtSelf]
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
/-- The other contexts keep program counter `pBigBase` after a control update at
    context `0`, free version. -/
theorem pcRange_other_free {u : CSys} {X : Ctl} (hu : PBigInvFree u) {c : Ctx} (hc : c ≠ 0) :
    ((upd u.ctl 0 X) c).pc = pBigBase := by
  rw [updAtOther _ _ hc]
  exact hu.pcRange.2.2 c hc

/-- Act classification at program counter `4` of `p_big`: the taken branch. -/
theorem act_branch4Free {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInvFree u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 1)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInvFree ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[1]? = some (.branch (.num 5) (pBigBase + 3)) := by
    rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 1) = some (.branch 5 (pBigBase + 3)) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have hreg5 : ((u.ctl 0).atJoin (elaborateText p_big)).reg 5 = 1 :=
    hu.regVals.2.2.2 (Or.inl hpc)
  cases hexec with
  | branchNext _ _ hreg0 =>
    rw [hreg5] at hreg0
    cases hreg0
  | branchTaken _ _ hregn =>
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 (pBigBase + 3))).pc = pBigBase + 3 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branchFree hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 3
      omega
    · refine pBigPhase_intro_free (q := pBigBase + 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hpcnew
      · exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨by omega, by omega, ?_⟩
        intro c' hc'
        exact pcRange_other_free hu hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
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
/-- Act classification at program counter `5` of `p_big`: the skipped division, for a state there. -/
theorem act_branch5Free {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInvFree u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 2)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInvFree ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[2]? = some (.arith .div (.num 6) (.num 5) (.num 5)) := by
    rw [pBigS_branch (show (2 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 2) = some (.arith .div 6 5 5) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.div.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
      (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
      (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1 := rfl
  have hlab : (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 := by
    have h1r : (((u.ctl 0).atJoin (elaborateText p_big))).lab 5 = 0 := (hu.labs 0 5).1
    have h2r : ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab = 0 :=
      ctlLab_eq_zero_of_all_zero
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
    exact joinLabel_eq_zero (joinLabel_eq_zero h1r h1r) h2r
  refine ⟨?_, fun st hst => by cases hst⟩
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.div.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc := by omega
  exact inv_setStepFree hu rfl rfl hlab hpcge
    (phase_branch5Free hu hpc hpcnew)
/-- Act classification at program counter `6` of `p_big`: the add. -/
theorem act_branch6Free {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInvFree u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 3)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInvFree ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[3]? = some (.arith .add (.num 6) (.num 5) (.num 5)) := by
    rw [pBigS_branch (show (3 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 3) = some (.arith .add 6 5 5) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
      (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
      (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1 := rfl
  have hlab : (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 := by
    have h1r : (((u.ctl 0).atJoin (elaborateText p_big))).lab 5 = 0 := (hu.labs 0 5).1
    have h2r : ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab = 0 :=
      ctlLab_eq_zero_of_all_zero
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
    exact joinLabel_eq_zero (joinLabel_eq_zero h1r h1r) h2r
  refine ⟨?_, fun st hst => by cases hst⟩
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc := by omega
  exact inv_setStepFree hu rfl rfl hlab hpcge
    (phase_branch6Free hu hpc hpcnew)
/-- Act classification at the branch segment of `p_big`. -/
theorem act_branchFree {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInvFree u) (hc0 : c = 0)
    (hpc : pBigBase ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 3)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInvFree ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  obtain ⟨hpc1, hpc2⟩ := hpc
  rw [pBigBase_eq] at hpc1 hpc2
  interval_cases h : (u.ctl 0).pc
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_branch3Free hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_branch4Free hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_branch5Free hM hu rfl h hinstr' hexec
  · have hinstr' : (M.code p_big).instr ((u.ctl 0).pc) = some i := by
      rw [h]
      exact hinstr
    exact act_branch6Free hM hu rfl h hinstr' hexec
/-- Act classification at program counter `7` of `p_big`: the size constant. -/
theorem act_crypto7Free {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInvFree u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 4)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInvFree ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[4]? = some (.const (.num 0) 512) := by
    rw [pBigS_cryptoWrap (show (0 : Nat) < 18 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase + 4) = some (.const 0 512) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512 (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStepFree hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_eq_zero_of_all_zero
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · refine pBigPhase_intro_free (q := pBigBase + 5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpcnew.trans (by omega)
    · exact ended_convert hu.ended (by omega) (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      intro c' hc'
      change ((upd u.ctl 0 (((((u.ctl 0).atJoin (elaborateText p_big))).set 0 512
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next)) c').pc = pBigBase
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · exact dom_convert hu.dom (by omega) (by omega)
    · exact ⟨fun h => absurd h (by omega), fun _ => by
        change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 0 (512 % 2 ^ 64) 0 = 512
        rw [updAtSelf], fun h => absurd h (by omega)⟩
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
