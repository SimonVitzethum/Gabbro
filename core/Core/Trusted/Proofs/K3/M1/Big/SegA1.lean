module

public import Core.Trusted.Proofs.K3.M1.Big.SegHelp3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Act classification of the first segment of `p_big` (assignment K3-W3): the branch
  segment at program counters `3` to `6`. The constant sets register `5`, the branch on
  it is taken to the add at `6`, and the skipped division at `5` is classified for a
  state that nevertheless stands there.
-/

/-- Act classification at the branch segment of `p_big`. -/
theorem act_branch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d cell w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : 3 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 6)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  set pc := (u.ctl 0).pc with hpcEq
  rw [← hpcEq] at hpc hinstr
  obtain ⟨hpc1, hpc2⟩ := hpc
  interval_cases pc
  · -- pc = 3: const 5 1
    have hs : pBigS[0]? = some (.const (.num 5) 1) := by
      rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
      rfl
    have hi : (M.code p_big).instr 3 = some (.const 5 1) := by
      have hh := pBig_instr_at hM hs
      simpa only [elaborateStmt, elaborateOperand] using hh
    rw [hi] at hinstr
    simp only [Option.some.injEq] at hinstr
    subst hinstr
    cases hexec
    have hpcnew : (((u.ctl 0).atJoin (M.code p_big)).set 5 1
        (((u.ctl 0).atJoin (M.code p_big))).ctlLab).next.pc = (u.ctl 0).pc + 1 := rfl
    refine ⟨inv_setStep hu rfl rfl ?_ ?_ ?_, fun st hst => by cases hst⟩
    · exact ctlLab_eq_zero_of_all_zero
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
    · have h1 : (((u.ctl 0).atJoin (M.code p_big)).set 5 1
          (((u.ctl 0).atJoin (M.code p_big))).ctlLab).next.pc = (u.ctl 0).pc + 1 := rfl
      omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · exact ended_convert hu.ended hpcnew (by omega) (by omega)
      · refine ⟨by simp only [updAtSelf]; omega, by simp only [updAtSelf]; omega, fun c' hc' => ?_⟩
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        show (((u.ctl 0).atJoin (M.code p_big)).set 5 1
          (((u.ctl 0).atJoin (M.code p_big))).ctlLab).next.reg 0 = 0
        simp only [Ctl.set]
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 5)]
        exact hu.reg0.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · intro h
        rcases h with h | h
        · show (((u.ctl 0).atJoin (M.code p_big)).set 5 1
            (((u.ctl 0).atJoin (M.code p_big))).ctlLab).next.reg 5 = 1
          simp only [Ctl.set]
          rw [updAtSelf]
          exact mod_two_pow64_of_lt512 (by omega)
        · omega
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
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        exact absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ticket_convert hu.ticketLocks (by omega) (by omega) (by omega) (by omega)
  · -- pc = 4: branch 5 to 6, taken
    have hs : pBigS[1]? = some (.branch (.num 5) 6) := by
      rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 4 = some (.branch 5 6) := by
      have hh := pBig_instr_at hM hs
      simpa only [elaborateStmt, elaborateOperand] using hh
    rw [hi] at hinstr
    simp only [Option.some.injEq] at hinstr
    subst hinstr
    have hreg5 : ((u.ctl 0).atJoin (M.code p_big)).reg 5 = 1 :=
      hu.regVals.2.2.2 (Or.inl hpcEq.symm)
    cases hexec with
    | branchNext rn t hreg0 =>
      rw [hreg5] at hreg0
      cases hreg0
    | branchTaken rn t hregn =>
      have hpcnew : (((u.ctl 0).atJoin (M.code p_big)).branched 5 6).pc =
          (u.ctl 0).pc + 1 := by
        show (6 : Nat) = (u.ctl 0).pc + 1
        omega
      refine ⟨inv_branch hu rfl rfl (by omega) ?_, fun st hst => by cases hst⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · exact ended_convert hu.ended hpcnew (by omega) (by omega)
      · refine ⟨by simp only [updAtSelf]; omega, by simp only [updAtSelf]; omega, fun c' hc' => ?_⟩
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        show (((u.ctl 0).atJoin (M.code p_big)).branched 5 6).reg 0 = 0
        exact hu.reg0.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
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
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        exact absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ticket_convert hu.ticketLocks (by omega) (by omega) (by omega) (by omega)
  · -- pc = 5: div (unreachable from the taken branch, classified for a state there)
    have hs : pBigS[2]? = some (.arith .div (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (2 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 5 = some (.arith .div 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simpa only [elaborateStmt, elaborateOperand] using hh
    rw [hi] at hinstr
    simp only [Option.some.injEq] at hinstr
    subst hinstr
    cases hexec
    have hlab : joinLabel (joinLabel (((u.ctl 0).atJoin (M.code p_big)).lab 5)
        (((u.ctl 0).atJoin (M.code p_big)).lab 5))
        (((u.ctl 0).atJoin (M.code p_big))).ctlLab = 0 := by
      have h1 : ((u.ctl 0).atJoin (M.code p_big)).lab 5 = 0 := (hu.labs 0 5).1
      have h2 : (((u.ctl 0).atJoin (M.code p_big))).ctlLab = 0 :=
        ctlLab_eq_zero_of_all_zero
          (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
      rw [h1, h2, joinLabel_zero_zero, joinLabel_zero_zero]
    have hpcnew : (((u.ctl 0).atJoin (M.code p_big)).set 6
        (ArithOp.div.eval (((u.ctl 0).atJoin (M.code p_big)).reg 5)
          (((u.ctl 0).atJoin (M.code p_big)).reg 5))
        (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code p_big)).lab 5)
          (((u.ctl 0).atJoin (M.code p_big)).lab 5))
          (((u.ctl 0).atJoin (M.code p_big))).ctlLab)).next.pc = (u.ctl 0).pc + 1 := rfl
    refine ⟨inv_setStep hu rfl rfl hlab ?_ ?_, fun st hst => by cases hst⟩
    · omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · exact ended_convert hu.ended hpcnew (by omega) (by omega)
      · refine ⟨by simp only [updAtSelf]; omega, by simp only [updAtSelf]; omega, fun c' hc' => ?_⟩
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        show (((u.ctl 0).atJoin (M.code p_big)).set 6
          (ArithOp.div.eval (((u.ctl 0).atJoin (M.code p_big)).reg 5)
            (((u.ctl 0).atJoin (M.code p_big)).reg 5))
          (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code p_big)).lab 5)
            (((u.ctl 0).atJoin (M.code p_big)).lab 5))
            (((u.ctl 0).atJoin (M.code p_big))).ctlLab)).next.reg 0 = 0
        simp only [Ctl.set]
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 6)]
        exact hu.reg0.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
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
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        exact absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ticket_convert hu.ticketLocks (by omega) (by omega) (by omega) (by omega)
  · -- pc = 6: add
    have hs : pBigS[3]? = some (.arith .add (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (3 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 6 = some (.arith .add 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simpa only [elaborateStmt, elaborateOperand] using hh
    rw [hi] at hinstr
    simp only [Option.some.injEq] at hinstr
    subst hinstr
    cases hexec
    have hlab : joinLabel (joinLabel (((u.ctl 0).atJoin (M.code p_big)).lab 5)
        (((u.ctl 0).atJoin (M.code p_big)).lab 5))
        (((u.ctl 0).atJoin (M.code p_big))).ctlLab = 0 := by
      have h1 : ((u.ctl 0).atJoin (M.code p_big)).lab 5 = 0 := (hu.labs 0 5).1
      have h2 : (((u.ctl 0).atJoin (M.code p_big))).ctlLab = 0 :=
        ctlLab_eq_zero_of_all_zero
          (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
      rw [h1, h2, joinLabel_zero_zero, joinLabel_zero_zero]
    have hpcnew : (((u.ctl 0).atJoin (M.code p_big)).set 6
        (ArithOp.add.eval (((u.ctl 0).atJoin (M.code p_big)).reg 5)
          (((u.ctl 0).atJoin (M.code p_big)).reg 5))
        (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code p_big)).lab 5)
          (((u.ctl 0).atJoin (M.code p_big)).lab 5))
          (((u.ctl 0).atJoin (M.code p_big))).ctlLab)).next.pc = (u.ctl 0).pc + 1 := rfl
    refine ⟨inv_setStep hu rfl rfl hlab ?_ ?_, fun st hst => by cases hst⟩
    · omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · exact ended_convert hu.ended hpcnew (by omega) (by omega)
      · refine ⟨by simp only [updAtSelf]; omega, by simp only [updAtSelf]; omega, fun c' hc' => ?_⟩
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        show (((u.ctl 0).atJoin (M.code p_big)).set 6
          (ArithOp.add.eval (((u.ctl 0).atJoin (M.code p_big)).reg 5)
            (((u.ctl 0).atJoin (M.code p_big)).reg 5))
          (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code p_big)).lab 5)
            (((u.ctl 0).atJoin (M.code p_big)).lab 5))
            (((u.ctl 0).atJoin (M.code p_big))).ctlLab)).next.reg 0 = 0
        simp only [Ctl.set]
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 6)]
        exact hu.reg0.1 (by omega)
      · intro h
        exact absurd h (by omega)
      · intro h
        exact absurd h (by omega)
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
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
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro h
        exact absurd h (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        exact absurd h (by omega)
      · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · exact ticket_convert hu.ticketLocks (by omega) (by omega) (by omega) (by omega)

end Gabbro.Core.Goal.M1
