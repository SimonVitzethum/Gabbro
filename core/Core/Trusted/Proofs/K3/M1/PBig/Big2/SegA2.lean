module
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegA6
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- The phase bundle at program counter `6` of `p_big` after its segment step. -/
theorem phase_branch5 {u : CSys} {d w : Nat} {rd : Bool} (hu : PBigInv u)
    (hpc : (u.ctl 0).pc = pBigBase + 2)
    (hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.div.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1) :
    PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
        (ArithOp.div.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl
        0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next,
        upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
  refine pBigPhase_intro (q := pBigBase + 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · exact ⟨fun _ => hu.reg0.1 (by omega), fun h => absurd h (by omega),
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

/-- Act classification at program counter `5` of `p_big`: the skipped division, for a state there. -/
theorem act_branch5 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 2)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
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
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 ∨ (joinLabel (joinLabel
          (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 1 <<< 64 := by
    have h1r : (((u.ctl 0).atJoin (elaborateText p_big))).lab 5 = 0 ∨ (((u.ctl 0).atJoin (elaborateText p_big))).lab 5
        = 1 <<< 64 := (hu.labs 0 5).1
    have h2r : ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab = 0 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big)))).ctlLab = 1 <<< 64 :=
      ctlLab_mem_of_mem
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
    exact joinLabel_mem (joinLabel_mem h1r h1r) h2r
  refine ⟨?_, fun st hst => by cases hst⟩
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.div.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc := by omega
  exact inv_setStep hu rfl rfl hlab hpcge
    (phase_branch5 hu hpc hpcnew)
end Gabbro.Core.Goal.M1
