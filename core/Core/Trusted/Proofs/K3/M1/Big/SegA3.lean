module
public import Core.Trusted.Proofs.K3.M1.Big.SegA2
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `5` of `p_big`: the skipped division, for a state there. -/
theorem act_branch5 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d cell w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 5)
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
  have hi : (elaborateText p_big).instr 5 = some (.arith .div 6 5 5) := by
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
    rw [h1r, h2r, joinLabel_zero_zero, joinLabel_zero_zero]
  refine ⟨?_, fun st hst => by cases hst⟩
  have hpcge : (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.div.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc := by omega
  exact inv_setStep hu rfl rfl hlab hpcge
    (phase_branch5 hu hpc hpcnew)
end Gabbro.Core.Goal.M1
