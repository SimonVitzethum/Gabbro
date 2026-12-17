module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Occurs485
public import Core.Trusted.Goal.StatementBase

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- NV:491 instance for `p_big`: the `step` choice occurs. -/
theorem k3m1_nv491_big_step {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
      Reaches (M.step p h) (M.init p) s ∧
      M.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
      ch'.ctorIdx = TChoice.step.ctorIdx ∧ TakenWhole n sc := by
  obtain ⟨h, hrows, hf, hc, hpw, hspecw, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 0 (by omega)
    (by have hb := pBigBase_eq; omega)
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.started 0]
    rfl
  have hended0 : u.ref.ended 0 = false := hu.ended.2.1 (by omega)
  have hout0 : (M.decl p_big).outside 0 = false := pBig_declAt.1.2 0 (by decide)
  have hfin : ¬ CodeFinal (M.decl p_big) u := by
    intro hfin
    have hend := hfin 0 hstarted0 hout0
    rw [hended0] at hend
    cases hend
  have hs : pBigS[0]? = some (.const (.num 5) 1) := by
    rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.const 5 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have htrans : ∃ w' ds', Transient (M.code p_big) h u.ref 0 u.wallTimeline [] [] 1
      {u.ctl 0 with pc := (u.ctl 0).pc}
      (u.uarch (h.timingCell (u.ref.dom 0))) w' ds' [.step] :=
    ⟨_, _, Transient.step hinstr (by simp only [Instr.transient]) (by simp only [Instr.passable]) (by intro cr hc; cases hc)
      (@Exec.const h u.ref 0 _ _ u.wallTimeline 5 1) Transient.stop⟩
  obtain ⟨w', ds', htrans⟩ := htrans
  have hstep : CStep (M.code p_big) (M.decl p_big) h u
      (some (.spec 0 (u.ctl 0).pc 1 (h.timingCell (u.ref.dom 0)) w' [.step] ds'))
      ⟨(Step.spec 0 (u.ctl 0).pc 1 (h.timingCell (u.ref.dom 0)) w' [.step]
          ds').apply u.ref,
        u.ctl,
        upd u.uarch (h.timingCell (u.ref.dom 0)) w',
        u.timeline ++ [(0, u.ref.dom 0, ds')]⟩ :=
    CStep.spec hfin hout0 hstarted0 hended0 rfl (by omega) htrans
  have hstepM : M.step p_big h u _ _ := hstep
  exact ⟨p_big, h, hacc, hrows, u, _, 0, _, 1, _, w', .step, [.step], ds',
    hreach, hstepM, List.mem_cons_self,
    by simp only [TChoice.ctorIdx], ⟨rfl, by omega, rfl⟩⟩


end Gabbro.Core.Goal.M1
