module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Occurs485
public import Core.Trusted.Goal.StatementBase

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Transient occurrences at NV:491 for `p_big` (assignment K3-NV), in the literal
  form of `Goal/StatementNonVacuous.lean:491`: the `step` and `alloc` choices
  occur in whole transient runs. The `stale` and `current` choices cannot occur
  at `p_big` under its selected rows (row `5` forces `storeBypass = false`, row
  `15` forces `bufferSampling = false`, row `12` forces `specFollowsCode =
  true`); `pBig_rows_fields` states exactly that.
-/

/-- The hardware fields the selected rows of `p_big` fix: no store bypass and no
    buffer sampling, speculation follows the code, and memory is reliable. Hence
    no transient run of `p_big` on row-satisfying hardware takes a `stale` or a
    `current` choice. -/
theorem pBig_rows_fields {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_big h) :
    h.storeBypass = false ∧ h.bufferSampling = false ∧ h.specFollowsCode = true ∧
      h.faults = false := by
  have hmac : ∃ pc r k d pu, (M.code p_big).instr pc = some (.mac r k d pu) := by
    have hs : pBigS[93]? = some (.mac (.num 6) (.num 1) (.num 2) 3) := by
      rw [pBigS_mac (show (3 : Nat) < 5 by omega)]
      simp only [pBigMacSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact ⟨pBigBase + 93, 6, 1, 2, 3, hh⟩
  have hct : ∃ pc r a b, (M.code p_big).instr pc = some (.ctEq r a b) := by
    have hs : pBigS[83]? = some (.ctEq (.num 6) (.num 1) (.num 4)) := by
      rw [pBigS_ctEq (show (7 : Nat) < 10 by omega)]
      simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact ⟨pBigBase + 83, 6, 1, 4, hh⟩
  have hblindEq : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false =
      false := by
    rw [pBig_text.2.2.1]
    rfl
  have hblind : ¬ (((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false =
      true) := by
    rw [hblindEq]
    exact Bool.false_ne_true
  have hfaults : (M.decl p_big).faults = none := pBig_declAt.2.2.2.2.2.2.2.2.2.1
  have hrowsEq : M.rowsOf p_big = [32, 304] ++ [5, 10, 12, 15] ++ [5, 15] ++ [] ++
      [7] ++ [3] := by
    simp only [CodeModel.rowsOf, pBig_text.2.1, if_pos (Or.inl hmac), if_pos hct,
      hblind, if_pos hfaults, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have h5m : 5 ∈ M.rowsOf p_big := by
    rw [hrowsEq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))
  have h12m : 12 ∈ M.rowsOf p_big := by
    rw [hrowsEq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have h15m : 15 ∈ M.rowsOf p_big := by
    rw [hrowsEq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))))
  have h3m : 3 ∈ M.rowsOf p_big := by
    rw [hrowsEq]
    exact List.mem_append_right _ List.mem_cons_self
  exact ⟨(hrows.1 5 h5m).2.2, hrows.1 15 h15m, hrows.1 12 h12m, hrows.1 3 h3m⟩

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
      (u.ctl 0)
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
    rfl, ⟨rfl, by omega, rfl⟩⟩

/-- NV:485 instance: a transient (`spec`) step occurs. -/
theorem k3m1_nv485_big_spec {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s e t r',
      Reaches (M.step p h) (M.init p) s ∧ M.step p h s e t ∧
      r' ∈ CEv.emit e ∧
      r'.ctorIdx = (Step.spec 0 0 0 0 0 [] 0).ctorIdx := by
  obtain ⟨p0, h, hacc0, hrows, s, t, c, pc, n, cell, w, -, sc, ds,
    hreach, hstep, -, -, -⟩ := k3m1_nv491_big_step hM hacc
  exact ⟨p0, h, hacc0, hrows, s, _, t, .spec c pc n cell w sc ds, hreach, hstep,
    List.mem_singleton_self _, rfl⟩




/-- NV:491 instance for `p_big`: the `alloc` choice occurs. -/
theorem k3m1_nv491_big_alloc {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
      Reaches (M.step p h) (M.init p) s ∧
      M.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
      ch'.ctorIdx = (TChoice.alloc 0).ctorIdx ∧ TakenWhole n sc := by
  obtain ⟨h, hrows, hf, hc, hpw, hspecw, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 5 (by omega) (by have hb := pBigBase_eq; omega)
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
  have hs : pBigS[5]? = some (.alloc (.num 1) (.num 0) 0 1 3 false) := by
    rw [pBigS_cryptoWrap (show (1 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc =
      some (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have htrans : ∃ w' ds', Transient (M.code p_big) h u.ref 0 u.wallTimeline [] [] 1
      (u.ctl 0)
      (u.uarch (h.timingCell (u.ref.dom 0))) w' ds' [.alloc 0] :=
    ⟨_, _, Transient.alloc 0 hinstr Transient.stop⟩
  obtain ⟨w', ds', htrans⟩ := htrans
  have hstep : CStep (M.code p_big) (M.decl p_big) h u
      (some (.spec 0 (u.ctl 0).pc 1 (h.timingCell (u.ref.dom 0)) w' [.alloc 0] ds'))
      ⟨(Step.spec 0 (u.ctl 0).pc 1 (h.timingCell (u.ref.dom 0)) w' [.alloc 0]
          ds').apply u.ref,
        u.ctl,
        upd u.uarch (h.timingCell (u.ref.dom 0)) w',
        u.timeline ++ [(0, u.ref.dom 0, ds')]⟩ :=
    CStep.spec hfin hout0 hstarted0 hended0 rfl (by omega) htrans
  have hstepM : M.step p_big h u _ _ := hstep
  exact ⟨p_big, h, hacc, hrows, u, _, 0, _, 1, _, w', .alloc 0, [.alloc 0], ds',
    hreach, hstepM, List.mem_cons_self, rfl,
    ⟨rfl, by omega, rfl⟩⟩


end Gabbro.Core.Goal.M1
