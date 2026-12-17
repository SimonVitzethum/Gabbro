module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Occurs485
public import Core.Trusted.Goal.StatementBase

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Transient occurrences at NV:491 for `p_big` (assignment K3-NV), in the literal
  form of `Goal/StatementNonVacuous.lean:491`: the `step`, `redirect`, `alloc`
  and `forward` choices occur in whole transient runs. The `stale` and `current`
  choices cannot occur at `p_big` under its selected rows (row `5` forces
  `storeBypass = false`, row `15` forces `bufferSampling = false`, row `12`
  forces `specFollowsCode = true`); `pBig_rows_fields` states exactly that.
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

/-- NV:491 instance for `p_big`: the `redirect` choice occurs. -/
theorem k3m1_nv491_big_redirect {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
      Reaches (M.step p h) (M.init p) s ∧
      M.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
      ch'.ctorIdx = (TChoice.redirect 0).ctorIdx ∧ TakenWhole n sc := by
  obtain ⟨h, hrows, hf, hc, hpw, hspecw, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 1 (by omega) (by have hb := pBigBase_eq; omega)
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
  have hs1 : pBigS[1]? = some (.branch (.num 5) 9) := by
    rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr1 : (M.code p_big).instr (u.ctl 0).pc = some (.branch 5 9) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs1
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hs2 : pBigS[2]? = some (.arith .div (.num 6) (.num 5) (.num 5)) := by
    rw [pBigS_branch (show (2 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr2 : (M.code p_big).instr (pBigBase + 2) = some (.arith .div 6 5 5) := by
    have hh := pBig_instr_at hM hs2
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have htrans : ∃ w' ds', Transient (M.code p_big) h u.ref 0 u.wallTimeline [] [] 1
      (u.ctl 0)
      (u.uarch (h.timingCell (u.ref.dom 0))) w' ds'
      [.redirect ((u.ctl 0).pc + 1), .step] := by
    have hinstr2' : (M.code p_big).instr ({u.ctl 0 with pc := (u.ctl 0).pc + 1}.pc) =
        some (.arith .div 6 5 5) := by
      show (M.code p_big).instr ((u.ctl 0).pc + 1) = some (.arith .div 6 5 5)
      rw [hpcu]
      exact hinstr2
    exact ⟨_, _, Transient.redirect ((u.ctl 0).pc + 1)
      (by intro _; exact Or.inl ⟨5, 9, hinstr1, Or.inr rfl⟩)
      (Transient.step hinstr2' (by simp only [Instr.transient]) (by simp only [Instr.passable]) (by intro cr hc; cases hc)
        (@Exec.arith h u.ref 0 {u.ctl 0 with pc := (u.ctl 0).pc + 1}
        (h.dur (.arith .div 6 5 5) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView {u.ctl 0 with pc := (u.ctl 0).pc + 1} (.arith .div 6 5 5)))
        u.wallTimeline .div 6 5 5) Transient.stop)⟩
  obtain ⟨w', ds', htrans⟩ := htrans
  have hstep : CStep (M.code p_big) (M.decl p_big) h u
      (some (.spec 0 (u.ctl 0).pc 1 (h.timingCell (u.ref.dom 0)) w'
        [.redirect ((u.ctl 0).pc + 1), .step] ds'))
      ⟨(Step.spec 0 (u.ctl 0).pc 1 (h.timingCell (u.ref.dom 0)) w'
          [.redirect ((u.ctl 0).pc + 1), .step] ds').apply u.ref,
        u.ctl,
        upd u.uarch (h.timingCell (u.ref.dom 0)) w',
        u.timeline ++ [(0, u.ref.dom 0, ds')]⟩ :=
    CStep.spec hfin hout0 hstarted0 hended0 rfl (by omega) htrans
  have hstepM : M.step p_big h u _ _ := hstep
  exact ⟨p_big, h, hacc, hrows, u, _, 0, _, 1, _, w', .redirect ((u.ctl 0).pc + 1),
    [.redirect ((u.ctl 0).pc + 1), .step], ds', hreach, hstepM,
    List.mem_cons_self,
    rfl, ⟨rfl, by omega, rfl⟩⟩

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

/-- NV:491 instance for `p_big`: the `forward` choice occurs. -/
theorem k3m1_nv491_big_forward {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
      Reaches (M.step p h) (M.init p) s ∧
      M.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
      ch'.ctorIdx = (TChoice.forward 0).ctorIdx ∧ TakenWhole n sc := by
  obtain ⟨h, hrows, hf, hc, hpw, hspecw, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 22 (by omega) (by have hb := pBigBase_eq; omega)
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
  have hs22 : pBigS[22]? = some (.store (.num 1) (.num 3) (.num 2) .sc 0 1 none) := by
    rw [pBigS_access (show (4 : Nat) < 7 by omega)]
    simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  have hinstr22 : (M.code p_big).instr (u.ctl 0).pc =
      some (.store 1 3 2 .sc 0 1 none) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs22
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hs23 : pBigS[23]? = some (.load (.num 3) (.num 1) (.num 3) .sc 0 1) := by
    rw [pBigS_access (show (5 : Nat) < 7 by omega)]
    simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  have hinstr23 : (M.code p_big).instr (pBigBase + 23) =
      some (.load 3 1 3 .sc 0 1) := by
    have hh := pBig_instr_at hM hs23
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have htrans : ∃ w' ds', Transient (M.code p_big) h u.ref 0 u.wallTimeline [] [] 2
      (u.ctl 0)
      (u.uarch (h.timingCell (u.ref.dom 0))) w' ds' [.step, .forward 0] := by
    have hinstr23' : (M.code p_big).instr ((u.ctl 0).next.pc) =
        some (.load 3 1 3 .sc 0 1) := by
      show (M.code p_big).instr ((u.ctl 0).pc + 1) = some (.load 3 1 3 .sc 0 1)
      rw [hpcu]
      exact hinstr23
    exact ⟨_, _, Transient.step hinstr22 (by simp only [Instr.transient]) (by simp only [Instr.passable]) (by intro cr hc; cases hc)
      (@Exec.store h u.ref 0 (u.ctl 0)
        (h.dur (.store 1 3 2 .sc 0 1 none) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.store 1 3 2 .sc 0 1 none)))
        u.wallTimeline 1 3 2 .sc 0 1 none)
      (Transient.forward (lb := 0) 0 hinstr23' rfl (Or.inl rfl) Transient.stop)⟩
  obtain ⟨w', ds', htrans⟩ := htrans
  have hstep : CStep (M.code p_big) (M.decl p_big) h u
      (some (.spec 0 (u.ctl 0).pc 2 (h.timingCell (u.ref.dom 0)) w'
        [.step, .forward 0] ds'))
      ⟨(Step.spec 0 (u.ctl 0).pc 2 (h.timingCell (u.ref.dom 0)) w'
          [.step, .forward 0] ds').apply u.ref,
        u.ctl,
        upd u.uarch (h.timingCell (u.ref.dom 0)) w',
        u.timeline ++ [(0, u.ref.dom 0, ds')]⟩ :=
    CStep.spec hfin hout0 hstarted0 hended0 rfl (by omega) htrans
  have hstepM : M.step p_big h u _ _ := hstep
  exact ⟨p_big, h, hacc, hrows, u, _, 0, _, 2, _, w', .forward 0,
    [.step, .forward 0], ds', hreach, hstepM,
    List.mem_cons_of_mem _ List.mem_cons_self,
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



end Gabbro.Core.Goal.M1
