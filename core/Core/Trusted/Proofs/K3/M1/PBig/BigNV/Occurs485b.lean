module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Reach
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.HwChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Occurrences over machine A at NV:485 for `p_big` at the later segments
  (assignment K3-PB3-r2), in the literal form of
  `Goal/StatementNonVacuous.lean:485`: quarantine, erase, persist, protect,
  revoke, the constant-time comparison, the released send, fence, lock waiting,
  acquisition and release, mark, require, clause, domain switch and ending.
  Every run reaches its step along the success path: every allocation on the
  path succeeds, and at the lock the context first draws its ticket and then
  acquires.
-/

/-- NV:485 instance for `p_big`: a quarantine step occurs. -/
theorem k3m1_nv485_big_quarantine {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.quarantine 0 ⟨0, 0, true⟩).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 59 (by omega) (by omega)
  have hs : pBigS[59]? = some (.quarantine (.num 1)) := by
    rw [pBigS_quarantine (show (7 : Nat) < 8 by omega)]
    simp only [pBigQuarantineSeg, allocOpBody, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.quarantine 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.quarantine h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.quarantine 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.quarantine 1))) u.wallTimeline 1
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: an erase step occurs. -/
theorem k3m1_nv485_big_erase {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.erase 0 ⟨0, 0, true⟩).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 67 (by omega) (by omega)
  have hs : pBigS[67]? = some (.erase (.num 1)) := by
    rw [pBigS_erase (show (7 : Nat) < 9 by omega)]
    simp only [pBigEraseSeg, allocPairBody, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.erase 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.erase h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.erase 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.erase 1))) u.wallTimeline 1
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a persist step occurs. -/
theorem k3m1_nv485_big_persist {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.persist 0 ⟨0, 0, true⟩).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 76 (by omega) (by omega)
  have hs : pBigS[76]? = some (.persist (.num 1)) := by
    rw [pBigS_persist (show (7 : Nat) < 9 by omega)]
    simp only [pBigPersistSeg, allocPairBody, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.persist 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.persist h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.persist 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.persist 1))) u.wallTimeline 1
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a protect step occurs. -/
theorem k3m1_nv485_big_protect {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.protect 0 ⟨0, 0, true⟩).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 85 (by omega) (by omega)
  have hs : pBigS[85]? = some (.protect (.num 1)) := by
    rw [pBigS_protect (show (7 : Nat) < 8 by omega)]
    simp only [pBigProtectSeg, allocOpBody, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.protect 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.protect h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.protect 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.protect 1))) u.wallTimeline 1
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a revoke step occurs. -/
theorem k3m1_nv485_big_revoke {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.revoke 0 ⟨0, 0, true⟩).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 93 (by omega) (by omega)
  have hs : pBigS[93]? = some (.revoke (.num 1)) := by
    rw [pBigS_revoke (show (7 : Nat) < 8 by omega)]
    simp only [pBigRevokeSeg, allocOpBody, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.revoke 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.revoke h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.revoke 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.revoke 1))) u.wallTimeline 1
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a constant-time comparison step occurs. -/
theorem k3m1_nv485_big_ctEq {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧
      r'.ctorIdx = (Step.ctEq 0 ⟨0, 0, true⟩ ⟨0, 0, true⟩ 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 118 (by omega) (by omega)
  have hs : pBigS[118]? = some (.ctEq (.num 6) (.num 1) (.num 4)) := by
    rw [pBigS_ctEq (show (11 : Nat) < 16 by omega)]
    simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.ctEq 6 1 4) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.ctEq h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.ctEq 6 1 4) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.ctEq 6 1 4))) u.wallTimeline 6 1 4
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a released send step occurs. -/
theorem k3m1_nv485_big_sendReleased {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.send 0 ⟨0, 0, 0⟩ 0 true none).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 123 (by omega) (by omega)
  have hs : pBigS[123]? = some (.send (.num 0) (.num 6) 0 0 true none) := by
    rw [pBigS_released (show (0 : Nat) < 1 by omega)]
    simp only [pBigReleasedSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc =
      some (.send 0 6 0 0 true none) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.send h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.send 0 6 0 0 true none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 6 0 0 true none))) u.wallTimeline 0 6 0 0 true none
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a fence step occurs. -/
theorem k3m1_nv485_big_fence {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.fence 0 .sc).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 134 (by omega) (by omega)
  have hs : pBigS[134]? = some (.fence .sc) := by
    rw [pBigS_fence (show (0 : Nat) < 1 by omega)]
    simp only [pBigFenceSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.fence .sc) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.fence h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.fence .sc) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.fence .sc))) u.wallTimeline .sc
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a lock-wait step occurs. -/
theorem k3m1_nv485_big_lockWait {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.lockWait 0 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, ht135, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 135 (by omega) (by omega)
  have hs : pBigS[135]? = some (.lock 0 0) := by
    rw [pBigS_lock (show (0 : Nat) < 2 by omega)]
    simp only [pBigLockSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.lock 0 0) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.lockWait h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.lock 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.lock 0 0))) u.wallTimeline 0 0 (ht135 rfl).1
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a lock-acquire step occurs. -/
theorem k3m1_nv485_big_lockAcquire {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.lockAcquire 0 0 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, ht135, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 135 (by omega) (by omega)
  obtain ⟨hticket, hlocks, hnext⟩ := ht135 rfl
  have hs : pBigS[135]? = some (.lock 0 0) := by
    rw [pBigS_lock (show (0 : Nat) < 2 by omega)]
    simp only [pBigLockSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi135 : (M.code p_big).instr (pBigBase + 135) = some (.lock 0 0) := by
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexecW := @Exec.lockWait h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.lock 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.lock 0 0))) u.wallTimeline 0 0 hticket
  obtain ⟨v1, hstep1, hinv1, hpcv1, -, hrefv1⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega))
      (by rw [hpcu]; exact hi135) hexecW
  have hpcv1' : (v1.ctl 0).pc = pBigBase + 135 := hpcv1.trans hpcu
  have ht1 : v1.ref.ticket 0 0 = some (v1.ref.serving 0) ∧
      v1.ref.locks 0 = none := by
    rw [hrefv1]
    exact ⟨congrArg some hnext, hlocks⟩
  have hexecL := @Exec.lock h v1.ref 0 ((v1.ctl 0).atJoin (M.code p_big))
    (h.dur (.lock 0 0) (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.lock 0 0))) v1.wallTimeline 0 0 ht1.2 ht1.1
  obtain ⟨v2, hstep2, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hinv1 (hinv1.ended.2.1 (by omega))
      (by rw [hpcv1']; exact hi135) hexecL
  have hs1 : M.step p_big h u _ v1 := hstep1
  have hs2 : M.step p_big h v1 _ v2 := hstep2
  exact ⟨h, hacc, hrows, v1, _, v2, _, pBig_reaches_trans hreach
    (Reaches.cons _ hs1 (Reaches.refl _)), hs2, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a lock-release step occurs. -/
theorem k3m1_nv485_big_lockRelease {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.lockRelease 0 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 136 (by omega) (by omega)
  have hs : pBigS[136]? = some (.unlock 0) := by
    rw [pBigS_lock (show (1 : Nat) < 2 by omega)]
    simp only [pBigLockSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.unlock 0) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.unlock h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.unlock 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.unlock 0))) u.wallTimeline 0
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a mark step occurs. -/
theorem k3m1_nv485_big_mark {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.mark 0 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 137 (by omega) (by omega)
  have hs : pBigS[137]? = some (.mark 0) := by
    rw [pBigS_mark (show (0 : Nat) < 2 by omega)]
    simp only [pBigMarkSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.mark 0) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.mark h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.mark 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.mark 0))) u.wallTimeline 0
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a require step occurs. -/
theorem k3m1_nv485_big_require {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.require 0 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 138 (by omega) (by omega)
  have hs : pBigS[138]? = some (.require 0) := by
    rw [pBigS_mark (show (1 : Nat) < 2 by omega)]
    simp only [pBigMarkSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.require 0) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.require h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.require 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.require 0))) u.wallTimeline 0
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a clause step (an assertion) occurs. -/
theorem k3m1_nv485_big_clause {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.clause 0 true).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 140 (by omega) (by omega)
  have hs : pBigS[140]? = some (.assert (.num 5)) := by
    rw [pBigS_assert (show (1 : Nat) < 2 by omega)]
    simp only [pBigAssertSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.assert 5) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.assert h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.assert 5) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.assert 5))) u.wallTimeline 5
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a domain-switch step occurs. -/
theorem k3m1_nv485_big_switchDomain {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r' shp,
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.switchDomain 0 1 shp).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, -⟩ :=
    pBig_reaches_pc hM hpw hf hc 141 (by omega) (by omega)
  have hs : pBigS[141]? = some (.switchDomain 1) := by
    rw [pBigS_switch (show (0 : Nat) < 2 by omega)]
    simp only [pBigSwitchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.switchDomain 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.switchDomain h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.switchDomain 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.switchDomain 1))) u.wallTimeline 1
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hu.ended.2.1 (by omega)) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: an ending step occurs. -/
theorem k3m1_nv485_big_endCtx {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r' shp,
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.endCtx 0 shp).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_exists (M := M)
  obtain ⟨u, hu, hreach, hpcu, -, -, -, hended147⟩ :=
    pBig_reaches_pc hM hpw hf hc 147 (by omega) (by omega)
  have hs : pBigS[147]? = some (.stop) := by
    rw [pBigS_tail (show (0 : Nat) < 1 by omega)]
    simp only [pBigTailSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some .stop := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.stop h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur .stop (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) .stop)) u.wallTimeline
  obtain ⟨v, hstep, -, -, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu (hended147 rfl) hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

end Gabbro.Core.Goal.M1
