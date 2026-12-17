module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Reach
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Witness
public import Core.Trusted.Proofs.K3.M1.PBig.Big.AllocBasis

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Occurrences over machine A at NV:485 for `p_big` (assignment K3-NV), in the
  literal form of `Goal/StatementNonVacuous.lean:485`, for the step kinds the
  prologue reaches before the lock segment: allocation, cryptographic operation,
  wrap, free, failed allocation, accesses, tick, touch, receive, crash,
  write-back and noise. Grant and share are not stated for `p_big` (lead decision
  of the Nachtrag: `p_out` carries them).
-/

/-- NV:485 instance for `p_big`: an allocation step occurs. -/
theorem k3m1_nv485_big_alloc {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.alloc 0 0 512 0 .data 0 0 (fun _ => some (0, 1)) false).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  have hb : pBigBase = 6 := pBigBase_eq
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 5 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[5]? = some (.alloc (.num 1) (.num 0) 0 1 3 false) := by
    rw [pBigS_cryptoWrap (show (1 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc =
      some (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hreg : ((u.ctl 0).atJoin (M.code p_big)).reg 0 = 512 :=
    hu.reg0.2.1 (by omega)
  obtain ⟨L, hnd, hszL, hlenL, hliveL⟩ := hu.support
  have hlen : L.length ≤ pBigBase + 5 := le_trans hlenL hpcu.le
  have hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64 := by
    have hlen22 : 2 * L.length + 2 ≤ 22 :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 2).trans
        (by rw [hb]; exact Nat.le_of_ble_eq_true rfl)
    have hle1 : (2 * L.length + 2) * 512 ≤ 22 * 512 :=
      Nat.mul_le_mul hlen22 (le_refl 512)
    have hle2 : (22 : Nat) * 512 ≤ 32 * 512 :=
      Nat.mul_le_mul (Nat.le_of_ble_eq_true rfl) (le_refl 512)
    have hle3 : (32 : Nat) * 512 ≤ 2 ^ 64 := by
      rw [show (32 : Nat) * 512 = 2 ^ 14 from rfl]
      exact Nat.pow_le_pow_right (Nat.le_of_ble_eq_true rfl)
        (Nat.le_of_ble_eq_true rfl)
    exact le_trans hle1 (le_trans hle2 hle3)
  obtain ⟨base, hbaseAlign, hbaseDisj, hbaseFreed, hbaseBound, -⟩ :=
    allocBasis_exists (pw := h.pageWords) (L := L) hnd hliveL hszL hfit hu.durRegion
  have hpos : 0 < ((u.ctl 0).atJoin (M.code p_big)).reg 0 := by omega
  have halign : 0 < ((u.ctl 0).atJoin (M.code p_big)).reg 0 →
      ((u.ctl 0).atJoin (M.code p_big)).reg 0 % h.pageWords = 0 →
      base % h.pageWords = 0 := by
    intro _ hm
    apply hbaseAlign
    rw [← hreg]
    exact hm
  have hoverlap : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ base ∨ base + ((u.ctl 0).atJoin (M.code p_big)).reg 0 ≤ b := by
    intro b cell hb hne
    rw [hreg]
    exact hbaseDisj b cell hb hne
  have hbound : base + ((u.ctl 0).atJoin (M.code p_big)).reg 0 ≤ 2 ^ 64 := by
    rw [hreg]
    exact hbaseBound
  have hdur2 : ∀ b n, u.ref.durRegion = some (b, n) →
      base + ((u.ctl 0).atJoin (M.code p_big)).reg 0 ≤ b ∨ b + n ≤ base ∨
        (base = b ∧ ((u.ctl 0).atJoin (M.code p_big)).reg 0 = n) := by
    intro b n hd
    rw [hu.durRegion] at hd
    cases hd
  have hexec := @Exec.alloc h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false)
      (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false)))
    u.wallTimeline 1 0 0 1 3 (fun _ => some (0, 1)) false base
    hpos halign hoverlap hbaseFreed hbound hdur2
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a cryptographic step occurs. -/
theorem k3m1_nv485_big_crypto {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.crypto 0 ⟨0, 0, true⟩ none 3 none 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 8 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[8]? = some (.crypto (.num 1) (some (.num 2)) 3 none) := by
    rw [pBigS_cryptoWrap (show (4 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.crypto 1 (some 2) 3 none) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.crypto h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.crypto 1 (some 2) 3 none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.crypto 1 (some 2) 3 none)))
    u.wallTimeline 1 (some 2) 3 none
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a wrap step occurs. -/
theorem k3m1_nv485_big_wrap {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.wrap 0 ⟨0, 0, true⟩ 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 9 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[9]? = some (.wrap (.num 1) (.num 3)) := by
    rw [pBigS_cryptoWrap (show (5 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.wrap 1 3) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.wrap h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.wrap 1 3) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.wrap 1 3)))
    u.wallTimeline 1 3
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a free step occurs. -/
theorem k3m1_nv485_big_free {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.free 0 ⟨0, 0, true⟩ 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 10 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[10]? = some (.free (.num 1)) := by
    rw [pBigS_cryptoWrap (show (6 : Nat) < 9 by omega)]
    simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.free 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.free h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.free 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.free 1)))
    u.wallTimeline 1
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a failed allocation step occurs. -/
theorem k3m1_nv485_big_allocFail {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.allocFail 0 0 0 .data 0 0 (fun _ => some (0, 1)) false).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 17 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[17]? = some (.alloc (.num 1) (.num 0) 0 0 0 false) := by
    rw [pBigS_allocFail (show (1 : Nat) < 2 by omega)]
    simp only [pBigAllocFailSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc =
      some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hreg : ((u.ctl 0).atJoin (M.code p_big)).reg 0 = 0 :=
    hu.reg0.1 (by omega)
  have hexec := @Exec.allocFail h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)
      (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)))
    u.wallTimeline 1 0 0 0 0 (fun _ => some (0, 1)) false (Or.inl hreg)
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: an access step (a store) occurs. -/
theorem k3m1_nv485_big_access_store {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ none 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 22 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[22]? = some (.store (.num 1) (.num 3) (.num 2) .sc 0 1 none) := by
    rw [pBigS_access (show (4 : Nat) < 7 by omega)]
    simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.store 1 3 2 .sc 0 1 none) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.store h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.store 1 3 2 .sc 0 1 none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.store 1 3 2 .sc 0 1 none)))
    u.wallTimeline 1 3 2 .sc 0 1 none
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: an access step (a load) occurs. -/
theorem k3m1_nv485_big_access_load {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.access 0 ⟨0, 0, true⟩ ⟨0, .read, 0, .sc, 0, none, 1, 0, 0⟩ none 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 23 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[23]? = some (.load (.num 3) (.num 1) (.num 3) .sc 0 1) := by
    rw [pBigS_access (show (5 : Nat) < 7 by omega)]
    simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.load 3 1 3 .sc 0 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.load h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.load 3 1 3 .sc 0 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.load 3 1 3 .sc 0 1)))
    u.wallTimeline 3 1 3 .sc 0 1
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a tick step occurs. -/
theorem k3m1_nv485_big_tick {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.tick 0 0 false).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 0 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[0]? = some (.const (.num 5) 1) := by
    rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.const 5 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.const 5 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 5 1)))
    u.wallTimeline 5 1
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    exact Or.inl rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a touch step occurs. -/
theorem k3m1_nv485_big_touch {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.touch 0 0 0).ctorIdx := by
  obtain ⟨h, hrows, hf, hc, hpw, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨u, hu, hreach, hpcu⟩ := pBig_reaches_pc hM hpw hf hc 0 (by omega) (by have hb := pBigBase_eq; omega)
  have hs : pBigS[0]? = some (.const (.num 5) 1) := by
    rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.const 5 1) := by
    rw [hpcu]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact hh
  have hexec := @Exec.const h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.const 5 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 5 1)))
    u.wallTimeline 5 1
  have hpc109 : (u.ctl 0).pc ≠ pBigBase + 109 := by
    rw [hpcu]
    intro hh
    have h5 := Nat.add_left_cancel hh
    cases h5
  obtain ⟨v, hstep, -, -⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hpc109 hinstr hexec
  have hstepM : M.step p_big h u _ v := hstep
  exact ⟨h, hacc, hrows, u, _, v, _, hreach, hstepM, by
    simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    exact Or.inr rfl, by simp only [Step.ctorIdx]⟩

/-- The start state of `p_big` is not final, started at `0`, not ended at `0`, and
    context `0` is no outside party. -/
theorem pBig_init_fields {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ¬ CodeFinal (M.decl p_big) (M.init p_big) ∧ (M.init p_big).ref.started 0 = true ∧
      (M.init p_big).ref.ended 0 = false ∧ (M.decl p_big).outside 0 = false := by
  have hu := pBigInv_init hM
  have hstarted0 : (M.init p_big).ref.started 0 = true := by
    rw [hu.started 0]
    rfl
  have hended0 : (M.init p_big).ref.ended 0 = false :=
    hu.ended.2.1 (by rw [pBig_init_pc hM]; omega)
  have hout0 : (M.decl p_big).outside 0 = false := pBig_declAt.1.2 0 (by decide)
  refine ⟨?_, hstarted0, hended0, hout0⟩
  intro hfin
  have hend := hfin 0 hstarted0 hout0
  rw [hended0] at hend
  cases hend

/-- NV:485 instance for `p_big`: a receive step occurs. -/
theorem k3m1_nv485_big_recv {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.recv 0 ⟨0, 0, 7⟩).ctorIdx := by
  obtain ⟨h, hrows, -, -, -, -, -, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨-, hstarted0, -, -⟩ := pBig_init_fields hM
  have hout : OutsideStep (M.decl p_big) h h.confined h.faults h.crashes
      (M.init p_big).ref (.recv 0 ⟨0, 0, 7⟩) :=
    ⟨hstarted0, (pBig_declAt.2.1 0).symm, by show (7 : Nat) < 2 ^ 64; omega⟩
  have hstep : CStep (M.code p_big) (M.decl p_big) h (M.init p_big)
      (some (.env (.recv 0 ⟨0, 0, 7⟩)))
      ⟨Step.apply (M.init p_big).ref (.recv 0 ⟨0, 0, 7⟩),
        afterOutside (M.code p_big) (.recv 0 ⟨0, 0, 7⟩) (M.init p_big).ctl,
        (M.init p_big).uarch, (M.init p_big).timeline⟩ :=
    CStep.env (Or.inr (Or.inr ⟨0, ⟨0, 0, 7⟩, rfl⟩)) hout
  have hstepM : M.step p_big h (M.init p_big) _ _ := hstep
  exact ⟨h, hacc, hrows, M.init p_big, _, _, _, Reaches.refl _, hstepM, by
    simp only [CEv.emit, List.mem_singleton]
    exact rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a crash step occurs. -/
theorem k3m1_nv485_big_crash {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = Step.crash.ctorIdx := by
  obtain ⟨h, hrows, -, -, -, -, hcrash, -⟩ := pBig_hw_witness (M := M)
  have hstep : CStep (M.code p_big) (M.decl p_big) h (M.init p_big)
      (some (.env .crash))
      ⟨Step.apply (M.init p_big).ref .crash,
        afterOutside (M.code p_big) .crash (M.init p_big).ctl,
        (M.init p_big).uarch, (M.init p_big).timeline⟩ :=
    CStep.env (Or.inr (Or.inl rfl)) hcrash
  have hstepM : M.step p_big h (M.init p_big) _ _ := hstep
  exact ⟨h, hacc, hrows, M.init p_big, _, _, _, Reaches.refl _, hstepM, by
    simp only [CEv.emit, List.mem_singleton]
    exact rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a write-back step occurs. -/
theorem k3m1_nv485_big_writeBack {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.writeBack 0).ctorIdx := by
  obtain ⟨h, hrows, -, -, -, -, hcrash, -⟩ := pBig_hw_witness (M := M)
  obtain ⟨hfin, -, -, -⟩ := pBig_init_fields hM
  have hstep : CStep (M.code p_big) (M.decl p_big) h (M.init p_big)
      (some (.env (.writeBack 0)))
      ⟨Step.apply (M.init p_big).ref (.writeBack 0),
        afterOutside (M.code p_big) (.writeBack 0) (M.init p_big).ctl,
        (M.init p_big).uarch, (M.init p_big).timeline⟩ :=
    CStep.env (Or.inl hfin) hcrash
  have hstepM : M.step p_big h (M.init p_big) _ _ := hstep
  exact ⟨h, hacc, hrows, M.init p_big, _, _, _, Reaches.refl _, hstepM, by
    simp only [CEv.emit, List.mem_singleton]
    exact rfl, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_big`: a noise step occurs. -/
theorem k3m1_nv485_big_noise {M : CodeModel} (hM : M.elaborate = elaborateText)
    (hacc : M.accepts p_big) :
    ∃ h, M.accepts p_big ∧ M.rowsHold p_big h ∧ ∃ s e t r',
      Reaches (M.step p_big h) (M.init p_big) s ∧ M.step p_big h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx = (Step.noise 0 0).ctorIdx := by
  obtain ⟨h, hrows, -, -, -, -, -, htouch⟩ := pBig_hw_witness (M := M)
  obtain ⟨hfin, -, -, -⟩ := pBig_init_fields hM
  have hstep : CStep (M.code p_big) (M.decl p_big) h (M.init p_big)
      (some (.noise 0 0))
      ⟨(M.init p_big).ref, (M.init p_big).ctl,
        upd (M.init p_big).uarch 0 0, (M.init p_big).timeline⟩ :=
    CStep.noise hfin (htouch 0)
  have hstepM : M.step p_big h (M.init p_big) _ _ := hstep
  exact ⟨h, hacc, hrows, M.init p_big, _, _, _, Reaches.refl _, hstepM, by
    simp only [CEv.emit, List.mem_singleton]
    exact rfl, by simp only [Step.ctorIdx]⟩

end Gabbro.Core.Goal.M1
