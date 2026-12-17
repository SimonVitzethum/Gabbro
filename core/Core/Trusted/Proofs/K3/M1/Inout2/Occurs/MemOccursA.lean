module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemProgressA
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Occurrences over machines A and B for `p_mem` (assignment K3-W2b): the alloc,
  store and load steps occur from the start, and the corresponding events occur
  in the B execution read from the same A trace (`k3m1_mem_execsAB`). The
  hardware witness is the `p0` witness, whose rows are also those of `p_mem`.
  The statements copy the literal forms of NV:483-490
  (`Goal/StatementNonVacuous.lean`).
-/

/-- The selected rows of `p_mem` are `7` and `3`. -/
theorem rowsOf_mem {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_mem = [7, 3, 18] := by
  have F := memFacts_p_mem hE
  have hno : ¬ ((∃ pc r k d pu, (M.code p_mem).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_mem).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_mem).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_mem).instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_mem).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hi⟩ | ⟨pc, k, n, pu, al, hi⟩ | ⟨pc, k, d, hi⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hi⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hi⟩) <;>
      rcases F.instrCases pc _ hi with ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
        ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ <;>
      simp only [Instr.alloc.injEq, Instr.allocS.injEq, reduceCtorEq] at h
    obtain ⟨-,-,-,-,h01,-,-,-⟩ := h
    omega
  have hnoct : ¬ ∃ pc r a b, (M.code p_mem).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hi⟩
    rcases F.instrCases pc _ hi with ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ |
      ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ | ⟨_hpc, h⟩ <;>
      simp only [reduceCtorEq] at h
  have hblind : ((S.osCatalogue (osOfText p_mem)).map
      fun c => c.io.blind).getD false = false := by
    rw [pMem_text.2.2.1]
    rfl
  simp only [CodeModel.rowsOf, pMem_text.2.1, hno, hnoct, hblind, F.faultsF,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]

/-- Some hardware choice satisfies the selected rows of `p_mem`. -/
theorem rowsHold_mem_witness {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_mem h := by
  obtain ⟨h0, hh0⟩ := p0_rowsHold_witness
  have hrows : M.rowsOf p_mem = [7, 3, 18] := rowsOf_mem hE
  have hblind : h0.blindHost =
      ((S.osCatalogue (osOfText p_mem)).map fun c => c.io.blind).getD false := by
    have h0b := hh0.2.2
    rw [p0_selections.2.1] at h0b
    rw [pMem_text.2.2.1]
    exact h0b
  refine ⟨h0, ⟨fun i hi => ?_, hh0.2.1, hblind⟩⟩
  rw [hrows] at hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact hh0.1 7 (by rw [p0_rowsOf]; exact List.mem_cons_self)
  · exact hh0.1 3 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hh0.1 18 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 3 List.mem_cons_self))

/-- Reading a run appends at the state and events the first part reaches. -/
theorem readRun_append_mem {s : State} {acc : List Ev} {rs1 rs2 : Run} :
    AB.readRun s acc (rs1 ++ rs2) =
      AB.readRun (State.after s rs1) (AB.readRun s acc rs1) rs2 := by
  induction rs1 generalizing s acc with
  | nil => rfl
  | cons r rs ih => exact ih

/-- Events read so far stay in a read run. -/
theorem mem_readRun_acc_mem {s : State} {acc : List Ev} {rs : Run} {ev : Ev}
    (h : ev ∈ acc) : ev ∈ AB.readRun s acc rs := by
  induction rs generalizing s acc with
  | nil => exact h
  | cons r rs ih => exact ih (List.mem_append_left _ h)

/-- The event read at the head step occurs in the read run. -/
theorem mem_readRun_cons_mem {s : State} {acc : List Ev} {r : Step} {rs : Run} :
    AB.readStep s acc r ∈ AB.readRun s acc (r :: rs) :=
  mem_readRun_acc_mem (s := r.apply s) (acc := acc ++ [AB.readStep s acc r])
    (rs := rs) (List.mem_append_right _ List.mem_cons_self)

/-- NV:483 instance for `p_mem`: an allocation step is an `.act` event. -/
theorem k3m1_nv483_act_alloc {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s t e',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s (some e') t ∧
      e'.ctorIdx = (CEv.act 0 (some (.alloc 0 0 512 0 .data 0 0
        (fun _ => some (0, 1)) false 0)) true 0 0 0 false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  exact ⟨h, hacc, hrows, v1, v2,
    .act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
      (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
      d2 cell2 w2 false,
    Reaches.cons _ hstep1 (Reaches.refl _), hstep2, by simp only [CEv.ctorIdx]⟩

/-- NV:483 instance for `p_mem`: a store step is an `.act` event. -/
theorem k3m1_nv483_act_store {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s t e',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s (some e') t ∧
      e'.ctorIdx = (CEv.act 0 (some (.access 0 ⟨0, 0, true⟩
        ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ none 0)) true 0 0 0 false).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  obtain ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ :=
    branchTaken_step_mem F hf hc hinv2 hpc2 hreg82
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv25 hpc25
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  exact ⟨h, hacc, hrows, v4, v5,
    .act 0 (some (.access 0 hh5 ea5 au5 dd5))
      (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep25
      (Reaches.cons _ hstep3 (Reaches.cons _ hstep4 (Reaches.refl _))))),
    hstep5, by simp only [CEv.ctorIdx]⟩

/-- NV:485 instance for `p_mem`: an allocation step occurs. -/
theorem k3m1_nv485_alloc {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s e t r',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.alloc 0 0 512 0 .data 0 0 (fun _ => some (0, 1)) false 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  exact ⟨h, hacc, hrows, v1,
    some (.act 0 (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0))
      (visibleTo v1.ref (some (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0)))
      d2 cell2 w2 false), v2,
    .alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false 0,
    Reaches.cons _ hstep1 (Reaches.refl _), hstep2, List.mem_cons_self,
    by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_mem`: a store step occurs. -/
theorem k3m1_nv485_store {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s e t r',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .sc, 0, none, 1, 0, 0⟩ none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  obtain ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ :=
    branchTaken_step_mem F hf hc hinv2 hpc2 hreg82
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv25 hpc25
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  exact ⟨h, hacc, hrows, v4,
    some (.act 0 (some (.access 0 hh5 ea5 au5 dd5))
      (visibleTo v4.ref (some (.access 0 hh5 ea5 au5 dd5))) dd5 cell5 w5 false), v5,
    .access 0 hh5 ea5 au5 dd5,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep25
      (Reaches.cons _ hstep3 (Reaches.cons _ hstep4 (Reaches.refl _))))),
    hstep5, List.mem_cons_self, by simp only [Step.ctorIdx]⟩

/-- NV:485 instance for `p_mem`: a load step occurs. -/
theorem k3m1_nv485_load {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_mem) :
    ∃ h, M.accepts p_mem ∧ M.rowsHold p_mem h ∧ ∃ s e t r',
      Reaches (M.step p_mem h) (M.init p_mem) s ∧ M.step p_mem h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.access 0 ⟨0, 0, true⟩ ⟨0, .read, 0, .sc, 0, none, 1, 0, 0⟩ none 0).ctorIdx := by
  obtain ⟨h, hrows⟩ := rowsHold_mem_witness hE
  have F := memFacts_p_mem hE
  obtain ⟨hf, hc⟩ := F.rowsFF h hrows
  have hpc0 : ((M.init p_mem).ctl 0).pc = 3 := F.entryEq 0
  obtain ⟨d1, cell1, w1, v1, hstep1, hinv1, hpc1⟩ :=
    const0_step_mem F hf hc (memInv_init F) hpc0
  obtain ⟨d2, cell2, w2, v2, hstep2, hinv2, hpc2, hreg82⟩ :=
    alloc_step_mem F hf hc hinv1 hpc1
  have hshape : joinLabel (((v1.ctl 0).atJoin (M.code p_mem)).lab 0)
      (((v1.ctl 0).atJoin (M.code p_mem)).ctlLab) = 0 := by
    have hajs := RefAB.ctl_atJoin_fields_gen (M.code p_mem) (l := v1.ctl 0)
    have hlab0 : ((v1.ctl 0).atJoin (M.code p_mem)).lab 0 = 0 := by
      rw [hajs.2.2.1 0]
      exact hinv1.2.2.2.1.1 0
    have hctl0 : ((v1.ctl 0).atJoin (M.code p_mem)).ctlLab = 0 :=
      memCtlLab_eq_zero (memCtlInv_atJoin hinv1.2.2.2.1 (M.code p_mem)).2.2.2.2.2.1
    rw [hlab0, hctl0]
    exact joinLabel_zero_zero
  rw [hshape] at hstep2
  obtain ⟨d25, cell25, w25, v25, hstep25, hinv25, hpc25⟩ :=
    branchTaken_step_mem F hf hc hinv2 hpc2 hreg82
  obtain ⟨d3, cell3, w3, v3, hstep3, hinv3, hpc3⟩ :=
    const2_step_mem F hf hc hinv25 hpc25
  obtain ⟨d4, cell4, w4, v4, hstep4, hinv4, hpc4⟩ :=
    const4_step_mem F hf hc hinv3 hpc3
  obtain ⟨hh5, ea5, au5, dd5, cell5, w5, v5, hstep5, hinv5, hpc5⟩ :=
    store_step_mem F hf hc hinv4 hpc4
  obtain ⟨hh6, ea6, au6, dd6, cell6, w6, v6, hstep6, hinv6, hpc6⟩ :=
    load_step_mem F hf hc hinv5 hpc5
  exact ⟨h, hacc, hrows, v5,
    some (.act 0 (some (.access 0 hh6 ea6 au6 dd6))
      (visibleTo v5.ref (some (.access 0 hh6 ea6 au6 dd6))) dd6 cell6 w6 false), v6,
    .access 0 hh6 ea6 au6 dd6,
    Reaches.cons _ hstep1 (Reaches.cons _ hstep2 (Reaches.cons _ hstep25
      (Reaches.cons _ hstep3 (Reaches.cons _ hstep4 (Reaches.cons _ hstep5
        (Reaches.refl _)))))),
    hstep6, List.mem_cons_self, by simp only [Step.ctorIdx]⟩

end Gabbro.Core.Goal.M1.Inout
