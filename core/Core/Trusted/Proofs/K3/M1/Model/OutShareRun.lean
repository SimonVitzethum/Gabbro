module

public import Core.Trusted.Proofs.K3.M1.Model.OutShareNV

@[expose] public section

namespace Gabbro.Core.Goal.M1.OutNV

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The allocation and share steps of the concrete run of `p_out` (assignment K3-PO)
  and its NV:485 share occurrence: the page allocations at bases `0` and `512`
  succeed on the hardware of `out_rowsHold_witness` (512-word pages), the status
  branches are taken, and the second cell is shared with context `1`.
-/

/-- The instruction at address `9` of `p_out`. -/
theorem out_instr3 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 9 = some (.const 3 1) := by
  rw [out_code_eq hE]
  have h := pOut_code 0 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, Nat.add_zero, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `10` of `p_out`. -/
theorem out_instr4 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 10 = some (.allocP 1 9 3 0 0) := by
  rw [out_code_eq hE]
  have h := pOut_code 1 (.allocP (.num 1) (.num 9) (.num 3) 0 0) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `11` of `p_out`. -/
theorem out_instr5 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 11 = some (.branch 9 13) := by
  rw [out_code_eq hE]
  have h := pOut_code 2 (.branch (.num 9) 13) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `13` of `p_out`. -/
theorem out_instr7 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 13 = some (.const 0 0) := by
  rw [out_code_eq hE]
  have h := pOut_code 4 (.const (.num 0) 0) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `14` of `p_out`. -/
theorem out_instr8 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 14 = some (.const 2 7) := by
  rw [out_code_eq hE]
  have h := pOut_code 5 (.const (.num 2) 7) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `15` of `p_out`. -/
theorem out_instr9 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 15 = some (.store 1 0 2 .sc 0 1 none) := by
  rw [out_code_eq hE]
  have h := pOut_code 6 (.store (.num 1) (.num 0) (.num 2) .sc 0 1 none) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand, Option.map_none] using h

/-- The instruction at address `16` of `p_out`. -/
theorem out_instr10 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 16 = some (.const 3 1) := by
  rw [out_code_eq hE]
  have h := pOut_code 7 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `17` of `p_out`. -/
theorem out_instr11 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 17 = some (.grant 1 3 none) := by
  rw [out_code_eq hE]
  have h := pOut_code 8 (.grant (.num 1) (.num 3) none) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand, Option.map_none] using h

/-- The instruction at address `18` of `p_out`. -/
theorem out_instr12 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 18 = some (.const 3 1) := by
  rw [out_code_eq hE]
  have h := pOut_code 9 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `19` of `p_out`. -/
theorem out_instr13 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 19 = some (.allocP 1 9 3 0 0) := by
  rw [out_code_eq hE]
  have h := pOut_code 10 (.allocP (.num 1) (.num 9) (.num 3) 0 0) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `20` of `p_out`. -/
theorem out_instr14 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 20 = some (.branch 9 22) := by
  rw [out_code_eq hE]
  have h := pOut_code 11 (.branch (.num 9) 22) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `22` of `p_out`. -/
theorem out_instr16 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 22 = some (.const 3 1) := by
  rw [out_code_eq hE]
  have h := pOut_code 13 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The instruction at address `23` of `p_out`. -/
theorem out_instr17 {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code p_out).instr 23 = some (.share 1 3) := by
  rw [out_code_eq hE]
  have h := pOut_code 14 (.share (.num 1) (.num 3)) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The store step of `p_out`: context `0` advances one line, every register kept. -/
theorem out_store_step {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P k off v : Nat} (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.store k off v .sc 0 1 none)) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ v.ref.cells = u.ref.cells ∧
      (v.ctl 0).pc = P + 1 ∧ ∀ x, (v.ctl 0).reg x = (u.ctl 0).reg x := by
  have hexec := @Exec.store h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.store k off v .sc 0 1 none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.store k off v .sc 0 1 none))) u.wallTimeline k off v .sc 0 1 none
  obtain ⟨v', hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  have hcellv : v'.ref.cells = u.ref.cells := by
    rw [hvref]
    simp only [applyOpt, Step.apply, State.charge]
  have hinvv : OutInv v' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.started0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.ended0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.durNone
  refine ⟨v', _, hstep, hinvv, hcellv, ?_, ?_⟩
  · rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).pc = P + 1
    simp only [Ctl.next]
    rw [out_atJoin_pc, hpc]
  · intro x
    rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).reg x = (u.ctl 0).reg x
    simp only [Ctl.next]
    exact out_atJoin_reg x

/-- The grant step of `p_out`: context `0` advances one line, every register kept. -/
theorem out_grant_step {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P k dst : Nat} (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.grant k dst none)) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ v.ref.cells = u.ref.cells ∧
      (v.ctl 0).pc = P + 1 ∧ ∀ x, (v.ctl 0).reg x = (u.ctl 0).reg x := by
  have hexec := @Exec.grant h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.grant k dst none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.grant k dst none))) u.wallTimeline k dst none
  obtain ⟨v', hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  have hcellv : v'.ref.cells = u.ref.cells := by
    rw [hvref]
    simp only [applyOpt, Step.apply, State.charge]
  have hinvv : OutInv v' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.started0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.ended0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.durNone
  refine ⟨v', _, hstep, hinvv, hcellv, ?_, ?_⟩
  · rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).pc = P + 1
    simp only [Ctl.next]
    rw [out_atJoin_pc, hpc]
  · intro x
    rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).reg x = (u.ctl 0).reg x
    simp only [Ctl.next]
    exact out_atJoin_reg x

/-- The successful page-allocation step of `p_out` at base `B` (page count `1` in
    register `3`, 512-word pages): the handle register `1` receives the cell at `B`,
    the status register `9` receives `1`, and the cells gain the new live cell. -/
theorem out_allocP_step {M : CodeModel} {h : Hw} (hpage : h.pageWords = 512)
    {u : CSys} (hu : OutInv u) {P B : Nat} (hB : B = 0 ∨ B = 512)
    (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.allocP 1 9 3 0 0))
    (hreg3 : (u.ctl 0).reg 3 = 1) (hbase : u.ref.cells B = none)
    (hover : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ B ∨ B + 512 ≤ b) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ (v.ctl 0).pc = P + 1 ∧
      (v.ctl 0).reg 9 = 1 ∧ (v.ctl 0).reg 3 = 1 ∧
      (v.ctl 0).cap 1 = ⟨B, 0, true⟩ ∧
      v.ref.cells = upd u.ref.cells B (some
        { size := 512, owner := u.ref.dom 0,
          gen := (u.ref.cells B).elim 0 (fun cell => cell.gen + 1), label := 0,
          kind := .data, purpose := 0, state := .live, layout := rawLayout 512,
          exec := false }) := by
  have hregA : ((u.ctl 0).atJoin (M.code p_out)).reg 3 = 1 := hreg3
  have hpos : 0 < ((u.ctl 0).atJoin (M.code p_out)).reg 3 := by
    rw [hregA]; omega
  have halign : B % h.pageWords = 0 := by
    rcases hB with rfl | rfl <;> rw [hpage] <;> omega
  have hover' : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ B ∨ B + ((u.ctl 0).atJoin (M.code p_out)).reg 3 * h.pageWords ≤ b := by
    intro b cell hc hsne
    rw [hregA, hpage]
    simpa only [Nat.reduceAdd, Nat.one_mul] using hover b cell hc hsne
  have hfreed : ∀ cell, u.ref.cells B = some cell → cell.state = .freed := by
    intro cell hc
    rw [hbase] at hc
    cases hc
  have hbound : B + ((u.ctl 0).atJoin (M.code p_out)).reg 3 * h.pageWords ≤ 2 ^ 64 := by
    rw [hregA, hpage]
    rcases hB with rfl | rfl <;> omega
  have hdur : ∀ b n, u.ref.durRegion = some (b, n) →
      B + ((u.ctl 0).atJoin (M.code p_out)).reg 3 * h.pageWords ≤ b ∨
        b + n ≤ B ∨ (B = b ∧ ((u.ctl 0).atJoin (M.code p_out)).reg 3 * h.pageWords = n) := by
    intro b n hd
    rw [hu.durNone] at hd
    cases hd
  have hexec := @Exec.allocP h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.allocP 1 9 3 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.allocP 1 9 3 0 0))) u.wallTimeline 1 9 3 0 0 B
    hpos halign hover' hfreed hbound hdur
  rw [hregA, hpage] at hexec
  simp only [Nat.one_mul] at hexec
  obtain ⟨v, hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  have hinvv : OutInv v := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.started0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.ended0
    · rw [hvref]
      simp only [applyOpt, Step.apply, State.charge]
      exact hu.durNone
  have hcellv : v.ref.cells = upd u.ref.cells B (some
      { size := 512, owner := u.ref.dom 0,
        gen := (u.ref.cells B).elim 0 (fun cell => cell.gen + 1), label := 0,
        kind := .data, purpose := 0, state := .live, layout := rawLayout 512,
        exec := false }) := by
    rw [hvref]
    simp only [applyOpt, Step.apply, State.charge]
  have h1mod : (1 : Nat) % 2 ^ 64 = 1 := Nat.mod_eq_of_lt (by omega)
  have hgen : (u.ref.cells B).elim 0 (fun cell => cell.gen + 1) = 0 := by
    rw [hbase]
    rfl
  refine ⟨v, _, hstep, hinvv, ?_, ?_, ?_, ?_, hcellv⟩
  · rw [hvctl]
    simp only [Ctl.set, Ctl.withCapLab, Ctl.withCap]
    rw [out_atJoin_pc, hpc]
  · rw [hvctl]
    simp only [Ctl.set, updAtSelf, h1mod]
  · rw [hvctl]
    simp only [Ctl.set, Ctl.withCapLab, Ctl.withCap,
      updAtOther _ _ (show (3 : Nat) ≠ 9 by omega)]
    rw [out_atJoin_reg]
    exact hreg3
  · rw [hvctl]
    simp only [Ctl.set, Ctl.withCapLab, Ctl.withCap, updAtSelf, hgen]

/-- The share step of `p_out`: the cell in handle register `1` is shared with
    context `1` (register `3`), and that share step is emitted. -/
theorem out_share_step {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P : Nat} (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.share 1 3))
    (hreg3 : (u.ctl 0).reg 3 = 1) (hcap : (u.ctl 0).cap 1 = ⟨512, 0, true⟩) :
    ∃ v e, M.step p_out h u (some e) v ∧
      ∃ r', r' ∈ CEv.emit (some e) ∧ r' = .share 0 1 ⟨512, 0, true⟩
        (joinLabel (joinLabel (cellLabel u.ref ⟨512, 0, true⟩)
          (((u.ctl 0).atJoin (M.code p_out)).capLab 1))
          (((u.ctl 0).atJoin (M.code p_out)).ctlLab)) := by
  have hregA : ((u.ctl 0).atJoin (M.code p_out)).reg 3 = 1 := hreg3
  have hcapA : ((u.ctl 0).atJoin (M.code p_out)).cap 1 = ⟨512, 0, true⟩ := hcap
  have hexec := @Exec.share h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.share 1 3) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.share 1 3))) u.wallTimeline 1 3
  rw [hregA, hcapA] at hexec
  obtain ⟨v, hstep, -, -⟩ := out_act hu hinstr hexec
  refine ⟨v, _, hstep, .share 0 1 ⟨512, 0, true⟩
    (joinLabel (joinLabel (cellLabel u.ref ⟨512, 0, true⟩)
      (((u.ctl 0).atJoin (M.code p_out)).capLab 1))
      (((u.ctl 0).atJoin (M.code p_out)).ctlLab)), ?_, rfl⟩
  simp only [CEv.emit, Option.toList_some]
  exact List.mem_append_left _ List.mem_cons_self

/-- NV:485 instance for `p_out`: a share step occurs. The hardware satisfies rows
    `32` and `304` of `p_out` together with `PlatformOk`; the run through both
    successful allocations and the grant reaches the share at address `23`. -/
theorem k3m1_nv485_share_out {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_out) :
    ∃ h, M.accepts p_out ∧ M.rowsHold p_out h ∧ h.PlatformOk ∧ ∃ s e t r',
      Reaches (M.step p_out h) (M.init p_out) s ∧ M.step p_out h s e t ∧
      r' ∈ CEv.emit e ∧ r'.ctorIdx =
        (Step.share 0 1 ⟨512, 0, true⟩ 0).ctorIdx := by
  obtain ⟨h, hrows, hplat, hpage, -, -⟩ := out_rowsHold_witness hE
  have hu0 : OutInv (M.init p_out) := outInv_init
  have hpc0 : ((M.init p_out).ctl 0).pc = 9 := out_pc_init hE
  have hinstr3 : (M.code p_out).instr ((M.init p_out).ctl 0).pc =
      some (.const 3 1) := by rw [hpc0]; exact out_instr3 hE
  obtain ⟨v1, e1, hs1, hu1, hcell1, hpc1, hreg31, -, -⟩ :=
    out_const_step hu0 (show (1 : Nat) < 2 ^ 64 by omega) hpc0 hinstr3
  have hcells1 : ∀ b, v1.ref.cells b = none := by
    intro b
    rw [hcell1]
    exact out_cells_init b
  have hinstr4 : (M.code p_out).instr (v1.ctl 0).pc =
      some (.allocP 1 9 3 0 0) := by rw [hpc1]; exact out_instr4 hE
  have hover0 : ∀ b cell, v1.ref.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ 0 ∨ 0 + 512 ≤ b := by
    intro b cell hc _
    rw [hcells1 b] at hc
    cases hc
  obtain ⟨v2, e2, hs2, hu2, hpc2, hreg92, hreg32, hcap2, hcell2⟩ :=
    out_allocP_step hpage hu1 (Or.inl rfl) hpc1 hinstr4 hreg31 (hcells1 0) hover0
  have hcells2 : ∀ b cell, v2.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell2] at hc
    by_cases hb : b = 0
    · subst hb
      rw [updAtSelf] at hc
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨rfl, rfl, rfl⟩
    · exfalso
      rw [updAtOther _ _ hb, hcells1 b] at hc
      cases hc
  have hinstr5 : (M.code p_out).instr (v2.ctl 0).pc =
      some (.branch 9 13) := by rw [hpc2]; exact out_instr5 hE
  have hreg9ne2 : (v2.ctl 0).reg 9 ≠ 0 := by rw [hreg92]; omega
  obtain ⟨v3, e3, hs3, hu3, hcell3, hpc3, hregpres3, hcappres3⟩ :=
    out_branch_step hu2 hpc2 hreg9ne2 hinstr5
  have hcells3 : ∀ b cell, v3.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell3] at hc
    exact hcells2 b cell hc
  have hinstr7 : (M.code p_out).instr (v3.ctl 0).pc =
      some (.const 0 0) := by rw [hpc3]; exact out_instr7 hE
  obtain ⟨v4, e4, hs4, hu4, hcell4, hpc4, -, hregpres4, hcappres4⟩ :=
    out_const_step hu3 (show (0 : Nat) < 2 ^ 64 by omega) hpc3 hinstr7
  have hcells4 : ∀ b cell, v4.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell4] at hc
    exact hcells3 b cell hc
  have hreg94 : (v4.ctl 0).reg 9 = 1 := by
    rw [hregpres4 9 (by omega), hregpres3 9]
    exact hreg92
  have hinstr8 : (M.code p_out).instr (v4.ctl 0).pc =
      some (.const 2 7) := by rw [hpc4]; exact out_instr8 hE
  obtain ⟨v5, e5, hs5, hu5, hcell5, hpc5, -, hregpres5, hcappres5⟩ :=
    out_const_step hu4 (show (7 : Nat) < 2 ^ 64 by omega) hpc4 hinstr8
  have hcells5 : ∀ b cell, v5.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell5] at hc
    exact hcells4 b cell hc
  have hinstr9 : (M.code p_out).instr (v5.ctl 0).pc =
      some (.store 1 0 2 .sc 0 1 none) := by rw [hpc5]; exact out_instr9 hE
  obtain ⟨v6, e6, hs6, hu6, hcell6, hpc6, hregpres6⟩ :=
    out_store_step hu5 hpc5 hinstr9
  have hcells6 : ∀ b cell, v6.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell6] at hc
    exact hcells5 b cell hc
  have hinstr10 : (M.code p_out).instr (v6.ctl 0).pc =
      some (.const 3 1) := by rw [hpc6]; exact out_instr10 hE
  obtain ⟨v7, e7, hs7, hu7, hcell7, hpc7, hreg37, -, -⟩ :=
    out_const_step hu6 (show (1 : Nat) < 2 ^ 64 by omega) hpc6 hinstr10
  have hcells7 : ∀ b cell, v7.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell7] at hc
    exact hcells6 b cell hc
  have hinstr11 : (M.code p_out).instr (v7.ctl 0).pc =
      some (.grant 1 3 none) := by rw [hpc7]; exact out_instr11 hE
  obtain ⟨v8, e8, hs8, hu8, hcell8, hpc8, hregpres8⟩ :=
    out_grant_step hu7 hpc7 hinstr11
  have hcells8 : ∀ b cell, v8.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell8] at hc
    exact hcells7 b cell hc
  have hinstr12 : (M.code p_out).instr (v8.ctl 0).pc =
      some (.const 3 1) := by rw [hpc8]; exact out_instr12 hE
  obtain ⟨v9, e9, hs9, hu9, hcell9, hpc9, hreg39, -, -⟩ :=
    out_const_step hu8 (show (1 : Nat) < 2 ^ 64 by omega) hpc8 hinstr12
  have hcells9 : ∀ b cell, v9.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell9] at hc
    exact hcells8 b cell hc
  have hinstr13 : (M.code p_out).instr (v9.ctl 0).pc =
      some (.allocP 1 9 3 0 0) := by rw [hpc9]; exact out_instr13 hE
  have hover512 : ∀ b cell, v9.ref.cells b = some cell → cell.state ≠ .freed →
      b + cell.size ≤ 512 ∨ 512 + 512 ≤ b := by
    intro b cell hc _
    obtain ⟨hb, hsz, -⟩ := hcells9 b cell hc
    subst hb
    left
    rw [hsz]
  have hbase512 : v9.ref.cells 512 = none := by
    cases hc : v9.ref.cells 512 with
    | none => rfl
    | some cell =>
      exfalso
      have h512 := (hcells9 512 cell hc).1
      exact absurd h512 (show (512 : Nat) ≠ 0 by omega)
  obtain ⟨v10, e10, hs10, hu10, hpc10, hreg910, hreg310, hcap10, -⟩ :=
    out_allocP_step hpage hu9 (Or.inr rfl) hpc9 hinstr13 hreg39 hbase512 hover512
  have hinstr14 : (M.code p_out).instr (v10.ctl 0).pc =
      some (.branch 9 22) := by rw [hpc10]; exact out_instr14 hE
  have hreg9ne10 : (v10.ctl 0).reg 9 ≠ 0 := by rw [hreg910]; omega
  obtain ⟨v11, e11, hs11, hu11, -, hpc11, hregpres11, hcappres11⟩ :=
    out_branch_step hu10 hpc10 hreg9ne10 hinstr14
  have hinstr16 : (M.code p_out).instr (v11.ctl 0).pc =
      some (.const 3 1) := by rw [hpc11]; exact out_instr16 hE
  obtain ⟨v12, e12, hs12, hu12, -, hpc12, hreg312, -, hcappres12⟩ :=
    out_const_step hu11 (show (1 : Nat) < 2 ^ 64 by omega) hpc11 hinstr16
  have hreg311 : (v11.ctl 0).reg 3 = 1 := by
    rw [hregpres11 3]
    exact hreg310
  have hcap12 : (v12.ctl 0).cap 1 = ⟨512, 0, true⟩ := by
    rw [hcappres12 1, hcappres11 1]
    exact hcap10
  have hinstr17 : (M.code p_out).instr (v12.ctl 0).pc =
      some (.share 1 3) := by rw [hpc12]; exact out_instr17 hE
  obtain ⟨v13, e13, hs13, r', hmem, hr'⟩ :=
    out_share_step hu12 hpc12 hinstr17 hreg312 hcap12
  have hreaches : Reaches (M.step p_out h) (M.init p_out) v12 :=
    Reaches.cons _ hs1 (Reaches.cons _ hs2 (Reaches.cons _ hs3
      (Reaches.cons _ hs4 (Reaches.cons _ hs5 (Reaches.cons _ hs6
        (Reaches.cons _ hs7 (Reaches.cons _ hs8 (Reaches.cons _ hs9
          (Reaches.cons _ hs10 (Reaches.cons _ hs11 (Reaches.cons _ hs12
            (Reaches.refl _))))))))))))
  exact ⟨h, hacc, hrows, hplat, v12, _, v13, r', hreaches, hs13, hmem, by
    rw [hr']; simp only [Step.ctorIdx]⟩

end Gabbro.Core.Goal.M1.OutNV
