module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutLegsC
public import Core.Trusted.Proofs.K3.M1.Model.Model
public import Core.Trusted.Proofs.K3.M1.Model.OutShareRun

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  Race freedom at `p_out` (a finding): the outside party `1`, having received
  the second cell by the share at address `22`, may grant it onward before the
  program revokes the cell at address `23`. The grant step (capUsed) and the
  revoke step (capEnded) of the same cell then stand adjacent in the emitted
  run, unordered: program order separates contexts, no synchronisation edge
  joins a grant to a revoke (the revoke edge joins accesses and device writes
  to the revoke; the store is sequentially consistent and outside accesses are
  relaxed, hence atomic, so those races do not arise). The adjacent steps lie
  in one `StepRace`, so `RaceFree` fails for that canonical run.
-/

/-- Happens-before on steps goes forward in the index order. -/
theorem stepHb_le {run : Run} {a b : Nat} (h : StepHb run a b) : a ≤ b := by
  induction h with
  | po hij _ _ _ _ _ => exact Nat.le_of_lt hij
  | sync hs => exact Nat.le_of_lt hs.1
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2

/-- A grant step of context `1` immediately followed by a revoke step of
    context `0` of the same handle is unordered: no program-order edge
    (contexts differ), no synchronisation edge at the two steps, and no
    intermediate index for a transitive step. -/
theorem not_stepHb_adjacent_grant_revoke {run : Run} {i dd : Nat} {cap : Cap}
    (hi : run[i]? = some (.grant 1 dd cap none 0))
    (hj : run[i + 1]? = some (.revoke 0 cap))
    {a b : Nat} (h : StepHb run a b) (ha : i ≤ a) (hb : b ≤ i + 1) : False := by
  induction h with
  | @po ii jj x y hij h1 h2 hctx hof1 hof2 =>
    have hai : ii = i := by omega
    have hbj : jj = i + 1 := by omega
    subst hai
    subst hbj
    have hx := Option.some.inj (h1.symm.trans hi)
    have hy := Option.some.inj (h2.symm.trans hj)
    rw [hx, hy] at hctx
    simp only [Step.ctx] at hctx
    cases hctx
  | @sync ii jj hsync =>
    obtain ⟨hab, hcases⟩ := hsync
    have hai : ii = i := by omega
    have hbj : jj = i + 1 := by omega
    subst hai
    subst hbj
    rcases hcases with ⟨c, c', l, r, hi1, hj1, -⟩ | ⟨c, c', d, s, hi1, hj1⟩ |
      ⟨c, c', hi1, hj1, -⟩ | ⟨⟨s, hi1⟩, hj1⟩ | ⟨hi1, s, hj1⟩ |
      ⟨c, cap0, m, hi1, hj1, -⟩ | ⟨c, cap0, d0, shp, b0, s0, a0, asz, hi1, hj1, -⟩ |
      ⟨c, c', l, hi1, hj1⟩ |
      ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi1, hj1, -⟩ |
      ⟨c, c', s, hj1, hi1, -⟩ | ⟨c, c', c'', hi1, hj1, -⟩ |
      ⟨c, v, e, a, d, c', hcap, hi1, hj1, -, -, -⟩ |
      ⟨c, v, e, c', hcap, hi1, hj1, -, -, -⟩
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · rw [hj] at hj1
      simp only [Option.some.injEq] at hj1
      cases hj1
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · exact Step.noConfusion (Option.some.inj (hj1.symm.trans hj))
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
    · cases Option.some.inj (hi1.symm.trans hi)
  | trans h1 h2 ih1 ih2 => exact ih1 ha (Nat.le_trans (stepHb_le h2) hb)

/-- The share step of `p_out`: context `0` advances one line, every register
    kept, the shared cell's handle now held by context `1`. -/
theorem out_share_step_full {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P : Nat} (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.share 1 3))
    (hreg3 : (u.ctl 0).reg 3 = 1) (hcap : (u.ctl 0).cap 1 = ⟨512, 0, true⟩) :
    ∃ v e, M.step p_out h u (some e) v ∧ OutInv v ∧ v.ref.cells = u.ref.cells ∧
      (v.ctl 0).pc = P + 1 ∧ (∀ x, (v.ctl 0).cap x = (u.ctl 0).cap x) ∧
      (⟨512, 0, true⟩ : Cap) ∈ v.ref.held 1 := by
  have hregA : ((u.ctl 0).atJoin (M.code p_out)).reg 3 = 1 := hreg3
  have hcapA : ((u.ctl 0).atJoin (M.code p_out)).cap 1 = ⟨512, 0, true⟩ := hcap
  have hexec := @Exec.share h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.share 1 3) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.share 1 3))) u.wallTimeline 1 3
  rw [hregA, hcapA] at hexec
  obtain ⟨v, hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  have hcellv : v.ref.cells = u.ref.cells := by
    rw [hvref]
    simp only [applyOpt, Step.apply, State.charge]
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
  refine ⟨v, _, hstep, hinvv, hcellv, ?_, ?_, ?_⟩
  · rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).pc = P + 1
    simp only [Ctl.next]
    rw [out_atJoin_pc, hpc]
  · intro x
    rw [hvctl]
    show (((u.ctl 0).atJoin (M.code p_out)).next).cap x = (u.ctl 0).cap x
    simp only [Ctl.next]
    exact out_atJoin_cap x
  · rw [hvref]
    simp only [applyOpt, Step.apply, State.charge, updAtSelf]
    exact List.mem_cons_self

/-- The revoke step of `p_out` at handle register `1` holding the cell at
    `512`: its emission is the revoke step, then tick and touch. -/
theorem out_revoke_step_full {M : CodeModel} {h : Hw} {u : CSys} (hu : OutInv u)
    {P : Nat} (hpc : (u.ctl 0).pc = P)
    (hinstr : (M.code p_out).instr (u.ctl 0).pc = some (.revoke 1))
    (hcap : (u.ctl 0).cap 1 = ⟨512, 0, true⟩) :
    ∃ v e, M.step p_out h u (some e) v ∧
      ∃ d cell w rd, CEv.emit e =
        [Step.revoke 0 ⟨512, 0, true⟩, .tick 0 d rd, .touch 0 cell w] := by
  have hcapA : ((u.ctl 0).atJoin (M.code p_out)).cap 1 = ⟨512, 0, true⟩ := hcap
  have hexec := @Exec.revoke h u.ref 0 ((u.ctl 0).atJoin (M.code p_out))
    (h.dur (.revoke 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.revoke 1))) u.wallTimeline 1
  rw [hcapA] at hexec
  obtain ⟨v, hstep, hvctl, hvref⟩ := out_act hu hinstr hexec
  exact ⟨v, _, hstep, _, _, _, _, rfl⟩

/-- There is a canonical run of `p_out` on hardware satisfying its rows that
    breaks race freedom: after the share at `22` the outside party grants the
    cell at `512` onward, and the program revokes it at `23`. -/
theorem out_not_raceFree_run :
    ∃ (hw : Hw) (es : List (Option CEv)) (u : CSys),
      M1.rowsHold p_out hw ∧
      ReachesBy (M1.step p_out hw) (M1.init p_out) es u ∧
      ¬ RaceFree (M1.start p_out) (emitted CEv.emit es) := by
  have hE : M1.elaborate = elaborateText := rfl
  obtain ⟨h, hrows, hplat, hpage, -, -⟩ := out_rowsHold_witness hE
  have hu0 : OutInv (M1.init p_out) := outInv_init
  have hpc0 : ((M1.init p_out).ctl 0).pc = 8 := out_pc_init hE
  have hinstr3 : (M1.code p_out).instr ((M1.init p_out).ctl 0).pc =
      some (.const 3 1) := by rw [hpc0]; exact Gabbro.Core.Goal.M1.OutNV.out_instr3 hE
  obtain ⟨v1, e1, hs1, hu1, hcell1, hpc1, hreg31, -, -⟩ :=
    out_const_step hu0 (show (1 : Nat) < 2 ^ 64 by omega) hpc0 hinstr3
  have hcells1 : ∀ b, v1.ref.cells b = none := by
    intro b
    rw [hcell1]
    exact out_cells_init b
  have hinstr4 : (M1.code p_out).instr (v1.ctl 0).pc =
      some (.allocP 1 9 3 0 0) := by rw [hpc1]; exact Gabbro.Core.Goal.M1.OutNV.out_instr4 hE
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
  have hinstr5 : (M1.code p_out).instr (v2.ctl 0).pc =
      some (.branch 9 12) := by rw [hpc2]; exact Gabbro.Core.Goal.M1.OutNV.out_instr5 hE
  have hreg9ne2 : (v2.ctl 0).reg 9 ≠ 0 := by rw [hreg92]; omega
  obtain ⟨v3, e3, hs3, hu3, hcell3, hpc3, hregpres3, hcappres3⟩ :=
    out_branch_step hu2 hpc2 hreg9ne2 hinstr5
  have hcells3 : ∀ b cell, v3.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell3] at hc
    exact hcells2 b cell hc
  have hinstr7 : (M1.code p_out).instr (v3.ctl 0).pc =
      some (.const 0 0) := by rw [hpc3]; exact Gabbro.Core.Goal.M1.OutNV.out_instr7 hE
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
  have hinstr8 : (M1.code p_out).instr (v4.ctl 0).pc =
      some (.const 2 7) := by rw [hpc4]; exact Gabbro.Core.Goal.M1.OutNV.out_instr8 hE
  obtain ⟨v5, e5, hs5, hu5, hcell5, hpc5, -, hregpres5, hcappres5⟩ :=
    out_const_step hu4 (show (7 : Nat) < 2 ^ 64 by omega) hpc4 hinstr8
  have hcells5 : ∀ b cell, v5.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell5] at hc
    exact hcells4 b cell hc
  have hinstr9 : (M1.code p_out).instr (v5.ctl 0).pc =
      some (.store 1 0 2 .sc 0 1 none) := by rw [hpc5]; exact Gabbro.Core.Goal.M1.OutNV.out_instr9 hE
  obtain ⟨v6, e6, hs6, hu6, hcell6, hpc6, hregpres6⟩ :=
    out_store_step hu5 hpc5 hinstr9
  have hcells6 : ∀ b cell, v6.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell6] at hc
    exact hcells5 b cell hc
  have hinstr10 : (M1.code p_out).instr (v6.ctl 0).pc =
      some (.const 3 1) := by rw [hpc6]; exact Gabbro.Core.Goal.M1.OutNV.out_instr10 hE
  obtain ⟨v7, e7, hs7, hu7, hcell7, hpc7, hreg37, -, -⟩ :=
    out_const_step hu6 (show (1 : Nat) < 2 ^ 64 by omega) hpc6 hinstr10
  have hcells7 : ∀ b cell, v7.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell7] at hc
    exact hcells6 b cell hc
  have hinstr11 : (M1.code p_out).instr (v7.ctl 0).pc =
      some (.grant 1 3 none) := by rw [hpc7]; exact Gabbro.Core.Goal.M1.OutNV.out_instr11 hE
  obtain ⟨v8, e8, hs8, hu8, hcell8, hpc8, hregpres8⟩ :=
    out_grant_step hu7 hpc7 hinstr11
  have hcells8 : ∀ b cell, v8.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell8] at hc
    exact hcells7 b cell hc
  have hinstr12 : (M1.code p_out).instr (v8.ctl 0).pc =
      some (.const 3 1) := by rw [hpc8]; exact Gabbro.Core.Goal.M1.OutNV.out_instr12 hE
  obtain ⟨v9, e9, hs9, hu9, hcell9, hpc9, hreg39, -, -⟩ :=
    out_const_step hu8 (show (1 : Nat) < 2 ^ 64 by omega) hpc8 hinstr12
  have hcells9 : ∀ b cell, v9.ref.cells b = some cell →
      b = 0 ∧ cell.size = 512 ∧ cell.state = .live := by
    intro b cell hc
    rw [hcell9] at hc
    exact hcells8 b cell hc
  have hinstr13 : (M1.code p_out).instr (v9.ctl 0).pc =
      some (.allocP 1 9 3 0 0) := by rw [hpc9]; exact Gabbro.Core.Goal.M1.OutNV.out_instr13 hE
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
  obtain ⟨v10, e10, hs10, hu10, hpc10, hreg910, hreg310, hcap10, hcells10eq⟩ :=
    out_allocP_step hpage hu9 (Or.inr rfl) hpc9 hinstr13 hreg39 hbase512 hover512
  have hinstr14 : (M1.code p_out).instr (v10.ctl 0).pc =
      some (.branch 9 21) := by rw [hpc10]; exact Gabbro.Core.Goal.M1.OutNV.out_instr14 hE
  have hreg9ne10 : (v10.ctl 0).reg 9 ≠ 0 := by rw [hreg910]; omega
  obtain ⟨v11, e11, hs11, hu11, hcells11eq, hpc11, hregpres11, hcappres11⟩ :=
    out_branch_step hu10 hpc10 hreg9ne10 hinstr14
  have hinstr16 : (M1.code p_out).instr (v11.ctl 0).pc =
      some (.const 3 1) := by rw [hpc11]; exact Gabbro.Core.Goal.M1.OutNV.out_instr16 hE
  obtain ⟨v12, e12, hs12, hu12, hcells12eq, hpc12, hreg312, -, hcappres12⟩ :=
    out_const_step hu11 (show (1 : Nat) < 2 ^ 64 by omega) hpc11 hinstr16
  have hreg311 : (v11.ctl 0).reg 3 = 1 := by
    rw [hregpres11 3]
    exact hreg310
  have hcap12 : (v12.ctl 0).cap 1 = ⟨512, 0, true⟩ := by
    rw [hcappres12 1, hcappres11 1]
    exact hcap10
  have hinstr17 : (M1.code p_out).instr (v12.ctl 0).pc =
      some (.share 1 3) := by rw [hpc12]; exact Gabbro.Core.Goal.M1.OutNV.out_instr17 hE
  obtain ⟨v13, e13, hs13, hu13, hcells13eq, hpc13, hcappres13, hheld1⟩ :=
    out_share_step_full hu12 hpc12 hinstr17 hreg312 hcap12
  have hcap13 : (v13.ctl 0).cap 1 = ⟨512, 0, true⟩ := (hcappres13 1).trans hcap12
  have hcell2 : v13.ref.cells 512 =
      some
        { size := 512, owner := v9.ref.dom 0, gen := 0, label := 0,
          kind := .data, purpose := 0, state := .live, layout := rawLayout 512,
          exec := false } := by
    simp only [hcells13eq, hcells12eq, hcells11eq, hcells10eq, updAtSelf, hbase512,
      Option.elim_none]
  have husableG : Usable v13.ref 1 ⟨512, 0, true⟩ :=
    ⟨hheld1, _, hcell2, rfl, rfl⟩
  have houtG : OutsideStep (Decl.ofText p_out) h h.confined h.faults h.crashes
      v13.ref (.grant 1 2 ⟨512, 0, true⟩ none 0) := by
    simp only [OutsideStep]
    refine ⟨pOut_decl.1, pOut_decl.2.1 2 (by decide), husableG, True.intro, ?_,
      out_decl_device_false 2⟩
    rw [pOut_decl.2.2]
  set v14 : CSys := ⟨(Step.grant 1 2 ⟨512, 0, true⟩ none 0).apply v13.ref,
    afterOutside (elaborateText p_out) (.grant 1 2 ⟨512, 0, true⟩ none 0) v13.ctl,
    v13.uarch, v13.timeline⟩ with hv14
  have hinv14 : OutInv v14 := by
    rw [hv14]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Step.apply, State.charge]
    · exact hu13.started0
    · exact hu13.ended0
    · exact hu13.durNone
  have hpc14 : (v14.ctl 0).pc = 21 + 1 + 1 := hpc13
  have hcap14 : (v14.ctl 0).cap 1 = ⟨512, 0, true⟩ := hcap13
  have hsG : CStep (elaborateText p_out) (Decl.ofText p_out) h v13
      (some (.env (.grant 1 2 ⟨512, 0, true⟩ none 0))) v14 := CStep.env houtG
  obtain ⟨v15, e15, hs15, dR, cellR, wR, rdR, hEmitR⟩ :=
    out_revoke_step_full hinv14 hpc14 (by
      rw [hpc14, out_code_eq (M := M1) rfl]; exact out_instr23) hcap14
  have hstepEq : M1.step p_out h =
      CStep (elaborateText p_out) (Decl.ofText p_out) h := by
    simp only [CodeModel.step, CodeModel.decl, out_code_eq (M := M1) rfl]
  rw [hstepEq] at hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs15
  have hreach : ReachesBy (CStep (elaborateText p_out) (Decl.ofText p_out) h)
      (M1.init p_out)
      [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13,
        (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0)), e15] v15 :=
    ReachesBy.cons _ hs1 (ReachesBy.cons _ hs2 (ReachesBy.cons _ hs3
      (ReachesBy.cons _ hs4 (ReachesBy.cons _ hs5 (ReachesBy.cons _ hs6
        (ReachesBy.cons _ hs7 (ReachesBy.cons _ hs8 (ReachesBy.cons _ hs9
          (ReachesBy.cons _ hs10 (ReachesBy.cons _ hs11 (ReachesBy.cons _ hs12
            (ReachesBy.cons _ hs13 (ReachesBy.cons _ hsG
              (ReachesBy.cons _ hs15 (ReachesBy.refl _)))))))))))))))
  refine ⟨h, [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13,
    (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0)), e15], v15, hrows, ?_, ?_⟩
  · rw [hstepEq]
    exact hreach
  · intro hrace
    have hem : emitted CEv.emit
        ([some e1, some e2, some e3, some e4, some e5, some e6, some e7, some e8,
            some e9, some e10, some e11, some e12, some e13] ++
          [some (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0)), some e15]) =
        emitted CEv.emit [some e1, some e2, some e3, some e4, some e5, some e6, some e7,
          some e8, some e9, some e10, some e11, some e12, some e13] ++
          [Step.grant 1 2 ⟨512, 0, true⟩ none 0, Step.revoke 0 ⟨512, 0, true⟩,
            .tick 0 dR rdR, .touch 0 cellR wR] := by
      have hemEnv : CEv.emit (some (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0))) =
          [Step.grant 1 2 ⟨512, 0, true⟩ none 0] := rfl
      simp only [emitted, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.append_assoc, List.cons_append, hEmitR, hemEnv]
    set L := (emitted CEv.emit
      [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]).length with hL
    have hgi : (emitted CEv.emit
        [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13,
          (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0)), e15])[L]? =
        some (.grant 1 2 ⟨512, 0, true⟩ none 0) := by
      show (emitted CEv.emit
          ([some e1, some e2, some e3, some e4, some e5, some e6, some e7, some e8,
            some e9, some e10, some e11, some e12, some e13] ++
            [some (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0)), some e15]))[L]? =
        some (.grant 1 2 ⟨512, 0, true⟩ none 0)
      rw [hem, List.getElem?_append_right (by omega), ← hL]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
    have hri : (emitted CEv.emit
        [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13,
          (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0)), e15])[L + 1]? =
        some (.revoke 0 ⟨512, 0, true⟩) := by
      show (emitted CEv.emit
          ([some e1, some e2, some e3, some e4, some e5, some e6, some e7, some e8,
            some e9, some e10, some e11, some e12, some e13] ++
            [some (CEv.env (.grant 1 2 ⟨512, 0, true⟩ none 0)), some e15]))[L + 1]? =
        some (.revoke 0 ⟨512, 0, true⟩)
      rw [hem, List.getElem?_append_right (by omega), ← hL]
      simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ,
        List.getElem?_cons_zero]
    exact hrace.1 L (L + 1) (Or.inr (Or.inl ⟨⟨512, 0, true⟩, ⟨512, 0, true⟩,
      (by simp only [hgi, Step.capUsed, Option.bind_some]),
      (by simp only [hri, Step.capEnded, Option.bind_some]), rfl, rfl,
      Nat.lt_succ_self L,
      fun hHb => not_stepHb_adjacent_grant_revoke hgi hri hHb (Nat.le_refl L)
        (Nat.le_refl _)⟩))

end Gabbro.Core.Goal.M1.Ac
