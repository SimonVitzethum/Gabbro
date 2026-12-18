module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutActA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_out` from a free start, addresses `16` to `20`:
  context `0` grants the first cell to the outside party `1`, allocates the second
  page or fails into the sending loop, shares the second cell with `1`, revokes it,
  and sends at label `0` in the loop at `24`.
-/

/-- Acting-step classification at `p_out` from a free start, addresses `16` to `20`. -/
theorem out_act_free_mid {hw : Hw} (hpw : hw.pageWords ≠ 0)
    {u : CSys} (hu : InvOutFree hw u)
    (hpcr : (u.ctl 0).pc = 16 ∨ (u.ctl 0).pc = 17 ∨ (u.ctl 0).pc = 18 ∨
      (u.ctl 0).pc = 19 ∨ (u.ctl 0).pc = 20)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_out) (Decl.ofText p_out) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvOutFree hw v ∧ OutEvForm hw u (some (.act 0 r vv d cell w rd)) := by
  have hu' := hu
  obtain ⟨href, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
    hphase⟩ := hu
  have href0 := href
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hphase' := hphase hended
    rcases hpcr with hpc | hpc | hpc | hpc | hpc
    · -- grant at `16`
      rw [hpc, out_instr16] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      have hphase12 := hphase'.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr hpc))))
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase12
      have hreg3a : ((u.ctl 0).atJoin (elaborateText p_out)).reg 3 = 1 :=
        hreg3f (by omega)
      have hcap1a : ((u.ctl 0).atJoin (elaborateText p_out)).cap 1 = ⟨b, g, true⟩ := hcap1
      have hshp0 : joinLabel (joinLabel (cellLabel u.ref
            (((u.ctl 0).atJoin (elaborateText p_out)).cap 1))
          (((u.ctl 0).atJoin (elaborateText p_out)).capLab 1))
          (((u.ctl 0).atJoin (elaborateText p_out)).ctlLab) = 0 := by
        rw [hcap1a, cellLabel_progCell hprog]
        simp only [(ctlBook_atJoin hbook).2.1 1, ctlLab_atJoin_zero hbook, joinLabel,
          Nat.or_zero, Nat.zero_or]
      obtain ⟨cell, hcells, hstate, hgen, hsize, hkind, hlab2, hlay, hexec2, hpurp, hown,
        halign2, hbnd⟩ := hprog
      cases hexec
      have hauth : authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_out)) none = none :=
        rfl
      rw [hreg3a, hshp0, hcap1a, hauth]
      refine ⟨⟨outRefInv_tick (@outRefInv_grant hw u.ref href0 0 1 ⟨b, g, true⟩ none rfl
            ⟨cell, hcells, hgen.symm, hstate⟩)
          0 _ (Instr.grant 1 3 none).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook), ?_, ?_, ?_, ?_,
        fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨b, g, 0, _, _, _, _, _, rfl, hpc, rfl, ⟨cell, hcells, hgen, hstate⟩⟩))))⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 17; omega))))))))))
      · intro _
        exact (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))
      · intro h
        rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      · intro h
        change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h
        rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      · intro _
        exact ⟨b, g, hcap1, ⟨cell, hcells, hstate, hgen, hsize, hkind, hlab2, hlay,
          hexec2, hpurp, hown, halign2, hbnd⟩⟩
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h
        rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
    · -- const at `17`
      rw [hpc, out_instr17] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hphase17 := hphase'.2.2.2.1 (Or.inl hpc)
      obtain ⟨b, g, hcap1, hprog⟩ := hphase17
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.const 3 1).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inl ⟨_, _, _, _, _, rfl⟩⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (by change (u.ctl 0).pc + 1 = 18; omega)))))))))))
      · intro _
        show upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 3 (1 % 2 ^ 64) 3 = 1
        rw [updAtSelf]
      · intro h
        rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      · intro h
        change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h
        rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      · intro _
        exact ⟨b, g, hcap1, hprog⟩
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h
        rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
    · -- allocP at `18`
      rw [hpc, out_instr18] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      have hreg3a : ((u.ctl 0).atJoin (elaborateText p_out)).reg 3 = 1 :=
        hreg3f (by omega)
      have hlab3a : ((u.ctl 0).atJoin (elaborateText p_out)).lab 3 = 0 :=
        (ctlBook_atJoin hbook).1 3
      have hshp0 : joinLabel (((u.ctl 0).atJoin (elaborateText p_out)).lab 3)
          (((u.ctl 0).atJoin (elaborateText p_out)).ctlLab) = 0 := by
        simp only [hlab3a, ctlLab_atJoin_zero hbook, joinLabel, Nat.or_zero, Nat.zero_or]
      cases hexec with
      | allocP k0 st0 pg0 lab0 pur0 base0 hpos halign hover hfreed hbound hdur =>
        rw [hreg3a] at hover hbound
        simp only [Nat.one_mul] at hover hbound
        simp only [hreg3a, Nat.one_mul, hshp0]
        refine ⟨⟨outRefInv_tick (@outRefInv_allocCell hw u.ref href0 0 base0 hw.pageWords 0
            (hw.dur (Instr.allocP 1 9 3 0 0) (u.uarch (hw.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (Instr.allocP 1 9 3 0 0)))
            (Nat.pos_of_ne_zero hpw) (Nat.mod_self _) halign hover hfreed hbound)
            0 _ (Instr.allocP 1 9 3 0 0).readsArrival,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_allocP (ctlBook_atJoin hbook) (by
            simp only [hlab3a, ctlLab_atJoin_zero hbook, href0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              joinLabel, Nat.or_zero, Nat.zero_or]
            ), ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
          Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, Or.inr hpc, hover, hfreed, halign, hbound⟩)⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 19; omega))))))))))))
        · intro _
          change upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 9 (1 % 2 ^ 64) 3 = 1
          rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 9)]
          exact hreg3a
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h
          rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro _
          apply Or.inl
          refine ⟨?_, ?_⟩
          · show upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 9 (1 % 2 ^ 64) 9 = 1
            rw [updAtSelf]
            exact Nat.mod_eq_of_lt (by omega)
          · refine ⟨_, (u.ref.cells _).elim 0 (fun x => x.gen + 1), ?_, ?_, ?_⟩
            · show upd ((u.ctl 0).atJoin (elaborateText p_out)).cap 1 _ 1 = _
              rw [updAtSelf]
            · refine ⟨⟨hw.pageWords, u.ref.dom 0, (u.ref.cells _).elim 0
                (fun x => x.gen + 1), 0, .data, 0, .live, rawLayout hw.pageWords, false⟩,
                ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, href0.2.1 0, halign, hbound⟩
              change upd u.ref.cells _ _ _ = some _
              rw [updAtSelf]
            · change (⟨_, (u.ref.cells _).elim 0 (fun x => x.gen + 1), true⟩ : Cap) ∈
                upd u.ref.held 0 _ 0
              rw [updAtSelf]
              exact List.mem_cons_self
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h
          rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      | allocPFail =>
        simp only [hreg3a, Nat.one_mul]
        refine ⟨⟨outRefInv_tick href0 0 _ (Instr.allocP 1 9 3 0 0).readsArrival,
          fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
          hendedOther, ctlBook_allocP (ctlBook_atJoin hbook) (by
            simp only [hlab3a, ctlLab_atJoin_zero hbook, href0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              joinLabel, Nat.or_zero, Nat.zero_or]
            ), ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
          Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, Or.inr hpc⟩))⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 19; omega))))))))))))))))
        · intro _
          change upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 9 (0 % 2 ^ 64) 3 = 1
          rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 9)]
          exact hreg3a
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h
          rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · refine Or.inr ⟨?_, ?_⟩
          · show upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 9 (0 % 2 ^ 64) 9 = 0
            rw [updAtSelf]
            exact Nat.mod_eq_of_lt (by omega)
          · show upd ((u.ctl 0).atJoin (elaborateText p_out)).cap 1 noCap 1 = noCap
            rw [updAtSelf]
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h
          rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
    · -- branch at `19`
      rw [hpc, out_instr19] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken r0 t0 hne =>
        have hpcv : (v.ctl 0).pc = 21 := rfl
        have hphase19 := hphase'.2.2.2.2.1 hpc
        rcases hphase19 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | ⟨hreg9eq, -⟩
        · refine ⟨⟨outRefInv_tick href0 0 _ (Instr.branch 9 21).readsArrival,
            fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
            hendedOther, ctlBook_branched (ctlBook_atJoin hbook), ?_, ?_, ?_, ?_,
            fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
            Or.inl ⟨_, _, _, _, _, rfl⟩⟩
          · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
          · rw [hpcv]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
          · intro _
            exact (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))
          · intro h
            rcases h with h | h <;> rw [hpcv] at h <;> omega
          · intro h
            rw [hpcv] at h; omega
          · intro h; rw [hpcv] at h; omega
          · intro h; rw [hpcv] at h; omega
          · intro h
            rcases h with h | h | h | h | h <;> rw [hpcv] at h <;> omega
          · intro h
            rcases h with h | h <;> rw [hpcv] at h <;> omega
          · intro h; rw [hpcv] at h; omega
          · intro h; rw [hpcv] at h; omega
          · intro _
            exact ⟨b, g, hcap1, hprog, hheld0⟩
        · exfalso
          apply hne
          exact hreg9eq
      | branchNext r0 t0 hz =>
        have hpcv : (v.ctl 0).pc = 20 := by
          change (u.ctl 0).pc + 1 = 20; omega
        have hphase19 := hphase'.2.2.2.2.1 hpc
        rcases hphase19 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | ⟨hreg9eq, hcap1⟩
        · exfalso
          have h0 : (u.ctl 0).reg 9 = 0 := hz
          omega
        · refine ⟨⟨outRefInv_tick href0 0 _ (Instr.branch 9 21).readsArrival,
            fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
            hendedOther, ctlBook_branched (ctlBook_atJoin hbook), ?_, ?_, ?_, ?_,
            fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
            Or.inl ⟨_, _, _, _, _, rfl⟩⟩
          · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
          · rw [hpcv]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl rfl))))))))))))
          · intro _
            exact (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))
          · intro h
            rcases h with h | h <;> rw [hpcv] at h <;> omega
          · intro h
            rw [hpcv] at h; omega
          · intro h; rw [hpcv] at h; omega
          · intro h; rw [hpcv] at h; omega
          · intro h
            rcases h with h | h | h | h | h <;> rw [hpcv] at h <;> omega
          · intro h
            rcases h with h | h <;> rw [hpcv] at h <;> omega
          · exact ⟨hreg9eq, hcap1⟩
          · intro h; rw [hpcv] at h; omega
          · intro h
            rcases h with h | h | h <;> rw [hpcv] at h <;> omega
    · -- jump at `20`
      rw [hpc, out_instr20] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hpcv : (v.ctl 0).pc = 24 := rfl
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.jump 24).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_atJoin hbook, ?_, ?_, ?_, ?_,
        fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inl ⟨_, _, _, _, _, rfl⟩⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · rw [hpcv]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · intro _
        exact (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))
      · intro h
        rcases h with h | h <;> rw [hpcv] at h <;> omega
      · intro h
        rw [hpcv] at h; omega
      · intro h; rw [hpcv] at h; omega
      · intro h; rw [hpcv] at h; omega
      · intro h
        rcases h with h | h | h | h | h <;> rw [hpcv] at h <;> omega
      · intro h
        rcases h with h | h <;> rw [hpcv] at h <;> omega
      · intro h; rw [hpcv] at h; omega
      · intro h; rw [hpcv] at h; omega
      · intro h
        rcases h with h | h | h <;> rw [hpcv] at h <;> omega

end Gabbro.Core.Goal.M1.Ac
