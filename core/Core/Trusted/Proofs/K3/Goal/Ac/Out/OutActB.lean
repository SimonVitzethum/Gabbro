module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutActA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_out` from a free start, addresses `9` to `16`:
  context `0` sets the page count, allocates the first page or fails and jumps into
  the sending loop, branches on the status register, stores `7` at the cell base
  while it still holds the cell, and sets the grant target. A booked control stays
  booked at each instruction, register `3` is `1` from the first constant on, and
  the phase facts track the first cell and the status register.
-/

/-- Acting-step classification at `p_out` from a free start, addresses `9` to `16`. -/
theorem out_act_free_early {hw : Hw} (hpw : hw.pageWords ≠ 0)
    {u : CSys} (hu : InvOutFree hw u)
    (hpcr : (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨
      (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨
      (u.ctl 0).pc = 15 ∨ (u.ctl 0).pc = 16)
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
    rcases hpcr with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
    · -- const at `9`
      rw [hpc, out_instr9] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hpcv : (upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_out)).set 3 1
          (((u.ctl 0).atJoin (elaborateText p_out)).ctlLab)).next 0).pc = 10 := by
        change (u.ctl 0).pc + 1 = 10; omega
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.const 3 1).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ?_, (fun _ => Nat.mod_eq_of_lt (by omega)),
        (fun h => by rcases h with h | h <;> simp only [hpcv] at h <;> omega),
        (fun h => by simp only [hpcv] at h; omega), fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inl ⟨_, _, _, _, _, rfl⟩⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · rw [hpcv]; exact Or.inr (Or.inl rfl)
      · intro h; simp only [hpcv] at h; omega
      · intro h; simp only [hpcv] at h; omega
      · intro h
        rcases h with h | h | h | h | h <;> simp only [hpcv] at h <;> omega
      · intro h
        rcases h with h | h <;> simp only [hpcv] at h <;> omega
      · intro h; simp only [hpcv] at h; omega
      · intro h; simp only [hpcv] at h; omega
      · intro h
        rcases h with h | h | h <;> simp only [hpcv] at h <;> omega
    · -- allocP at `10`
      rw [hpc, out_instr10] at hinstr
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
          Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, Or.inl hpc, hover, hfreed, halign, hbound⟩)⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · exact Or.inr (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 11; omega)))
        · intro _
          change upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 9 (1 % 2 ^ 64) 3 = 1
          rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 9)]
          exact hreg3a
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          change (u.ctl 0).pc + 1 = _ at h; omega
        · intro _
          apply Or.inl
          refine ⟨?_, ?_⟩
          · exact Nat.mod_eq_of_lt (by omega)
          · refine ⟨base0, (u.ref.cells base0).elim 0 (fun x => x.gen + 1), ?_, ?_, ?_⟩
            · exact rfl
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
          rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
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
          Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, Or.inl hpc⟩))⟩
        · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
        · exact Or.inr (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 11; omega)))
        · intro _
          change upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 9 (0 % 2 ^ 64) 3 = 1
          rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 9)]
          exact hreg3a
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          change (u.ctl 0).pc + 1 = _ at h; omega
        · intro _
          refine Or.inr ⟨?_, ?_⟩
          · show upd ((u.ctl 0).atJoin (elaborateText p_out)).reg 9 (0 % 2 ^ 64) 9 = 0
            rw [updAtSelf]
          · show upd ((u.ctl 0).atJoin (elaborateText p_out)).cap 1 noCap 1 = noCap
            rw [updAtSelf]
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h
          rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h
          rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
        · intro h
          rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
    · -- branch at `11`
      rw [hpc, out_instr11] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken r0 t0 hne =>
        have hphase10 := hphase'.1 hpc
        rcases hphase10 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | ⟨hreg9eq, -⟩
        · refine ⟨⟨outRefInv_tick href0 0 _ (Instr.branch 9 13).readsArrival,
            fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
            hendedOther, ctlBook_branched (ctlBook_atJoin hbook), ?_, ?_, ?_, ?_,
            fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
            Or.inl ⟨_, _, _, _, _, rfl⟩⟩
          · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
          ·             exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · intro _
            exact (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))
          · intro h
            rcases h with h | h <;> change (13 : Nat) = _ at h <;> omega
          · intro h
            change (13 : Nat) = _ at h; omega
          · intro h; change (13 : Nat) = _ at h; omega
          · intro h; change (13 : Nat) = _ at h; omega
          · intro _
            exact ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩
          · intro h
            rcases h with h | h <;> change (13 : Nat) = _ at h <;> omega
          · intro h; change (13 : Nat) = _ at h; omega
          · intro h; change (13 : Nat) = _ at h; omega
          · intro h
            rcases h with h | h | h <;> change (13 : Nat) = _ at h <;> omega
        · exfalso
          apply hne
          exact hreg9eq
      | branchNext r0 t0 hz =>
        have hphase10 := hphase'.1 hpc
        rcases hphase10 with ⟨hreg9eq, b, g, hcap1, hprog, hheld0⟩ | ⟨hreg9eq, hcap1⟩
        · exfalso
          have h0 : (u.ctl 0).reg 9 = 0 := hz
          omega
        · refine ⟨⟨outRefInv_tick href0 0 _ (Instr.branch 9 13).readsArrival,
            fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
            hendedOther, ctlBook_branched (ctlBook_atJoin hbook), ?_, (fun _ => (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))), (fun h => by rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega), (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
            fun _ => ⟨(fun h => by change (u.ctl 0).pc + 1 = _ at h; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
            Or.inl ⟨_, _, _, _, _, rfl⟩⟩
          · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 12; omega))))
          · intro _
            exact ⟨hreg9eq, hcap1⟩
          · intro h
            rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
          · intro h
            rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
          · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
          · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
          · intro h
            rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
    · -- jump at `12`
      rw [hpc, out_instr12] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hpcv : (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_out)) with
          pc := 25 } : Ctl) 0).pc = 25 := rfl
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.jump 25).readsArrival,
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
        rcases h with h | h <;> simp only [hpcv] at h <;> omega
      · intro h
        simp only [hpcv] at h; omega
      · intro h; simp only [hpcv] at h; omega
      · intro h; simp only [hpcv] at h; omega
      · intro h
        rcases h with h | h | h | h | h <;> simp only [hpcv] at h <;> omega
      · intro h
        rcases h with h | h <;> simp only [hpcv] at h <;> omega
      · intro h; simp only [hpcv] at h; omega
      · intro h; simp only [hpcv] at h; omega
      · intro h
        rcases h with h | h | h <;> simp only [hpcv] at h <;> omega
    · -- const at `13`
      rw [hpc, out_instr13] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hphase12 := hphase'.2.2.1 (Or.inl hpc)
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase12
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.const 0 0).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ?_, (fun _ => (atJoin_reg (code := elaborateText p_out) 3).trans
          (hreg3f (by omega))),
        (fun _ => Nat.mod_eq_of_lt (by omega)),
        (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
        fun _ => ⟨(fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by
            have h' : (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨
                (u.ctl 0).pc = 16 ∨ (u.ctl 0).pc = 17 := by
              rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;>
                omega
            obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase'.2.2.1 h'
            exact ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩),
          (fun h => by
            have h' : (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 := by
              rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
            obtain ⟨b, g, hcap1, hprog⟩ := hphase'.2.2.2.1 h'
            exact ⟨b, g, hcap1, hprog⟩),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by
            have h' : (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 := by
              rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
            obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hphase'.2.2.2.2.2.2 h'
            exact ⟨b, g, hcap1, hprog, hheld0⟩)⟩⟩,
        Or.inl ⟨_, _, _, _, _, rfl⟩⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 14; omega))))))
    · -- const at `14`
      rw [hpc, out_instr14] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hphase12 := hphase'.2.2.1 (Or.inr (Or.inl hpc))
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase12
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.const 2 7).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ?_, (fun _ => (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))), (fun _ => (atJoin_reg (code := elaborateText p_out) 0).trans (hreg0f (Or.inl hpc))), (fun _ => Nat.mod_eq_of_lt (by omega)), fun _ => ⟨(fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by
            have h' : (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨
                (u.ctl 0).pc = 16 ∨ (u.ctl 0).pc = 17 := by
              rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;>
                omega
            obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase'.2.2.1 h'
            exact ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩),
          (fun h => by
            have h' : (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 := by
              rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
            obtain ⟨b, g, hcap1, hprog⟩ := hphase'.2.2.2.1 h'
            exact ⟨b, g, hcap1, hprog⟩),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by
            have h' : (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 := by
              rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
            obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hphase'.2.2.2.2.2.2 h'
            exact ⟨b, g, hcap1, hprog, hheld0⟩)⟩⟩,
        Or.inl ⟨_, _, _, _, _, rfl⟩⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 15; omega)))))))
    · -- store at `15`
      rw [hpc, out_instr15] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      have hphase12 := hphase'.2.2.1 (Or.inr (Or.inr (Or.inl hpc)))
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase12
      have hreg0a : ((u.ctl 0).atJoin (elaborateText p_out)).reg 0 = 0 :=
        hreg0f (Or.inr hpc)
      have hreg2a : ((u.ctl 0).atJoin (elaborateText p_out)).reg 2 = 7 := hreg2f hpc
      have hcap1a : ((u.ctl 0).atJoin (elaborateText p_out)).cap 1 = ⟨b, g, true⟩ := hcap1
      obtain ⟨cell, hcells, hstate, hgen, hsize, hkind, hlab2, hlay, hexec2, hpurp, hown, halign2, hbnd⟩ := hprog
      have hb64 : b < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hpw)) hbnd
      have haddr : ((u.ctl 0).atJoin (elaborateText p_out)).addr 1 0 = b := by
        show wrapLoc ((((u.ctl 0).atJoin (elaborateText p_out)).cap 1).loc +
          ((u.ctl 0).atJoin (elaborateText p_out)).reg 0) = b
        rw [hcap1a, hreg0a]
        show wrapLoc (b + 0) = b
        unfold wrapLoc
        rw [Nat.add_zero]
        exact Nat.mod_eq_of_lt hb64
      have hlabel0 : joinLabel (joinLabel
          (((u.ctl 0).atJoin (elaborateText p_out)).lab 2)
          (((u.ctl 0).atJoin (elaborateText p_out)).lab 0))
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_out)).capLab 1)
            (((u.ctl 0).atJoin (elaborateText p_out)).ctlLab)) = 0 := by
        simp only [(ctlBook_atJoin hbook).1 2, (ctlBook_atJoin hbook).1 0,
          (ctlBook_atJoin hbook).2.1 1, ctlLab_atJoin_zero hbook, joinLabel, Nat.or_zero,
          Nat.zero_or]
      cases hexec
      have hpcv : (upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_out)).next) 0).pc =
          15 := by
        change (u.ctl 0).pc + 1 = 16; omega
      simp only [hcap1a, hreg0a, hreg2a, haddr, hlabel0, authMsg]
      refine ⟨⟨outRefInv_tick (@outRefInv_access_label0 hw u.ref href0 0 ⟨b, g, true⟩
          ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none
          (hw.dur (Instr.store 1 0 2 .sc 0 1 none) (u.uarch (hw.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (Instr.store 1 0 2 .sc 0 1 none))) rfl)
          0 _ (Instr.store 1 0 2 .sc 0 1 none).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook), ?_,
        ?_,
        (fun h => by rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega),
        (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
        fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, _, _, _, _, _, rfl, hpc, hcap1,
          ⟨cell, hcells, hstate, hgen, hsize, hkind, hlab2, hlay, hexec2, hpurp, hown,
            halign2, hbnd⟩, hheld0⟩)))⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 16; omega))))))))
      · intro _
        exact (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro _
        exact ⟨b, g, hcap1, hreg9eq, ⟨cell, hcells, hstate, hgen, hsize, hkind, hlab2,
          hlay, hexec2, hpurp, hown, halign2, hbnd⟩, hheld0⟩
      · intro h
        rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h
        rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
    · -- const at `16`
      rw [hpc, out_instr16] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hphase12 := hphase'.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
      obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase12
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.const 3 1).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ?_, (fun _ => Nat.mod_eq_of_lt (by omega)), (fun h => by rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega), (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega), fun _ => ⟨(fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by
            have h' : (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨
                (u.ctl 0).pc = 16 ∨ (u.ctl 0).pc = 17 := by
              rcases h with h | h | h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;>
                omega
            obtain ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩ := hphase'.2.2.1 h'
            exact ⟨b, g, hcap1, hreg9eq, hprog, hheld0⟩),
          (fun h => by
            have h' : (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 := by
              rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
            obtain ⟨b, g, hcap1, hprog⟩ := hphase'.2.2.2.1 h'
            exact ⟨b, g, hcap1, hprog⟩),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by change (u.ctl 0).pc + 1 = _ at h; omega),
          (fun h => by
            have h' : (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 := by
              rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
            obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hphase'.2.2.2.2.2.2 h'
            exact ⟨b, g, hcap1, hprog, hheld0⟩)⟩⟩,
        Or.inl ⟨_, _, _, _, _, rfl⟩⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (u.ctl 0).pc + 1 = 17; omega)))))))))

end Gabbro.Core.Goal.M1.Ac
