module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutActA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Acting-step classification at `p_out` from a free start, addresses `22` to `26`:
  context `0` sets the share target, shares the second cell with the outside party
  `1`, revokes it, and sends at label `0` in the loop at `25`.
-/

/-- Acting-step classification at `p_out` from a free start, addresses `22` to `26`. -/
theorem out_act_free_late {hw : Hw} (hpw : hw.pageWords ≠ 0)
    {u : CSys} (hu : InvOutFree hw u)
    (hpcr : (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 ∨
      (u.ctl 0).pc = 25 ∨ (u.ctl 0).pc = 26)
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
    · -- const at `22`
      rw [hpc, out_instr22] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hphase21 := hphase'.2.2.2.2.2.2 (Or.inl hpc)
      obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hphase21
      have hpcv : (upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_out)).set 3 1
          (((u.ctl 0).atJoin (elaborateText p_out)).ctlLab)).next 0).pc = 23 := by
        change (u.ctl 0).pc + 1 = 23; omega
      refine ⟨⟨outRefInv_tick href0 0 _ (Instr.const 3 1).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_set_next (ctlBook_atJoin hbook) (ctlLab_atJoin_zero hbook),
        ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inl ⟨_, _, _, _, _, rfl⟩⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            change (u.ctl 0).pc + 1 = 23; omega)))))))))))))))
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
      · intro h
        rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro _
        exact ⟨b, g, hcap1, hprog, hheld0⟩
    · -- share at `23`
      rw [hpc, out_instr23] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      have hphase21 := hphase'.2.2.2.2.2.2 (Or.inr (Or.inl hpc))
      obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hphase21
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
      have hpcv : (upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_out)).next) 0).pc =
          24 := by
        change (u.ctl 0).pc + 1 = 24; omega
      cases hexec
      rw [hreg3a, hshp0, hcap1a]
      refine ⟨⟨outRefInv_tick (@outRefInv_share hw u.ref href0 0 1 ⟨b, g, true⟩ rfl
            ⟨cell, hcells, hgen.symm, hstate⟩)
          0 _ (Instr.share 1 3).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook), ?_, ?_, ?_, ?_,
        fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨b, g, 0, _, _, _, _, _, rfl, hpc, rfl, ⟨cell, hcells, hgen, hstate⟩, hcap1, hheld0⟩)))))⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · rw [hpcv]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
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
      · intro _
        exact ⟨b, g, hcap1, ⟨cell, hcells, hstate, hgen, hsize, hkind, hlab2, hlay,
          hexec2, hpurp, hown, halign2, hbnd⟩, hheld0⟩
    · -- revoke at `24`
      rw [hpc, out_instr24] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      have hphase21 := hphase'.2.2.2.2.2.2 (Or.inr (Or.inr hpc))
      obtain ⟨b, g, hcap1, hprog, hheld0⟩ := hphase21
      have hcap1a : ((u.ctl 0).atJoin (elaborateText p_out)).cap 1 = ⟨b, g, true⟩ := hcap1
      obtain ⟨cell, hcells, hstate, hgen, -⟩ := hprog
      cases hexec
      simp only [hcap1a]
      have hshp0 : joinLabel (joinLabel (cellLabel u.ref ⟨b, g, true⟩)
            (((u.ctl 0).atJoin (elaborateText p_out)).capLab 1))
          (((u.ctl 0).atJoin (elaborateText p_out)).ctlLab) = 0 := by
        have hlab0 : cell.label = 0 :=
          (href0.2.2.2.2.2.2.2.2.2.1 b cell hcells).2.2.2.2.2.2.1
        have hcl : cellLabel u.ref ⟨b, g, true⟩ = 0 := by
          have hcond : cell.gen = g ∧ cell.state ≠ .freed :=
            ⟨hgen, by rw [hstate]; intro hh; cases hh⟩
          unfold cellLabel
          rw [hcells]
          dsimp only
          rw [if_pos hcond]
          exact hlab0
        simp only [joinLabel, hcl, (ctlBook_atJoin hbook).2.1 1, ctlLab_atJoin_zero hbook,
          Nat.or_zero, Nat.zero_or]
      refine ⟨⟨outRefInv_tick (outRefInv_revoke href0 _ hshp0 ⟨cell, hcells, hgen.symm, hstate⟩)
          0 _ (Instr.revoke 1).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook), ?_, ?_, ?_, ?_,
        fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, _, _, _, _, _, _,
          rfl, hpc, hshp0, ⟨cell, hcells, hgen, hstate⟩, hcap1, hheld0⟩))))))⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (by change (u.ctl 0).pc + 1 = 25; omega)))))))))))))))))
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
      · intro h
        rcases h with h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h; change (u.ctl 0).pc + 1 = _ at h; omega
      · intro h
        rcases h with h | h | h <;> change (u.ctl 0).pc + 1 = _ at h <;> omega
    · -- send at `25`
      rw [hpc, out_instr25] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      have hlab0 : joinLabel (joinLabel (joinLabel 0
            (((u.ctl 0).atJoin (elaborateText p_out)).lab 0))
          (if false && (((u.ctl 0).atJoin (elaborateText p_out)).rel 0) then 0
            else (((u.ctl 0).atJoin (elaborateText p_out)).lab 0)))
          (((u.ctl 0).atJoin (elaborateText p_out)).ctlLab) = 0 := by
        simp only [(ctlBook_atJoin hbook).1 0, ctlLab_atJoin_zero hbook, joinLabel,
          Bool.false_and, ↓reduceIte, Nat.or_zero, Nat.zero_or]
        rfl
      cases hexec
      have hpcv : (upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_out)).next) 0).pc =
          26 := by
        change (u.ctl 0).pc + 1 = 26; omega
      have hauth : authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_out)) none = none :=
        rfl
      rw [hlab0, hauth, Bool.false_and]
      refine ⟨⟨outRefInv_tick (outRefInv_send href0 0
          ⟨(u.ctl 0).reg 0, 0, (u.ctl 0).reg 0⟩ 0 false none) 0 _ (Instr.send 0 0 0 0 false none).readsArrival,
        fun c hc => ⟨(congrArg Ctl.pc (updAtOther _ _ hc)).trans (hother c hc).1, ?_⟩,
        hendedOther, ctlBook_next (ctlBook_atJoin hbook), ?_, (fun _ => by exact (atJoin_reg (code := elaborateText p_out) 3).trans (hreg3f (by omega))),
        (fun h => by rcases h with h | h <;> simp only [hpcv] at h <;> omega),
        (fun h => by simp only [hpcv] at h; omega),
        fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(u.ctl 0).reg 0, _, _, _, _, _, rfl, hpc, rfl⟩)))))))⟩
      · show CtlBook (upd u.ctl 0 _ c); rw [updAtOther _ _ hc]; exact (hother c hc).2
      · rw [hpcv]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))))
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
    · -- jump at `26`
      rw [hpc, out_instr26] at hinstr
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
      ·         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change (25 : Nat) = 25; omega)))))))))))))))))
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

end Gabbro.Core.Goal.M1.Ac
