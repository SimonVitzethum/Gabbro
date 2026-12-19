module
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.ClassA
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
/-!
  Step classification at `p_spawnjoin` (assignment K3-W6): every step from an `SjInv` state and
  the reachable-state classification by induction on `ReachesBy`.
-/
/-- Step classification at `p_spawnjoin`: from an invariant state, a step under fault-free
    hardware keeps the invariant, its event is classified, and its emitted steps are allowed. -/
theorem cstep_sj_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys}
    (hstep : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v) :
    SjInv v ∧ @SjEvForm u e ∧ (∀ st ∈ CEv.emit e, SjAllowedStep st) := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have haj0 := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hlabA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0 = 0 :=
    (haj0.2.2.1 0).trans (hctlInv 0 0).2.1
  have hctlLabA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj0.2.2.2.2.2.2, List.foldl_nil]
  have hregA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 =
      if (u.ctl 0).pc = 4 then 0 else 1 := by
    rw [haj0.2.1 0]
    have hreg := sj_reg_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
    rw [hreg]
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases sj_ctx_started ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstarted
      with rfl | rfl
    · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
        ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
        pSpawnJoin_instr_cases _ _ hinstr
      · -- const at 1
        cases hexec
        have hvpc : ((upd u.ctl 0
            (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
              ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc = 5 := by
          rw [updAtSelf]; show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 5; rw [haj0.1, hpc]
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_, ?_, ?_, ?_,
          sjRegs_const ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hpc⟩, ?_, ?_⟩
        · refine Or.inr (Or.inl ?_); exact hvpc
        · intro _
          exact hcorr1 (Or.inl hpc)
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h | h | h <;> omega
        · simp only [upd, show ¬ ((1 : Ctx) = 0) from Nat.one_ne_zero, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · refine Or.inl ⟨h.dur (.const 0 1) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 1)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 1)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
                ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next (.const 0 1)),
            ?_, Or.inl hpc⟩
          simp only [visibleTo, Instr.readsArrival]
        · exact sj_allowed_emit (u := u) (Or.inl ⟨h.dur (.const 0 1)
            (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.const 0 1)),
            h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 1)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
                ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next (.const 0 1)),
            (by simp only [visibleTo, Instr.readsArrival]), Or.inl hpc⟩)
      · -- send at 2
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc = 6 := by
          rw [updAtSelf]; show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 6; rw [haj0.1, hpc]
        have hpcne : (u.ctl 0).pc ≠ 4 := by rw [hpc]; omega
        have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
          rw [hregA0]; simp only [hpc, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
        have hrelA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 = false :=
          (haj0.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
        have hstar1 : u.ref.started 1 = false := hcorr1 (Or.inr (Or.inl hpc))
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_next ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hpcne⟩,
          ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inl ?_)); exact hvpc
        · intro _
          exact hstar1
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h | h | h <;> omega
        · simp only [upd, show ¬ ((1 : Ctx) = 0) from Nat.one_ne_zero, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inl hpc⟩)
        · exact sj_allowed_emit (Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inl hpc⟩))
      · -- spawn at 3
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc = 7 := by
          rw [updAtSelf]; show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 7; rw [haj0.1, hpc]
        have hpcne : (u.ctl 0).pc ≠ 4 := by rw [hpc]; omega
        have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
          rw [hregA0]; simp only [hpc, show ¬ ((6 : Nat) = 4) by omega, ↓reduceIte]
        have hstar1 : u.ref.started 1 = false := hcorr1 (Or.inr (Or.inr hpc))
        refine ⟨⟨sjRefInv_tick (sjRefInv_spawn_gen href hregA) _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_next ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hpcne⟩,
          ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_))); exact hvpc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro _
          show upd u.ref.started (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0) true 1 = true
          rw [hregA, updAtSelf]
        · simp only [upd, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inr (Or.inr (Or.inl ⟨h.dur (.spawn 0 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.spawn 0 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.spawn 0 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.spawn 0 0)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hstar1⟩))
        · exact sj_allowed_emit (Or.inr (Or.inr (Or.inl ⟨h.dur (.spawn 0 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.spawn 0 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.spawn 0 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.spawn 0 0)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hstar1⟩)))
      · -- send at 4
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc = 8 := by
          rw [updAtSelf]; show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 8; rw [haj0.1, hpc]
        have hpcne : (u.ctl 0).pc ≠ 4 := by rw [hpc]; omega
        have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
          rw [hregA0]; simp only [hpc, show ¬ ((7 : Nat) = 4) by omega, ↓reduceIte]
        have hrelA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 = false :=
          (haj0.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_next ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hpcne⟩,
          ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))); exact hvpc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro _; show u.ref.started 1 = true; exact hcorr3 (Or.inl hpc)
        · simp only [upd, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inr (Or.inl hpc)⟩)
        · exact sj_allowed_emit (Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inr (Or.inl hpc)⟩))
      · -- join at 5
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc = 9 := by
          rw [updAtSelf]; show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 9; rw [haj0.1, hpc]
        have hpcne : (u.ctl 0).pc ≠ 4 := by rw [hpc]; omega
        have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
          rw [hregA0]; simp only [hpc, show ¬ ((8 : Nat) = 4) by omega, ↓reduceIte]
        have hendedJ : u.ref.ended 1 = true := by
          have hJ : u.ref.ended (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0) = true := by
            assumption
          rw [hregA] at hJ
          exact hJ
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_next ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hpcne⟩,
          ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))); exact hvpc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hendedJ
        · intro _; show u.ref.started 1 = true; exact hcorr3 (Or.inr (Or.inl hpc))
        · simp only [upd, show ¬ ((1 : Ctx) = 0) from Nat.one_ne_zero, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.join 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.join 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.join 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.join 0)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hendedJ⟩)))
        · exact sj_allowed_emit (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.join 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.join 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.join 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.join 0)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hendedJ⟩))))
      · -- send at 6
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc = 10 := by
          rw [updAtSelf]; show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 10; rw [haj0.1, hpc]
        have hpcne : (u.ctl 0).pc ≠ 4 := by rw [hpc]; omega
        have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
          rw [hregA0]; simp only [hpc, show ¬ ((9 : Nat) = 4) by omega, ↓reduceIte]
        have hrelA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 = false :=
          (haj0.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_next ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hpcne⟩,
          ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))); exact hvpc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hcorr2 (Or.inl hpc)
        · intro _; show u.ref.started 1 = true; exact hcorr3 (Or.inr (Or.inr (Or.inl hpc)))
        · simp only [upd, show ¬ ((1 : Ctx) = 0) from Nat.one_ne_zero, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inr (Or.inr (Or.inl hpc))⟩)
        · exact sj_allowed_emit (Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inr (Or.inr (Or.inl hpc))⟩))
      · -- jump at 13
        cases hexec
        have hvpc : (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
            with pc := 12 }) 0).pc = 12 := by
          rw [updAtSelf]
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_jump ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
            (show (12 : Nat) ≠ 4 by omega) (by rw [hpc]; omega)⟩, ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); exact hvpc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hcorr2 (Or.inr (Or.inl hpc))
        · intro _; show u.ref.started 1 = true; exact hcorr3 (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
        · simp only [upd, show ¬ ((1 : Ctx) = 0) from Nat.one_ne_zero, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inl ⟨h.dur (.jump 12) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump 12)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 12)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
              with pc := 12 }) (.jump 12)), by
            simp only [visibleTo, Instr.readsArrival], Or.inr (Or.inl hpc)⟩
        · exact sj_allowed_emit (u := u) (Or.inl ⟨h.dur (.jump 12)
            (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.jump 12)),
            h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 12)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
              with pc := 12 }) (.jump 12)),
            (by simp only [visibleTo, Instr.readsArrival]), Or.inr (Or.inl hpc)⟩)
      · -- stop at 8 for context 0: impossible by the pc invariant
        exfalso
        rcases hpcDisj with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
      · -- send at 9
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc = 13 := by
          rw [updAtSelf]; show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 13; rw [haj0.1, hpc]
        have hpcne : (u.ctl 0).pc ≠ 4 := by rw [hpc]; omega
        have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
          rw [hregA0]; simp only [hpc, show ¬ ((12 : Nat) = 4) by omega, ↓reduceIte]
        have hrelA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 = false :=
          (haj0.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_next ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hpcne⟩,
          ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))); exact hvpc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hcorr2 (Or.inr (Or.inr (Or.inl hpc)))
        · intro _; show u.ref.started 1 = true; exact hcorr3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
        · simp only [upd, show ¬ ((1 : Ctx) = 0) from Nat.one_ne_zero, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inr (Or.inr (Or.inr hpc))⟩)
        · exact sj_allowed_emit (Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA0, hrelA, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], Or.inr (Or.inr (Or.inr hpc))⟩))
      · -- jump at 10
        cases hexec
        have hvpc : (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
            with pc := 12 }) 0).pc = 12 := by
          rw [updAtSelf]
        refine ⟨⟨sjRefInv_tick href _ _ false, ?_, ?_, ?_,
          ?_, ?_, ?_, sjRegs_jump ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
            (show (12 : Nat) ≠ 4 by omega) (by rw [hpc]; omega)⟩, ?_, ?_⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))); exact hvpc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hcorr2 (Or.inr (Or.inr (Or.inr hpc)))
        · intro _; show u.ref.started 1 = true; exact hcorr3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc)))))
        · simp only [upd, show ¬ ((1 : Ctx) = 0) from Nat.one_ne_zero, ↓reduceIte]
          exact hpc1
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · exact Or.inl ⟨h.dur (.jump 12) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump 12)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 12)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
              with pc := 12 }) (.jump 12)), by
            simp only [visibleTo, Instr.readsArrival], Or.inr (Or.inr hpc)⟩
        · exact sj_allowed_emit (u := u) (Or.inl ⟨h.dur (.jump 12)
            (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.jump 12)),
            h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 12)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
              with pc := 12 }) (.jump 12)),
            (by simp only [visibleTo, Instr.readsArrival]), Or.inr (Or.inr hpc)⟩)
    · -- context 1: stop at 11
      have haj1 := ctl_atJoin_fields (hctlInv 1 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
      have hinstr8 : (elaborateText p_spawnjoin).instr (u.ctl 1).pc = some .stop := by
        rw [hpc1, pSpawnJoin_instr]
        simp only [show ¬ ((11 : Nat) = 4) by omega, show ¬ ((11 : Nat) = 5) by omega,
          show ¬ ((11 : Nat) = 6) by omega, show ¬ ((11 : Nat) = 7) by omega,
          show ¬ ((11 : Nat) = 8) by omega, show ¬ ((11 : Nat) = 9) by omega,
          show ¬ ((11 : Nat) = 10) by omega, ↓reduceIte]
      rw [hinstr8] at hinstr
      simp only [Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨sjRefInv_tick (sjRefInv_endCtx href) _ _ false, hpcDisj, hcorr1, ?_, ?_,
        ?_, ?_, sjRegs_stop ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩⟩, ?_, ?_⟩
      · intro _
        rfl
      · intro h
        exact hcorr3 h
      · simp only [upd, ↓reduceIte]
        exact haj1.1.trans hpc1
      · intro c hc
        have hc1 : c ≠ 1 := hc.2
        simp only [upd, hc1, ↓reduceIte]
        exact hpcOther c hc
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur .stop
          (u.uarch (h.timingCell (u.ref.dom 1))) (ctlView (u.ctl 1) .stop),
          h.timingCell (u.ref.dom 1),
          h.touch (u.uarch (h.timingCell (u.ref.dom 1))) .stop
          (touchOf (u.ctl 1) ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) .stop), ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).ctlLab, by
          simp only [visibleTo, Instr.readsArrival], hpc1⟩))))
      · exact sj_allowed_emit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur .stop
          (u.uarch (h.timingCell (u.ref.dom 1))) (ctlView (u.ctl 1) .stop),
          h.timingCell (u.ref.dom 1),
          h.touch (u.uarch (h.timingCell (u.ref.dom 1))) .stop
          (touchOf (u.ctl 1) ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) .stop), ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).ctlLab, by
          simp only [visibleTo, Instr.readsArrival], hpc1⟩)))))
  | env houtStep =>
    rcases sj_outside_class hf ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ houtStep
      with (⟨c, m, rfl, hc, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · refine ⟨⟨sjRefInv_recv href hc hl hp, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩,
        ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, m, rfl, hc, hl, hp⟩)))))
      · exact sj_allowed_emit (u := u)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, m, rfl, hc, hl, hp⟩))))))
    · refine ⟨sjInv_after_crash ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact sj_allowed_emit (u := u)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · refine ⟨⟨sjRefInv_writeBack href l, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩,
        ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))
      · exact sj_allowed_emit (u := u)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc01 := sj_ctx_started ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstarted
    rcases hc01 with rfl | rfl
    · rename_i pcS nS wS dsS scS
      refine ⟨⟨sjRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS, hpcDisj,
        hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨0, pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl,
          Or.inl ⟨rfl, hpcEq.symm ▸ hpcDisj⟩⟩))))))))
      · exact sj_allowed_emit (u := u) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨0, pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl,
          Or.inl ⟨rfl, hpcEq.symm ▸ hpcDisj⟩⟩)))))))))
    · rename_i pcS nS wS dsS scS
      refine ⟨⟨sjRefInv_spec href 1 pcS nS (h.timingCell (u.ref.dom 1)) wS scS dsS, hpcDisj,
        hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨1, pcS, nS, h.timingCell (u.ref.dom 1), wS, scS, dsS, rfl,
          Or.inr ⟨rfl, hpcEq.symm ▸ hpc1⟩⟩))))))))
      · exact sj_allowed_emit (u := u) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨1, pcS, nS, h.timingCell (u.ref.dom 1), wS, scS, dsS, rfl,
          Or.inr ⟨rfl, hpcEq.symm ▸ hpc1⟩⟩)))))))))
  | noise htouches =>
    refine ⟨⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, rfl⟩))))))))
    · exact sj_allowed_emit (u := u) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu
end Gabbro.Core.Goal.M1
