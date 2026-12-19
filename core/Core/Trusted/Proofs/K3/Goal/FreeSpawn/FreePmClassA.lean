module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreePmClass2A

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Step classification at `p_preempt` (assignment K3-W6): from a `PmInvFree` state, a step of
  `CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h` under fault-free hardware keeps
  the invariant, its event is a classified event (`PmEvFormFree`), and the steps it emits are
  allowed (`PmAllowedStepFree`).
-/

/-- Step classification at `p_preempt`. -/
theorem cstep_pm_class_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInvFree u) {e : Option CEv} {v : CSys}
    (hstep : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v) :
    PmInvFree v ∧ @PmEvFormFree u e ∧ (∀ st ∈ CEv.emit e, PmAllowedStepFree st) := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInvFree u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj0 := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hctlLabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj0.2.2.2.2.2.2, List.foldl_nil]
  have hregA2 : ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7) →
      ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 :=
    fun hpcmem => by
      rw [haj0.2.1 0]
      exact (hctlInv 0 0).1 ⟨rfl, rfl, hpcmem⟩
  have hregA0 : ((u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10) →
      ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 :=
    fun hpcmem => by
      rw [haj0.2.1 0]
      exact (hctlInv 0 0).2.1 ⟨rfl, rfl, hpcmem⟩
  have hlabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 =
      if (u.ctl 0).pc = 8 then 1 <<< 64 else 0 := by
    rw [haj0.2.2.1 0]
    have hlab := pm_lab_zero_free hu'
    rw [hlab]
  have hrelA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj0.2.2.2.1 0).trans (hctlInv 0 0).2.2.2.1
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases pm_ctx_started_free hu' hstarted with rfl | rfl
    · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
        ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
        pPreempt_instr_cases _ _ hinstr
      · -- const at 1
        cases hexec
        have hvpc : ((upd u.ctl 0
            (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 2
              ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) 0).pc = 5 := by
          rw [updAtSelf]
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 5
          rw [haj0.1, hpc]
        have hpcnew : (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 2
            ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next.pc =
            (u.ctl 0).pc + 1 := by
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = (u.ctl 0).pc + 1
          rw [haj0.1]
        refine ⟨⟨pmRefInv_tick href _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          pmRegs_set_next_free hu' hpcnew
            (by rw [if_pos (by omega : (u.ctl 0).pc + 1 = 5 ∨ (u.ctl 0).pc + 1 = 6 ∨
                (u.ctl 0).pc + 1 = 7)]; omega)
            (by rw [if_neg (by omega : ¬ ((u.ctl 0).pc + 1) = 8), hctlLabA0]), ?_⟩, ?_, ?_⟩
        · refine Or.inr (Or.inl ?_); exact hvpc
        · intro _
          exact hstF (Or.inl hpc)
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hendF (Or.inl hpc)
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · rcases hend0d with h | h
          · exact Or.inl h
          · exfalso
            omega
        · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
          exact hpc2d
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · refine Or.inl ⟨h.dur (.const 0 2) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 2)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 2)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 2
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next (.const 0 2)),
            by simp only [visibleTo, Instr.readsArrival], Or.inl hpc⟩
        · exact pm_allowed_emit_free (u := u) (Or.inl ⟨h.dur (.const 0 2)
            (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.const 0 2)),
            h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 2)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 2
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next (.const 0 2)),
            (by simp only [visibleTo, Instr.readsArrival]), Or.inl hpc⟩)
      · -- send at 2: the message is ⟨2, 0, 2⟩
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 6 := by
          rw [updAtSelf]
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 6
          rw [haj0.1, hpc]
        have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 :=
          hregA2 (Or.inl hpc)
        have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
          rw [hlabA0, if_neg (by omega : ¬ (u.ctl 0).pc = 8)]
        have hstar2 : u.ref.started 2 = false := hstF (Or.inr (Or.inl hpc))
        refine ⟨⟨pmRefInv_tick href _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          pmRegs_next0_free hu' (Or.inl hpc), ?_⟩, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inl hvpc))
        · intro _
          exact hstar2
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hendF (Or.inr (Or.inl hpc))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · rcases hend0d with h | h
          · exact Or.inl h
          · exfalso
            omega
        · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
          exact hpc2d
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · exact Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_preempt)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], hpc⟩)
        · exact pm_allowed_emit_free (Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_preempt)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], hpc⟩))
      · -- spawn at 3
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 7 := by
          rw [updAtSelf]
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 7
          rw [haj0.1, hpc]
        have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 :=
          hregA2 (Or.inr (Or.inl hpc))
        have hstar2 : u.ref.started 2 = false := hstF (Or.inr (Or.inr hpc))
        refine ⟨⟨pmRefInv_tick (pmRefInv_spawn_gen href hregA) _ _ false, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, pmRegs_next0_free hu' (Or.inr (Or.inl hpc)), ?_⟩, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl hvpc)))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hendF (Or.inr (Or.inr (Or.inl hpc)))
        · intro _
          show upd u.ref.started (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) true 2 = true
          rw [hregA, updAtSelf]
        · rcases hend0d with h | h
          · exact Or.inl h
          · exfalso
            omega
        · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
          exact hpc2d
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · intro _
          show upd u.ref.spawner (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) (some 0) 2 = some 0
          rw [hregA, updAtSelf]
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.spawn 0 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.spawn 0 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.spawn 0 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_preempt)).next)
              (.spawn 0 0)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hstar2⟩)))
        · refine pm_allowed_emit_free (u := u) ?_
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.spawn 0 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.spawn 0 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.spawn 0 0)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_preempt)).next)
              (.spawn 0 0)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hstar2⟩)))
      · -- preempt at 4
        cases hexec
        have hvpc : ((upd u.ctl 0
            (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
              (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
              (joinLabel (1 <<< 64) ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next) 0).pc
            = 8 := by
          rw [updAtSelf]
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 8
          rw [haj0.1, hpc]
        have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 :=
          hregA2 (Or.inr (Or.inr hpc))
        have hheld2 : u.ref.held 2 = [] := href.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2
        have hv0 : (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
            = 0 := by
          rw [hregA, hheld2]
          rfl
        have hpcnew : (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
            (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
            (joinLabel (1 <<< 64) ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next.pc =
            (u.ctl 0).pc + 1 := by
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = (u.ctl 0).pc + 1
          rw [haj0.1]
        have hst2 : u.ref.started 2 = true := hstT (Or.inl hpc)
        have hend2 : u.ref.ended 2 = false := hendF (Or.inr (Or.inr (Or.inr hpc)))
        refine ⟨⟨pmRefInv_tick (pmRefInv_preempt_gen href hregA) _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          pmRegs_set_next_free hu' hpcnew
            (by rw [hv0, if_neg (by omega : ¬ (((u.ctl 0).pc + 1) = 5 ∨ ((u.ctl 0).pc + 1) = 6 ∨ ((u.ctl 0).pc + 1) = 7))]; rfl)
            (by rw [hctlLabA0, if_pos (by omega : (u.ctl 0).pc + 1 = 8)]; simp only [joinLabel,
              Nat.or_zero]), ?_⟩, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvpc))))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          show upd u.ref.ended (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) true 2 = true
          rw [hregA, updAtSelf]
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro _
          exact hst2
        · rcases hend0d with h | h
          · refine Or.inl ?_
            show upd u.ref.ended (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) true 0 = false
            rw [hregA, updAtOther _ _ (show (0 : Ctx) ≠ 2 from by decide)]
            exact h
          · exfalso
            omega
        · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
          exact hpc2d
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · intro _
          exact hspw (Or.inl hpc)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.preempt 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.preempt 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.preempt 0)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
                (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
                (joinLabel (1 <<< 64)
                  ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next (.preempt 0)), (joinLabel (joinLabel ((u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0)).foldl
                (fun a h => joinLabel a (cellLabel u.ref h)) 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
            (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hst2, hend2⟩))))
        · exact pm_allowed_emit_free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.preempt 0)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.preempt 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.preempt 0)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
                (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
                (joinLabel (1 <<< 64)
                  ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next (.preempt 0)), (joinLabel (joinLabel ((u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0)).foldl
                (fun a h => joinLabel a (cellLabel u.ref h)) 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
            (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)), by
            rw [hregA]
            simp only [visibleTo, Instr.readsArrival], hpc, hst2, hend2⟩)))))
      · -- const at 5, overwriting the phantom label
        cases hexec
        have hvpc : ((upd u.ctl 0
            (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 0
              ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) 0).pc = 9 := by
          rw [updAtSelf]
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 9
          rw [haj0.1, hpc]
        have hpcnew : (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 0
            ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next.pc =
            (u.ctl 0).pc + 1 := by
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = (u.ctl 0).pc + 1
          rw [haj0.1]
        refine ⟨⟨pmRefInv_tick href _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          pmRegs_set_next_free hu' hpcnew
            (by rw [if_neg (by omega : ¬ (((u.ctl 0).pc + 1) = 5 ∨ ((u.ctl 0).pc + 1) = 6 ∨ ((u.ctl 0).pc + 1) = 7))]; rfl)
            (by rw [if_neg (by omega : ¬ ((u.ctl 0).pc + 1) = 8), hctlLabA0]), ?_⟩, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvpc)))))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hendT (Or.inl hpc)
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro _
          exact hstT (Or.inr (Or.inl hpc))
        · rcases hend0d with h | h
          · exact Or.inl h
          · exfalso
            omega
        · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
          exact hpc2d
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · intro _
          exact hspw (Or.inr (Or.inl hpc))
        · refine Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 0
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next (.const 0 0)),
            by simp only [visibleTo, Instr.readsArrival], Or.inr hpc⟩
        · exact pm_allowed_emit_free (u := u) (Or.inl ⟨h.dur (.const 0 0)
            (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.const 0 0)),
            h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0)
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 0
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next (.const 0 0)),
            (by simp only [visibleTo, Instr.readsArrival]), Or.inr hpc⟩)
      · -- send at 6: the message is ⟨0, 0, 0⟩
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 10 := by
          rw [updAtSelf]
          show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 10
          rw [haj0.1, hpc]
        have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 :=
          hregA0 (Or.inr (Or.inl hpc))
        have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
          rw [hlabA0, if_neg (by omega : ¬ (u.ctl 0).pc = 8)]
        refine ⟨⟨pmRefInv_tick href _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          pmRegs_next0_free hu' (Or.inr (Or.inr hpc)), ?_⟩, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hvpc)))))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hendT (Or.inr (Or.inl hpc))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro _
          exact hstT (Or.inr (Or.inr (Or.inl hpc)))
        · exact Or.inr hvpc
        · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
          exact hpc2d
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · intro _
          exact hspw (Or.inr (Or.inr (Or.inl hpc)))
        · exact Or.inr (Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_preempt)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], hpc⟩))
        · refine pm_allowed_emit_free (u := u) ?_
          exact Or.inr (Or.inr (Or.inl ⟨h.dur (.send 0 0 0 0 false none)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin (elaborateText p_preempt)).next)
              (.send 0 0 0 0 false none)), by
            rw [hregA, hlabA, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false], hpc⟩))
      · -- stop at 7 for context 0
        cases hexec
        have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt))) 0).pc = 10 := by
          rw [updAtSelf, haj0.1, hpc]
        refine ⟨⟨pmRefInv_tick (pmRefInv_endCtx href) _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          pmRegs_stop0_free hu', ?_⟩, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hvpc)))))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h <;> omega
        · intro _
          exact hendT (Or.inr (Or.inr hpc))
        · intro h
          exfalso
          rw [hvpc] at h
          rcases h with h | h | h | h <;> omega
        · intro _
          exact hstT (Or.inr (Or.inr (Or.inr hpc)))
        · exact Or.inr hvpc
        · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
          exact hpc2d
        · intro c hc
          simp only [upd, hc.1, ↓reduceIte]
          exact hpcOther c hc
        · intro _
          exact hspw (Or.inr (Or.inr (Or.inr hpc)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur .stop
            (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) .stop),
            h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) .stop
            (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_preempt)) .stop), ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab, by
            simp only [visibleTo, Instr.readsArrival], hpc⟩)))))
        · refine pm_allowed_emit_free (u := u) ?_
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur .stop
            (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) .stop),
            h.timingCell (u.ref.dom 0),
            h.touch (u.uarch (h.timingCell (u.ref.dom 0))) .stop
            (touchOf (u.ctl 0) ((u.ctl 0).atJoin (elaborateText p_preempt)) .stop), ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab, by
            simp only [visibleTo, Instr.readsArrival], hpc⟩)))))
      · -- send at 8 for context 0: impossible by the pc invariant
        exfalso
        rcases hpcDisj with h' | h' | h' | h' | h' | h' | h' <;> omega
      · -- jump at 9 for context 0: impossible by the pc invariant
        exfalso
        rcases hpcDisj with h' | h' | h' | h' | h' | h' | h' <;> omega
    · exact pm_act2_class_free hu' hinstr hexec
  | env houtStep =>
    exact pm_env_class_free hf hu' houtStep
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc02 := pm_ctx_started_free hu' hstarted
    rcases hc02 with rfl | rfl
    · rename_i pcS nS wS dsS scS
      refine ⟨⟨pmRefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS, hpcDisj,
        hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨0, pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl,
          Or.inl ⟨rfl, hpcEq.symm ▸ hpcDisj⟩⟩)))))))))))
      · exact pm_allowed_emit_free (u := u) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, pcS, nS, h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl,
          Or.inl ⟨rfl, hpcEq.symm ▸ hpcDisj⟩⟩))))))))))))
    · exact pm_spec2_class_free hu' hstarted hpcEq
  | noise htouches =>
    refine ⟨⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))))))
    · exact pm_allowed_emit_free (u := u) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))))))))
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
