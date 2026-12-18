module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreePmSetA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The context-`2` acting steps, the environment steps and the context-`2` transient steps of
  the classification at `p_preempt` (assignment K3-W6), factored out of `cstep_pm_class`.
-/

/-- The acting steps of context `2` at `p_preempt` (its send at `8` and jump at `9`) keep
    the invariant, are classified, and emit allowed steps. -/
theorem pm_act2_class_free {h : Hw} {u : CSys} (hu : PmInvFree u) {i : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (elaborateText p_preempt).instr (u.ctl 2).pc = some i)
    (hexec : Exec h u.ref 2 ((u.ctl 2).atJoin (elaborateText p_preempt))
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 2))) (ctlView (u.ctl 2) i)) u.wallTimeline i r l) :
    PmInvFree ⟨Step.apply (applyOpt u.ref r)
        (.tick 2 (h.dur i (u.uarch (h.timingCell (u.ref.dom 2))) (ctlView (u.ctl 2) i))
          i.readsArrival),
        upd u.ctl 2 l,
        upd u.uarch (h.timingCell (u.ref.dom 2))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 2))) i (touchOf (u.ctl 2) l i)),
        u.timeline ++ [(2, (applyOpt u.ref r).dom 2,
          h.dur i (u.uarch (h.timingCell (u.ref.dom 2))) (ctlView (u.ctl 2) i))]⟩ ∧
    PmEvFormFree u (some (.act 2 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 2))) (ctlView (u.ctl 2) i))
      (h.timingCell (u.ref.dom 2))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 2))) i (touchOf (u.ctl 2) l i)) i.readsArrival)) ∧
    (∀ st ∈ CEv.emit (some (.act 2 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 2))) (ctlView (u.ctl 2) i))
      (h.timingCell (u.ref.dom 2))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 2))) i (touchOf (u.ctl 2) l i)) i.readsArrival)),
      PmAllowedStepFree st) := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInvFree u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hctlLabA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj2.2.2.2.2.2.2, List.foldl_nil]
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
    ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
    pPreempt_instr_cases _ _ hinstr
  · exfalso
    rcases hpc2d with h' | h' <;> omega
  · exfalso
    rcases hpc2d with h' | h' <;> omega
  · exfalso
    rcases hpc2d with h' | h' <;> omega
  · exfalso
    rcases hpc2d with h' | h' <;> omega
  · exfalso
    rcases hpc2d with h' | h' <;> omega
  · exfalso
    rcases hpc2d with h' | h' <;> omega
  · exfalso
    rcases hpc2d with h' | h' <;> omega
  · -- send at 8 for context 2
    cases hexec
    have hvpc : ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 2).pc = 12 := by
      rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).pc + 1 = 12
      rw [haj2.1, hpc]
    have hlabA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
      rw [haj2.2.2.1 0]
      have hlab0 := (hctlInv 2 0).2.2.1
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hlab0
      exact hlab0
    have hrelA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 = false :=
      (haj2.2.2.2.1 0).trans (hctlInv 2 0).2.2.2.1
    have hpc0eq : ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc =
        (u.ctl 0).pc := by
      rw [updAtOther _ _ (show (0 : Ctx) ≠ 2 from by decide)]
    refine ⟨⟨pmRefInv_tick href _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      pmRegs_next2_free hu', ?_⟩, ?_, ?_⟩
    · rwa [hpc0eq]
    · intro h
      exact hstF (hpc0eq ▸ h)
    · intro h
      exact hendT (hpc0eq ▸ h)
    · intro h
      exact hendF (hpc0eq ▸ h)
    · intro h
      exact hstT (hpc0eq ▸ h)
    · rw [hpc0eq]
      exact hend0d
    · exact Or.inr hvpc
    · intro c hc
      have hc2 : c ≠ 2 := hc.2
      simp only [upd, hc2, ↓reduceIte]
      exact hpcOther c hc
    · intro h
      exact hspw (hpc0eq ▸ h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0, h.dur (.send 0 0 0 0 false none)
        (u.uarch (h.timingCell (u.ref.dom 2)))
        (ctlView (u.ctl 2) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 2),
        h.touch (u.uarch (h.timingCell (u.ref.dom 2))) (.send 0 0 0 0 false none)
        (touchOf (u.ctl 2) (((u.ctl 2).atJoin (elaborateText p_preempt)).next)
          (.send 0 0 0 0 false none)), by
        rw [hlabA2, hrelA2, hctlLabA2]
        simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
          joinLabel_zero_zero, Bool.false_eq_true, ite_false], hpc⟩))))))
    · exact pm_allowed_emit_free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0, h.dur (.send 0 0 0 0 false none)
        (u.uarch (h.timingCell (u.ref.dom 2)))
        (ctlView (u.ctl 2) (.send 0 0 0 0 false none)), h.timingCell (u.ref.dom 2),
        h.touch (u.uarch (h.timingCell (u.ref.dom 2))) (.send 0 0 0 0 false none)
        (touchOf (u.ctl 2) (((u.ctl 2).atJoin (elaborateText p_preempt)).next)
          (.send 0 0 0 0 false none)), by
        rw [hlabA2, hrelA2, hctlLabA2]
        simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
          joinLabel_zero_zero, Bool.false_eq_true, ite_false], hpc⟩)))))))
  · -- jump at 9 for context 2
    cases hexec
    have hvpc : (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt))
        with pc := 11 }) 2).pc = 11 := by
      rw [updAtSelf]
    have hpc0eq : (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt))
        with pc := 11 }) 0).pc = (u.ctl 0).pc := by
      rw [updAtOther _ _ (show (0 : Ctx) ≠ 2 from by decide)]
    refine ⟨⟨pmRefInv_tick href _ _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      pmRegs_jump2_free hu', ?_⟩, ?_, ?_⟩
    · rwa [hpc0eq]
    · intro h
      exact hstF (hpc0eq ▸ h)
    · intro h
      exact hendT (hpc0eq ▸ h)
    · intro h
      exact hendF (hpc0eq ▸ h)
    · intro h
      exact hstT (hpc0eq ▸ h)
    · rw [hpc0eq]
      exact hend0d
    · exact Or.inl hvpc
    · intro c hc
      have hc2 : c ≠ 2 := hc.2
      simp only [upd, hc2, ↓reduceIte]
      exact hpcOther c hc
    · intro h
      exact hspw (hpc0eq ▸ h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.jump 11)
        (u.uarch (h.timingCell (u.ref.dom 2))) (ctlView (u.ctl 2) (.jump 11)),
        h.timingCell (u.ref.dom 2),
        h.touch (u.uarch (h.timingCell (u.ref.dom 2))) (.jump 11)
        (touchOf (u.ctl 2) ({ ((u.ctl 2).atJoin (elaborateText p_preempt))
          with pc := 11 }) (.jump 11)), by
        simp only [visibleTo, Instr.readsArrival], hpc⟩)))))))
    · exact pm_allowed_emit_free (u := u)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.dur (.jump 11)
        (u.uarch (h.timingCell (u.ref.dom 2))) (ctlView (u.ctl 2) (.jump 11)),
        h.timingCell (u.ref.dom 2),
        h.touch (u.uarch (h.timingCell (u.ref.dom 2))) (.jump 11)
        (touchOf (u.ctl 2) ({ ((u.ctl 2).atJoin (elaborateText p_preempt))
          with pc := 11 }) (.jump 11)), by
        simp only [visibleTo, Instr.readsArrival], hpc⟩))))))))

/-- The environment steps at `p_preempt` keep the invariant, are classified, and emit
    allowed steps. -/
theorem pm_env_class_free {h : Hw} (hf : h.faults = false) {u : CSys} (hu : PmInvFree u) {r : Step}
    (houtStep : OutsideStep (Decl.ofText p_preempt) h h.confined h.faults h.crashes u.ref r) :
    PmInvFree ⟨r.apply u.ref, afterOutside (elaborateText p_preempt) r u.ctl, u.uarch, u.timeline⟩ ∧
    PmEvFormFree u (some (.env r)) ∧ (∀ st ∈ CEv.emit (some (.env r)), PmAllowedStepFree st) := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInvFree u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  rcases pm_outside_class_free hf hu' houtStep
    with (⟨c, m, rfl, hc, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
  · refine ⟨⟨pmRefInv_recv href hc hl hp, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d,
      hpcOther, hctlInv, hspw⟩, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, m, rfl, hc, hl, hp⟩))))))))
    · exact pm_allowed_emit_free (u := u)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, m, rfl, hc, hl, hp⟩)))))))))
  · refine ⟨pmInvFree_after_crash hu', ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    · exact pm_allowed_emit_free (u := u)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  · refine ⟨⟨pmRefInv_writeBack href l, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d,
      hpcOther, hctlInv, hspw⟩, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))))
    · exact pm_allowed_emit_free (u := u)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))))))
  · refine ⟨⟨pmRefInv_drainDev href l, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d,
      hpcOther, hctlInv, hspw⟩, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨l, rfl⟩))))))))))))
    · exact pm_allowed_emit_free (u := u)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨l, rfl⟩)))))))))))))

/-- The transient steps of context `2` at `p_preempt` keep the invariant, are classified,
    and emit allowed steps. -/
theorem pm_spec2_class_free {h : Hw} {u : CSys} (hu : PmInvFree u) {pc n w ds : Nat} {sc : List TChoice}
    (hstarted : u.ref.started 2 = true) (hpcEq : pc = (u.ctl 2).pc) :
    PmInvFree ⟨(Step.spec 2 pc n (h.timingCell (u.ref.dom 2)) w sc ds).apply u.ref, u.ctl,
      upd u.uarch (h.timingCell (u.ref.dom 2)) w, u.timeline ++ [(2, u.ref.dom 2, ds)]⟩ ∧
    PmEvFormFree u (some (.spec 2 pc n (h.timingCell (u.ref.dom 2)) w sc ds)) ∧
    (∀ st ∈ CEv.emit (some (.spec 2 pc n (h.timingCell (u.ref.dom 2)) w sc ds)),
      PmAllowedStepFree st) := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInvFree u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have hc02 : (2 : Ctx) = 0 ∨ (2 : Ctx) = 2 := Or.inr rfl
  refine ⟨⟨pmRefInv_spec href 2 pc n (h.timingCell (u.ref.dom 2)) w sc ds, hpcDisj,
    hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩, ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨2, pc, n, h.timingCell (u.ref.dom 2), w, sc, ds, rfl,
      Or.inr ⟨rfl, hpcEq.symm ▸ hpc2d⟩⟩)))))))))))
  · exact pm_allowed_emit_free (u := u) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, pc, n, h.timingCell (u.ref.dom 2), w, sc, ds, rfl,
      Or.inr ⟨rfl, hpcEq.symm ▸ hpc2d⟩⟩))))))))))))

end Gabbro.Core.Goal.M1
