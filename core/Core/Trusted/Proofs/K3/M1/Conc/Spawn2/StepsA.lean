module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ClassReachA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Single acting steps at `p_preempt` (assignment K3-W6), over the trusted elaboration: from a
  `PmInv` state, each instruction of context `0` (and the send and jump of context `2`) fires
  as a step of machine A, the successor keeps the invariant (by the classification), and the
  successor's program counter is as stated. These are the building blocks of the progress
  proof.
-/

/-- The `const` step of context `0` from an invariant state at address `1`. -/
theorem const1_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 4) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 none false d cell w false)) v ∧
      PmInv v ∧ (v.ctl 0).pc = 5 ∧ (v.ctl 2).pc = (u.ctl 2).pc ∧
        v.ref.spawner 2 = u.ref.spawner 2 := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc = some (.const 0 2) := by
    rw [hpc, pPreempt_instr]
    simp only [↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur (.const 0 2) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 2))) u.wallTimeline
      (.const 0 2) none
      ((((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 2
        ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) :=
    Exec.const 0 2
  have hstep0 := CStep.act (pm_not_codeFinalS hu' (pm_not_ended_zero hu' (by omega)))
    (pm_not_outside 0) (pm_started_zero hu') (pm_not_ended_zero hu' (by omega)) hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, rfl, rfl⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 5
  rw [haj.1, hpc]

/-- The overwriting `const` step of context `0` from an invariant state at address `5`. -/
theorem const5_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 8) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 none false d cell w false)) v ∧
      PmInv v ∧ (v.ctl 0).pc = 9 ∧ (v.ctl 2).pc = (u.ctl 2).pc ∧
        v.ref.spawner 2 = u.ref.spawner 2 := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc = some (.const 0 0) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((8 : Nat) = 4) by omega, show ¬ ((8 : Nat) = 5) by omega,
      show ¬ ((8 : Nat) = 6) by omega, show ¬ ((8 : Nat) = 7) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 0))) u.wallTimeline
      (.const 0 0) none
      ((((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 0
        ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) :=
    Exec.const 0 0
  have hstep0 := CStep.act (pm_not_codeFinalS hu' (pm_not_ended_zero hu' (by omega)))
    (pm_not_outside 0) (pm_started_zero hu') (pm_not_ended_zero hu' (by omega)) hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, rfl, rfl⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 9
  rw [haj.1, hpc]

/-- The send step of context `0` at address `2`: the message is `⟨2, 0, 2⟩`. -/
theorem send2_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 5) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d cell w false)) v ∧
      PmInv v ∧ (v.ctl 0).pc = 6 ∧ (v.ctl 2).pc = (u.ctl 2).pc ∧
        v.ref.spawner 2 = u.ref.spawner 2 := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
    rw [haj.2.1 0, pm_reg_zero hu', if_pos (Or.inl hpc)]
  have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj.2.2.1 0, pm_lab_zero hu', if_neg (by omega : ¬ (u.ctl 0).pc = 8)]
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
  have hctlLabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.send 0 0 0 0 false none))) u.wallTimeline
      (.send 0 0 0 0 false none)
      (some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
            else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none)))
      (((u.ctl 0).atJoin (elaborateText p_preempt)).next) :=
    Exec.send 0 0 0 0 false none
  have hstep0 := CStep.act (pm_not_codeFinalS hu' (pm_not_ended_zero hu' (by omega)))
    (pm_not_outside 0) (pm_started_zero hu') (pm_not_ended_zero hu' (by omega)) hinstr hexec
  have hr : (some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
            else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none)) : Option Step) =
      some (.send 0 ⟨2, 0, 2⟩ 0 false none) := by
    simp only [hregA, hlabA, hrelA, hctlLabA, authMsg, Bool.false_and, ↓reduceIte,
      joinLabel_zero_zero, Bool.false_eq_true, ite_false, Option.some.injEq, reduceCtorEq]
  have hvis : visibleTo u.ref (some (.send 0
        ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
          joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
            (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
              else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
            (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
          ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
          (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
          (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, rfl, rfl⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 6
  rw [haj.1, hpc]

/-- The send step of context `0` at address `6`: the message is `⟨0, 0, 0⟩`. -/
theorem send6_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 9) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false)) v ∧
      PmInv v ∧ (v.ctl 0).pc = 10 ∧ (v.ctl 2).pc = (u.ctl 2).pc ∧
        v.ref.spawner 2 = u.ref.spawner 2 ∧ v.ref.ended 0 = u.ref.ended 0 := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
    rw [haj.2.1 0, pm_reg_zero hu',
      if_neg (by intro hh; rcases hh with hh | hh | hh <;> omega)]
  have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj.2.2.1 0, pm_lab_zero hu', if_neg (by omega : ¬ (u.ctl 0).pc = 8)]
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
  have hctlLabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((9 : Nat) = 4) by omega, show ¬ ((9 : Nat) = 5) by omega,
      show ¬ ((9 : Nat) = 6) by omega, show ¬ ((9 : Nat) = 7) by omega,
      show ¬ ((9 : Nat) = 8) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.send 0 0 0 0 false none))) u.wallTimeline
      (.send 0 0 0 0 false none)
      (some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
            else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none)))
      (((u.ctl 0).atJoin (elaborateText p_preempt)).next) :=
    Exec.send 0 0 0 0 false none
  have hstep0 := CStep.act (pm_not_codeFinalS hu' (pm_not_ended_zero hu' (by omega)))
    (pm_not_outside 0) (pm_started_zero hu') (pm_not_ended_zero hu' (by omega)) hinstr hexec
  have hr : (some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
            else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none)) : Option Step) =
      some (.send 0 ⟨0, 0, 0⟩ 0 false none) := by
    simp only [hregA, hlabA, hrelA, hctlLabA, authMsg, Bool.false_and, ↓reduceIte,
      joinLabel_zero_zero, Bool.false_eq_true, ite_false, Option.some.injEq, reduceCtorEq]
  have hvis : visibleTo u.ref (some (.send 0
        ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
          joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
            (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
              else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
            (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
          ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
          (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
          (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, rfl, rfl, rfl⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 10
  rw [haj.1, hpc]

/-- The spawn step of context `0` at address `3`: it spawns context `2` in domain `0`. -/
theorem spawn_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 6) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.spawn 0 2 0)) true d cell w false)) v ∧
      PmInv v ∧ (v.ctl 0).pc = 7 ∧ v.ref.started 2 = true ∧ (v.ctl 2).pc = (u.ctl 2).pc ∧
        v.ref.spawner 2 = some 0 := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
    rw [haj.2.1 0, pm_reg_zero hu', if_pos (Or.inr (Or.inl hpc))]
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc = some (.spawn 0 0) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((6 : Nat) = 4) by omega, show ¬ ((6 : Nat) = 5) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur (.spawn 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.spawn 0 0))) u.wallTimeline
      (.spawn 0 0)
      (some (.spawn 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) 0))
      (((u.ctl 0).atJoin (elaborateText p_preempt)).next) :=
    Exec.spawn 0 0
  have hstep0 := CStep.act (pm_not_codeFinalS hu' (pm_not_ended_zero hu' (by omega)))
    (pm_not_outside 0) (pm_started_zero hu') (pm_not_ended_zero hu' (by omega)) hinstr hexec
  have hr : (some (.spawn 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) 0) :
      Option Step) = some (.spawn 0 2 0) := by
    simp only [hregA, Option.some.injEq]
  have hvis : visibleTo u.ref (some (.spawn 0
      (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) 0)) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, ?_, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 7
    rw [haj.1, hpc]
  · rfl
  · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
  · show upd u.ref.spawner 2 (some 0) 2 = some 0
    rw [updAtSelf]

/-- The preempt step of context `0` at address `4`, when context `2` has started and not
    ended: it ends context `2`. -/
theorem preempt_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 7)
    (hst2 : u.ref.started 2 = true) (hend2 : u.ref.ended 2 = false) :
    ∃ d cell w v shp, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)) v ∧
      PmInv v ∧ (v.ctl 0).pc = 8 ∧ v.ref.ended 2 = true ∧ (v.ctl 2).pc = (u.ctl 2).pc := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
    rw [haj.2.1 0, pm_reg_zero hu', if_pos (Or.inr (Or.inr hpc))]
  have hlocks : ∀ lk rk, u.ref.locks lk ≠ some (2, rk) := by
    intro lk rk hlock
    have hl : u.ref.locks lk = none :=
      href.2.2.2.2.2.2.2.2.2.2.2.2.2.1 lk
    rw [hl] at hlock
    cases hlock
  have htickets : ∀ lk, u.ref.ticket 2 lk = none :=
    href.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2
  have hprem : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 ≠ 0 ∧
      u.ref.started (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) = true ∧
      u.ref.ended (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) = false ∧
      (∀ lk rk, u.ref.locks lk ≠
        some ((((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0), rk)) ∧
      (∀ lk, u.ref.ticket (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) lk = none) := by
    rw [hregA]
    exact ⟨by omega, hst2, hend2, hlocks, htickets⟩
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc = some (.preempt 0) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((7 : Nat) = 4) by omega, show ¬ ((7 : Nat) = 5) by omega,
      show ¬ ((7 : Nat) = 6) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur (.preempt 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.preempt 0))) u.wallTimeline
      (.preempt 0)
      (some (.preempt 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) (joinLabel (joinLabel ((u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0)).foldl
        (fun a h => joinLabel a (cellLabel u.ref h)) 0)
      (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
    (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab))))
      (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
        (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
        (joinLabel (1 <<< 64) ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next :=
    Exec.preempt 0 hprem
  have hstep0 := CStep.act (pm_not_codeFinalS hu' (pm_not_ended_zero hu' (by omega)))
    (pm_not_outside 0) (pm_started_zero hu') (pm_not_ended_zero hu' (by omega)) hinstr hexec
  have hr : (some (.preempt 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) (joinLabel (joinLabel ((u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0)).foldl
        (fun a h => joinLabel a (cellLabel u.ref h)) 0)
      (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
    (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab))) :
      Option Step) = some (.preempt 0 2 (joinLabel (joinLabel ((u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0)).foldl
        (fun a h => joinLabel a (cellLabel u.ref h)) 0)
      (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
    (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab))) := by
    simp only [hregA, Option.some.injEq]
  have hvis : visibleTo u.ref (some (.preempt 0
      (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) (joinLabel (joinLabel ((u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0)).foldl
        (fun a h => joinLabel a (cellLabel u.ref h)) 0)
      (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
    (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, ?_, rfl⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 8
    rw [haj.1, hpc]
  · show upd u.ref.ended 2 true 2 = true
    rw [updAtSelf]

/-- The stop step of context `0` from an invariant state at address `7` where it has not
    ended. -/
theorem stop0_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 10) (hend0 : u.ref.ended 0 = false) :
    ∃ d cell w v shp, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.endCtx 0 shp)) true d cell w false)) v ∧
      PmInv v ∧ (v.ctl 0).pc = 10 ∧ v.ref.ended 0 = true ∧ (v.ctl 2).pc = (u.ctl 2).pc := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc = some .stop := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((10 : Nat) = 4) by omega, show ¬ ((10 : Nat) = 5) by omega,
      show ¬ ((10 : Nat) = 6) by omega, show ¬ ((10 : Nat) = 7) by omega,
      show ¬ ((10 : Nat) = 8) by omega, show ¬ ((10 : Nat) = 9) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur .stop (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) .stop)) u.wallTimeline
      .stop (some (.endCtx 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)) ((u.ctl 0).atJoin (elaborateText p_preempt)) :=
    Exec.stop
  have hstep0 := CStep.act (pm_not_codeFinalS hu' hend0)
    (pm_not_outside 0) (pm_started_zero hu') hend0 hinstr hexec
  have hvis : visibleTo u.ref (some (.endCtx 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)) = true := by
    simp only [visibleTo]
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, ?_, rfl⟩
  · simp only [upd, ↓reduceIte]
    rw [haj.1, hpc]
  · rfl

/-- The send step of context `2` at address `8`: the message is `⟨0, 0, 0⟩`. -/
theorem send8_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 2).pc = 11)
    (hst2 : u.ref.started 2 = true) (hend2 : u.ref.ended 2 = false) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d cell w false)) v ∧
      PmInv v ∧ (v.ctl 2).pc = 12 ∧ (v.ctl 0).pc = (u.ctl 0).pc ∧
        v.ref.spawner 2 = u.ref.spawner 2 ∧ v.ref.ended 0 = u.ref.ended 0 := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hregA : ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
    rw [haj2.2.1 0]
    have hreg0 := (hctlInv 2 0).1
    rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hreg0
  have hlabA : ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj2.2.2.1 0]
    have hlab0 := (hctlInv 2 0).2.1
    rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hlab0
  have hrelA : ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj2.2.2.2.1 0).trans (hctlInv 2 0).2.2.1
  have hctlLabA : ((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj2.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (elaborateText p_preempt).instr (u.ctl 2).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((11 : Nat) = 4) by omega, show ¬ ((11 : Nat) = 5) by omega,
      show ¬ ((11 : Nat) = 6) by omega, show ¬ ((11 : Nat) = 7) by omega,
      show ¬ ((11 : Nat) = 8) by omega, show ¬ ((11 : Nat) = 9) by omega,
      show ¬ ((11 : Nat) = 10) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 2 ((u.ctl 2).atJoin (elaborateText p_preempt))
      (h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 2)))
        (ctlView (u.ctl 2) (.send 0 0 0 0 false none))) u.wallTimeline
      (.send 0 0 0 0 false none)
      (some (.send 2 ⟨((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 then 0
            else ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
          (((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 2 ((u.ctl 2).atJoin (elaborateText p_preempt)) none)))
      (((u.ctl 2).atJoin (elaborateText p_preempt)).next) :=
    Exec.send 0 0 0 0 false none
  have hstep0 := CStep.act (pm_not_codeFinal_of hu' hst2 hend2)
    (pm_not_outside 2) hst2 hend2 hinstr hexec
  have hr : (some (.send 2 ⟨((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 then 0
            else ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
          (((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 2 ((u.ctl 2).atJoin (elaborateText p_preempt)) none)) : Option Step) =
      some (.send 2 ⟨0, 0, 0⟩ 0 false none) := by
    simp only [hregA, hlabA, hrelA, hctlLabA, authMsg, Bool.false_and, ↓reduceIte,
      joinLabel_zero_zero, Bool.false_eq_true, ite_false, Option.some.injEq, reduceCtorEq]
  have hvis : visibleTo u.ref (some (.send 2
        ⟨((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0,
          joinLabel (joinLabel (joinLabel 0 (((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
            (if false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 then 0
              else ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
            (((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab),
          ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0⟩ 0
          (false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0)
          (authMsg u.ref 2 ((u.ctl 2).atJoin (elaborateText p_preempt)) none))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, rfl, rfl, rfl⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 2).atJoin (elaborateText p_preempt)).pc + 1 = 12
  rw [haj2.1, hpc]

/-- The jump step of context `2` from an invariant state at address `9` to address `8`. -/
theorem jump2_step_pm {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PmInv u) (hpc : (u.ctl 2).pc = 12)
    (hst2 : u.ref.started 2 = true) (hend2 : u.ref.ended 2 = false) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 2 none false d cell w false)) v ∧
      PmInv v ∧ (v.ctl 2).pc = 11 ∧ v.ref.started 2 = u.ref.started 2 ∧
      v.ref.ended 2 = u.ref.ended 2 ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      (v.ctl 0).pc = (u.ctl 0).pc ∧ v.ref.spawner 2 = u.ref.spawner 2 := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have hinstr : (elaborateText p_preempt).instr (u.ctl 2).pc = some (.jump 11) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((12 : Nat) = 4) by omega, show ¬ ((12 : Nat) = 5) by omega,
      show ¬ ((12 : Nat) = 6) by omega, show ¬ ((12 : Nat) = 7) by omega,
      show ¬ ((12 : Nat) = 8) by omega, show ¬ ((12 : Nat) = 9) by omega,
      show ¬ ((12 : Nat) = 10) by omega, show ¬ ((12 : Nat) = 11) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 2 ((u.ctl 2).atJoin (elaborateText p_preempt))
      (h.dur (.jump 11) (u.uarch (h.timingCell (u.ref.dom 2)))
        (ctlView (u.ctl 2) (.jump 11))) u.wallTimeline
      (.jump 11) none { ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 } :=
    Exec.jump 11
  have hstep0 := CStep.act (pm_not_codeFinal_of hu' hst2 hend2)
    (pm_not_outside 2) hst2 hend2 hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_pm_class hf hc hu' hstep0).1, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [upd, ↓reduceIte]

end Gabbro.Core.Goal.M1
