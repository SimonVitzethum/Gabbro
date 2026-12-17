module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.ClassReachA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Single acting steps at `p_spawnjoin` (assignment K3-W6), over the trusted elaboration: from an
  `SjInv` state, each instruction of context `0` (and the `stop` of context `1`) fires as a step
  of machine A, the successor keeps the invariant (by the classification), and the successor's
  program counter is as stated. These are the building blocks of the concrete occurrence runs.
-/

/-- The instruction at every sending address of `p_spawnjoin` is the send of register `0`. -/
theorem sj_instr_send_at {n : Nat} (hn : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 9) :
    (elaborateText p_spawnjoin).instr n = some (.send 0 0 0 0 false none) := by
  rw [pSpawnJoin_instr]
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 3) by omega,
      show ¬ ((2 : Nat) = 4) by omega, show ¬ ((2 : Nat) = 5) by omega,
      show ¬ ((2 : Nat) = 6) by omega, show ¬ ((2 : Nat) = 7) by omega,
      show ¬ ((2 : Nat) = 8) by omega, show ¬ ((2 : Nat) = 9) by omega,
      show ¬ ((2 : Nat) = 10) by omega, show ¬ ((4 : Nat) = 1) by omega,
      show ¬ ((4 : Nat) = 2) by omega, show ¬ ((4 : Nat) = 3) by omega,
      show ¬ ((4 : Nat) = 5) by omega, show ¬ ((4 : Nat) = 6) by omega,
      show ¬ ((4 : Nat) = 7) by omega, show ¬ ((4 : Nat) = 8) by omega,
      show ¬ ((4 : Nat) = 9) by omega, show ¬ ((4 : Nat) = 10) by omega,
      show ¬ ((6 : Nat) = 1) by omega, show ¬ ((6 : Nat) = 2) by omega,
      show ¬ ((6 : Nat) = 3) by omega, show ¬ ((6 : Nat) = 4) by omega,
      show ¬ ((6 : Nat) = 5) by omega, show ¬ ((6 : Nat) = 7) by omega,
      show ¬ ((6 : Nat) = 8) by omega, show ¬ ((6 : Nat) = 9) by omega,
      show ¬ ((6 : Nat) = 10) by omega, show ¬ ((9 : Nat) = 1) by omega,
      show ¬ ((9 : Nat) = 2) by omega, show ¬ ((9 : Nat) = 3) by omega,
      show ¬ ((9 : Nat) = 4) by omega, show ¬ ((9 : Nat) = 5) by omega,
      show ¬ ((9 : Nat) = 6) by omega, show ¬ ((9 : Nat) = 7) by omega,
      show ¬ ((9 : Nat) = 8) by omega, show ¬ ((9 : Nat) = 10) by omega, ↓reduceIte]

/-- The `const` step of context `0` from an invariant state at address `1`. -/
theorem const_step_sj {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) (hpc : (u.ctl 0).pc = 4) :
    ∃ d cell w v, CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
        (some (.act 0 none false d cell w false)) v ∧
      SjInv v ∧ (v.ctl 0).pc = 8 ∧ v.ref.ended 1 = u.ref.ended 1 := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hinstr : (elaborateText p_spawnjoin).instr (u.ctl 0).pc = some (.const 0 1) := by
    rw [hpc, pSpawnJoin_instr]
    simp only [↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
      (h.dur (.const 0 1) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 1))) u.wallTimeline
      (.const 0 1) none
      ((((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) :=
    Exec.const 0 1
  have hstep0 := CStep.act (sj_not_codeFinal ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther,
      hctlInv⟩) (sj_not_outside 0)
    (sj_started_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩)
    (sj_not_ended_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩) hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_sj_class hf hc ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstep0).1, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 5
    rw [haj.1, hpc]
  · rfl

/-- The send step of context `0` from an invariant state at a sending address: register `0`
    holds `1` with label `0` there, so the message is `⟨1, 0, 1⟩` on channel `0`, unreleased,
    without authority. -/
theorem send_step_sj {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u)
    (hpcmem : (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 12) :
    ∃ d cell w v, CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
        (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d cell w false)) v ∧
      SjInv v ∧ (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧ v.ref.ended 1 = u.ref.ended 1 := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hpcne : (u.ctl 0).pc ≠ 1 := by
    rcases hpcmem with h1 | h1 | h1 | h1 <;> omega
  have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
    have hreg := sj_reg_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
    rw [if_neg hpcne] at hreg
    exact (haj.2.1 0).trans hreg
  have hlabA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0 = 0 :=
    (haj.2.2.1 0).trans (hctlInv 0 0).2.1
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 = false :=
    (haj.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
  have hctlLabA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (elaborateText p_spawnjoin).instr (u.ctl 0).pc =
      some (.send 0 0 0 0 false none) := sj_instr_send_at hpcmem
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
      (h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.send 0 0 0 0 false none))) u.wallTimeline
      (.send 0 0 0 0 false none)
      (some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 then 0
            else ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
          (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) none)))
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) :=
    Exec.send 0 0 0 0 false none
  have hstep0 := CStep.act (sj_not_codeFinal ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther,
      hctlInv⟩) (sj_not_outside 0)
    (sj_started_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩)
    (sj_not_ended_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩) hinstr hexec
  have hr : (some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 then 0
            else ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
          (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) none)) : Option Step) =
      some (.send 0 ⟨1, 0, 1⟩ 0 false none) := by
    simp only [hregA, hlabA, hrelA, hctlLabA, authMsg, Bool.false_and, ↓reduceIte,
      joinLabel_zero_zero, Bool.false_eq_true, ite_false, Option.some.injEq, reduceCtorEq]
  have hvis : visibleTo u.ref (some (.send 0
        ⟨((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0,
          joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
            (if false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 then 0
              else ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
            (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab),
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0⟩ 0
          (false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0)
          (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) none))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_sj_class hf hc ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstep0).1, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
    rw [haj.1]
  · rfl

/-- The spawn step of context `0` at address `3`: it spawns context `1` in domain `0`. -/
theorem spawn_step_sj {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) (hpc : (u.ctl 0).pc = 6) :
    ∃ d cell w v, CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
        (some (.act 0 (some (.spawn 0 1 0)) true d cell w false)) v ∧
      SjInv v ∧ (v.ctl 0).pc = 10 ∧ v.ref.started 1 = true ∧
        v.ref.ended 1 = u.ref.ended 1 := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hpcne : (u.ctl 0).pc ≠ 1 := by rw [hpc]; omega
  have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
    have hreg := sj_reg_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
    rw [if_neg hpcne] at hreg
    exact (haj.2.1 0).trans hreg
  have hinstr : (elaborateText p_spawnjoin).instr (u.ctl 0).pc = some (.spawn 0 0) := by
    rw [hpc, pSpawnJoin_instr]
    simp only [show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 2) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
      (h.dur (.spawn 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.spawn 0 0))) u.wallTimeline
      (.spawn 0 0)
      (some (.spawn 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0) 0))
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) :=
    Exec.spawn 0 0
  have hstep0 := CStep.act (sj_not_codeFinal ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther,
      hctlInv⟩) (sj_not_outside 0)
    (sj_started_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩)
    (sj_not_ended_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩) hinstr hexec
  have hr : (some (.spawn 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0) 0) :
      Option Step) = some (.spawn 0 1 0) := by
    simp only [hregA, Option.some.injEq]
  have hvis : visibleTo u.ref (some (.spawn 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0) 0)) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_sj_class hf hc ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstep0).1, ?_, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 7
    rw [haj.1, hpc]
  · rfl
  · rfl

/-- The join step of context `0` at address `5`, when context `1` has ended. -/
theorem join_step_sj {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) (hpc : (u.ctl 0).pc = 8) (hended1 : u.ref.ended 1 = true) :
    ∃ d cell w v, CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
        (some (.act 0 (some (.join 0 1)) true d cell w false)) v ∧
      SjInv v ∧ (v.ctl 0).pc = 9 := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hpcne : (u.ctl 0).pc ≠ 1 := by rw [hpc]; omega
  have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
    have hreg := sj_reg_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
    rw [if_neg hpcne] at hreg
    exact (haj.2.1 0).trans hreg
  have hinstr : (elaborateText p_spawnjoin).instr (u.ctl 0).pc = some (.join 0) := by
    rw [hpc, pSpawnJoin_instr]
    simp only [show ¬ ((5 : Nat) = 1) by omega, show ¬ ((5 : Nat) = 2) by omega,
      show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
      (h.dur (.join 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.join 0))) u.wallTimeline
      (.join 0)
      (some (.join 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0)))
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) :=
    Exec.join 0 (by rw [hregA]; exact hended1)
  have hstep0 := CStep.act (sj_not_codeFinal ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther,
      hctlInv⟩) (sj_not_outside 0)
    (sj_started_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩)
    (sj_not_ended_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩) hinstr hexec
  have hr : (some (.join 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0)) :
      Option Step) = some (.join 0 1) := by
    simp only [hregA, Option.some.injEq]
  have hvis : visibleTo u.ref (some (.join 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_sj_class hf hc ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 9
  rw [haj.1, hpc]

/-- The stop step of context `1` from an invariant state where it has started and not ended. -/
theorem stop_step_sj {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) (hst1 : u.ref.started 1 = true) (hend1 : u.ref.ended 1 = false) :
    ∃ d cell w v, CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
        (some (.act 1 (some (.endCtx 1)) true d cell w false)) v ∧
      SjInv v ∧ (v.ctl 1).pc = 14 ∧ v.ref.ended 1 = true ∧ (v.ctl 0) = (u.ctl 0) := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have hinstr : (elaborateText p_spawnjoin).instr (u.ctl 1).pc = some .stop := by
    rw [hpc1, pSpawnJoin_instr]
    simp only [show ¬ ((8 : Nat) = 1) by omega, show ¬ ((8 : Nat) = 2) by omega,
      show ¬ ((8 : Nat) = 3) by omega, show ¬ ((8 : Nat) = 4) by omega,
      show ¬ ((8 : Nat) = 5) by omega, show ¬ ((8 : Nat) = 6) by omega,
      show ¬ ((8 : Nat) = 7) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin))
      (h.dur .stop (u.uarch (h.timingCell (u.ref.dom 1)))
        (ctlView (u.ctl 1) .stop)) u.wallTimeline
      .stop (some (.endCtx 1)) ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) :=
    Exec.stop
  have hstep0 := CStep.act (sj_not_codeFinal ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther,
      hctlInv⟩) (sj_not_outside 1) hst1 hend1 hinstr hexec
  have hvis : visibleTo u.ref (some (.endCtx 1)) = true := by
    simp only [visibleTo]
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_sj_class hf hc ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstep0).1,
    (cstep_sj_class hf hc ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstep0).1.2.2.2.2.2.1,
    rfl, rfl⟩

/-- The jump step of context `0` from an invariant state at address `7` or `10` to the tail. -/
theorem jump_step_sj {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SjInv u) (hpc : (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 13) :
    ∃ d cell w v, CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
        (some (.act 0 none false d cell w false)) v ∧
      SjInv v ∧ (v.ctl 0).pc = 12 := by
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have hinstr : (elaborateText p_spawnjoin).instr (u.ctl 0).pc = some (.jump 12) := by
    rw [pSpawnJoin_instr]
    rcases hpc with h1 | h1 <;> rw [h1] <;>
      simp only [show ¬ ((7 : Nat) = 1) by omega, show ¬ ((7 : Nat) = 2) by omega,
        show ¬ ((7 : Nat) = 3) by omega, show ¬ ((7 : Nat) = 4) by omega,
        show ¬ ((7 : Nat) = 5) by omega, show ¬ ((7 : Nat) = 6) by omega,
        show ¬ ((7 : Nat) = 8) by omega, show ¬ ((7 : Nat) = 9) by omega,
        show ¬ ((7 : Nat) = 10) by omega, show ¬ ((10 : Nat) = 1) by omega,
        show ¬ ((10 : Nat) = 2) by omega, show ¬ ((10 : Nat) = 3) by omega,
        show ¬ ((10 : Nat) = 4) by omega, show ¬ ((10 : Nat) = 5) by omega,
        show ¬ ((10 : Nat) = 6) by omega, show ¬ ((10 : Nat) = 7) by omega,
        show ¬ ((10 : Nat) = 8) by omega, show ¬ ((10 : Nat) = 9) by omega, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
      (h.dur (.jump 12) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump 12))) u.wallTimeline
      (.jump 12) none { ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := 12 } :=
    Exec.jump 12
  have hstep0 := CStep.act (sj_not_codeFinal ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther,
      hctlInv⟩) (sj_not_outside 0)
    (sj_started_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩)
    (sj_not_ended_zero ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩) hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_sj_class hf hc ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]

end Gabbro.Core.Goal.M1
