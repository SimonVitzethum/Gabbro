module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Code
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.CodePreempt
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The concrete opening steps of `p_preempt`: from states with the stated control and
  reference facts, the constant, the first send, the spawn, the preempt, the overwriting
  constant and the following send fire as steps of machine A over the trusted elaboration.
  The `const 0` after the preempt overwrites the phantom label `1 <<< 64` that the preempt
  execution writes into register `0` (`Exec.preempt`), so the following send carries label `0`.
-/

/-- The state is not final when context `0` has started and not ended and is no outside party. -/
theorem pm_not_codeFinal {u : CSys} (hst : u.ref.started 0 = true)
    (hend : u.ref.ended 0 = false) (hout : (Decl.ofText p_preempt).outside 0 = false) :
    ¬ CodeFinal (Decl.ofText p_preempt) u := by
  intro hfin
  have hended := hfin 0 hst hout
  rw [hend] at hended
  cases hended

/-- The `const` step of context `0` at address `4` of `p_preempt`. -/
theorem pm_const_step {h : Hw} {u : CSys} (hpc : (u.ctl 0).pc = 4)
    (hctlLab : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0)
    (hst0 : u.ref.started 0 = true) (hend0 : u.ref.ended 0 = false)
    (hfin : ¬ CodeFinal (Decl.ofText p_preempt) u) (hctl : (u.ctl 0).ctl = []) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 none false d cell w false)) v ∧
      (v.ctl 0).pc = 5 ∧ (v.ctl 0).reg 0 = 2 ∧ (v.ctl 0).lab 0 = 0 ∧
      (v.ctl 0).rel 0 = false ∧ (v.ctl 0).ctl = [] ∧
      v.ref.ended = u.ref.ended ∧ v.ref.started = u.ref.started ∧
      v.ref.locks = u.ref.locks ∧ v.ref.ticket = u.ref.ticket ∧
      v.ref.held = u.ref.held ∧ v.ref.dom = u.ref.dom := by
  have haj := ctl_atJoin_fields hctl (elaborateText p_preempt)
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
  have hstep0 := CStep.act hfin (pPreempt_declAt.1 0) hst0 hend0 hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 5
    rw [haj.1, hpc]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 (2 % 2 ^ 64) 0 = 2
    rw [updAtSelf]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0
      ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab 0 = 0
    rw [updAtSelf, hctlLab]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 false 0 = false
    rw [updAtSelf]
  · simp only [upd, ↓reduceIte]
    exact haj.2.2.2.2.2.2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The first send step of context `0` at address `5` of `p_preempt`: register `0` holds `2`
    with label `0`, so the message is `⟨2, 0, 2⟩` on channel `0`. -/
theorem pm_send_step {h : Hw} {u : CSys} (hpc : (u.ctl 0).pc = 5)
    (hreg : (u.ctl 0).reg 0 = 2) (hlab : (u.ctl 0).lab 0 = 0)
    (hrel : (u.ctl 0).rel 0 = false) (hctl : (u.ctl 0).ctl = [])
    (hst0 : u.ref.started 0 = true) (hend0 : u.ref.ended 0 = false)
    (hfin : ¬ CodeFinal (Decl.ofText p_preempt) u) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d cell w false)) v ∧
      (v.ctl 0).pc = 6 ∧ (v.ctl 0).lab 0 = 0 ∧ v.ref.ended = u.ref.ended ∧
      v.ref.started = u.ref.started ∧
      v.ref.locks = u.ref.locks ∧ v.ref.ticket = u.ref.ticket ∧
      v.ref.held = u.ref.held ∧ v.ref.dom = u.ref.dom ∧
      (v.ctl 0).reg 0 = 2 ∧ (v.ctl 0).ctl = [] := by
  have haj := ctl_atJoin_fields hctl (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
    rw [haj.2.1 0]; exact hreg
  have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj.2.2.1 0]; exact hlab
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false := by
    rw [haj.2.2.2.1 0]; exact hrel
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
  have hstep0 := CStep.act hfin (pPreempt_declAt.1 0) hst0 hend0 hinstr hexec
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
  refine ⟨_, _, _, _, hstep0, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 6
    rw [haj.1, hpc]
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0
    exact hlabA
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2
    exact hregA
  · simp only [upd, ↓reduceIte]
    exact haj.2.2.2.2.2.2

/-- The spawn step of context `0` at address `6` of `p_preempt`: it spawns context `2` in
    domain `0`, preserving locks, tickets and held handles. -/
theorem pm_spawn_step {h : Hw} {u : CSys} (hpc : (u.ctl 0).pc = 6)
    (hreg : (u.ctl 0).reg 0 = 2) (hlab : (u.ctl 0).lab 0 = 0) (hctl : (u.ctl 0).ctl = [])
    (hst0 : u.ref.started 0 = true) (hend0 : u.ref.ended 0 = false)
    (hfin : ¬ CodeFinal (Decl.ofText p_preempt) u)
    (hlocks : ∀ lk, u.ref.locks lk = none) (htickets : ∀ c lk, u.ref.ticket c lk = none)
    (hdom2 : u.ref.dom 2 = 0) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.spawn 0 2 0)) true d cell w false)) v ∧
      (v.ctl 0).pc = 7 ∧ (v.ctl 0).reg 0 = 2 ∧ (v.ctl 0).lab 0 = 0 ∧ (v.ctl 0).ctl = [] ∧
      v.ref.started 2 = true ∧ v.ref.started 0 = u.ref.started 0 ∧ v.ref.ended = u.ref.ended ∧
      (∀ lk, v.ref.locks lk = none) ∧ (∀ c lk, v.ref.ticket c lk = none) ∧
      (∀ c, v.ref.held c = u.ref.held c) ∧ v.ref.dom = u.ref.dom := by
  have haj := ctl_atJoin_fields hctl (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
    rw [haj.2.1 0]; exact hreg
  have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj.2.2.1 0]; exact hlab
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
  have hstep0 := CStep.act hfin (pPreempt_declAt.1 0) hst0 hend0 hinstr hexec
  have hr : (some (.spawn 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) 0) :
      Option Step) = some (.spawn 0 2 0) := by
    simp only [hregA, Option.some.injEq]
  have hvis : visibleTo u.ref (some (.spawn 0
      (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) 0)) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 7
    rw [haj.1, hpc]
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2
    exact hregA
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0
    exact hlabA
  · simp only [upd, ↓reduceIte]
    exact haj.2.2.2.2.2.2
  · rfl
  · intro lk
    exact hlocks lk
  · intro c lk
    exact htickets c lk
  · intro c
    rfl
  · funext c
    show upd u.ref.dom 2 0 c = u.ref.dom c
    by_cases hc2 : c = 2
    · subst hc2
      rw [updAtSelf]
      exact hdom2.symm
    · rw [updAtOther _ _ hc2]

/-- The preempt step of context `0` at address `7` of `p_preempt`: register `0` becomes the
    number of distinct handles of context `2` (here `0`, its held list being empty) with the
    phantom label `1 <<< 64`, and context `2` ends. -/
theorem pm_preempt_step {h : Hw} {u : CSys} (hpc : (u.ctl 0).pc = 7)
    (hreg : (u.ctl 0).reg 0 = 2) (hctl : (u.ctl 0).ctl = [])
    (hst0 : u.ref.started 0 = true) (hend0 : u.ref.ended 0 = false)
    (hfin : ¬ CodeFinal (Decl.ofText p_preempt) u)
    (hst2 : u.ref.started 2 = true) (hend2 : u.ref.ended 2 = false)
    (hlocks : ∀ lk, u.ref.locks lk = none) (htickets : ∀ lk, u.ref.ticket 2 lk = none)
    (hheld2 : u.ref.held 2 = []) :
    ∃ d cell w v shp, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)) v ∧
      (v.ctl 0).pc = 8 ∧ (v.ctl 0).reg 0 = 0 ∧ (v.ctl 0).lab 0 = 1 <<< 64 ∧
      (v.ctl 0).rel 0 = false ∧ (v.ctl 0).ctl = [] ∧
      v.ref.ended 2 = true ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      v.ref.started = u.ref.started ∧ v.ref.started 0 = true ∧ v.ref.ended 0 = false := by
  have haj := ctl_atJoin_fields hctl (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
    rw [haj.2.1 0]; exact hreg
  have hctlLabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (elaborateText p_preempt).instr (u.ctl 0).pc = some (.preempt 0) := by
    rw [hpc, pPreempt_instr]
    simp only [show ¬ ((7 : Nat) = 4) by omega, show ¬ ((7 : Nat) = 5) by omega,
      show ¬ ((7 : Nat) = 6) by omega, ↓reduceIte]
  have hprem : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 ≠ 0 ∧
      u.ref.started (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) = true ∧
      u.ref.ended (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) = false ∧
      (∀ lk rk, u.ref.locks lk ≠
        some (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0, rk)) ∧
      (∀ lk, u.ref.ticket (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) lk = none) := by
    rw [hregA]
    have hlocks2 : ∀ lk rk, u.ref.locks lk ≠ some (2, rk) := by
      intro lk rk hlock
      rw [hlocks lk] at hlock
      cases hlock
    exact ⟨by omega, hst2, hend2, hlocks2, fun lk => htickets lk⟩
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt))
      (h.dur (.preempt 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.preempt 0))) u.wallTimeline
      (.preempt 0)
      (some (.preempt 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0) (joinLabel (joinLabel ((u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0)).foldl
        (fun a h => joinLabel a (cellLabel u.ref h)) 0)
      (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
    (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab))))
      ((((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
        (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
        (joinLabel (1 <<< 64) ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next) :=
    Exec.preempt 0 hprem
  have hstep0 := CStep.act hfin (pPreempt_declAt.1 0) hst0 hend0 hinstr hexec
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
  refine ⟨_, _, _, _, _, hstep0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 8
    rw [haj.1, hpc]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0
      ((distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
        % 2 ^ 64) 0 = 0
    rw [updAtSelf, hregA, hheld2]
    simp only [distinct, List.length_nil]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0
      (joinLabel (1 <<< 64) ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab) 0 = 1 <<< 64
    rw [updAtSelf, hctlLabA]
    simp only [joinLabel, Nat.or_zero]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 false 0 = false
    rw [updAtSelf]
  · simp only [upd, ↓reduceIte]
    exact haj.2.2.2.2.2.2
  · rfl
  · rfl
  · rfl
  · exact hst0
  · exact hend0

/-- The overwriting `const` step of context `0` at address `8` of `p_preempt`: register `0`
    becomes `0` with label `0`, discarding the phantom label of the preceding preempt. -/
theorem pm_const0_step {h : Hw} {u : CSys} (hpc : (u.ctl 0).pc = 8)
    (hctlLab : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0)
    (hst0 : u.ref.started 0 = true) (hend0 : u.ref.ended 0 = false)
    (hfin : ¬ CodeFinal (Decl.ofText p_preempt) u) (hctl : (u.ctl 0).ctl = []) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 none false d cell w false)) v ∧
      (v.ctl 0).pc = 9 ∧ (v.ctl 0).reg 0 = 0 ∧ (v.ctl 0).lab 0 = 0 ∧
      (v.ctl 0).rel 0 = false ∧ (v.ctl 0).ctl = [] ∧
      v.ref.ended = u.ref.ended ∧ v.ref.started = u.ref.started ∧
      v.ref.locks = u.ref.locks ∧ v.ref.ticket = u.ref.ticket ∧
      v.ref.held = u.ref.held ∧ v.ref.dom = u.ref.dom := by
  have haj := ctl_atJoin_fields hctl (elaborateText p_preempt)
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
  have hstep0 := CStep.act hfin (pPreempt_declAt.1 0) hst0 hend0 hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 9
    rw [haj.1, hpc]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 (0 % 2 ^ 64) 0 = 0
    rw [updAtSelf]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0
      ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab 0 = 0
    rw [updAtSelf, hctlLab]
  · simp only [upd, ↓reduceIte]
    show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 false 0 = false
    rw [updAtSelf]
  · simp only [upd, ↓reduceIte]
    exact haj.2.2.2.2.2.2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The first send step of context `0` at address `9` of `p_preempt`: register `0` holds `0`
    with label `0`, so the message is `⟨0, 0, 0⟩` on channel `0`. -/
theorem pm_send0_step {h : Hw} {u : CSys} (hpc : (u.ctl 0).pc = 9)
    (hreg : (u.ctl 0).reg 0 = 0) (hlab : (u.ctl 0).lab 0 = 0)
    (hrel : (u.ctl 0).rel 0 = false) (hctl : (u.ctl 0).ctl = [])
    (hst0 : u.ref.started 0 = true) (hend0 : u.ref.ended 0 = false)
    (hfin : ¬ CodeFinal (Decl.ofText p_preempt) u) :
    ∃ d cell w v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
        (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false)) v ∧
      (v.ctl 0).pc = 10 ∧ (v.ctl 0).lab 0 = 0 ∧ v.ref.ended = u.ref.ended ∧
      v.ref.started = u.ref.started ∧
      v.ref.locks = u.ref.locks ∧ v.ref.ticket = u.ref.ticket ∧
      v.ref.held = u.ref.held ∧ v.ref.dom = u.ref.dom ∧
      (v.ctl 0).reg 0 = 0 ∧ (v.ctl 0).ctl = [] := by
  have haj := ctl_atJoin_fields hctl (elaborateText p_preempt)
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
    rw [haj.2.1 0]; exact hreg
  have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj.2.2.1 0]; exact hlab
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false := by
    rw [haj.2.2.2.1 0]; exact hrel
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
  have hstep0 := CStep.act hfin (pPreempt_declAt.1 0) hst0 hend0 hinstr hexec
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
  refine ⟨_, _, _, _, hstep0, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 10
    rw [haj.1, hpc]
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0
    exact hlabA
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0
    exact hregA
  · simp only [upd, ↓reduceIte]
    exact haj.2.2.2.2.2.2

end Gabbro.Core.Goal.M1
