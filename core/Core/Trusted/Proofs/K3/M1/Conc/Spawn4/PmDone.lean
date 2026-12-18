module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.PmClass
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.PmSteps

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Done and not-done facts at `p_preempt` (assignment K3-W6b): context `0` is
  done at the addresses whose instruction is visible (`5, 6, 7, 9, 10`) and
  when it has ended, not done at its two `const`s; context `2` is done at its
  send address `11` and when it has ended, not done at its jump with theEnded
  flag clear.
-/

/-- Context `0` is done at the visible addresses of `p_preempt` and when ended. -/
theorem pm_done0 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : PmInv u)
    (hpc : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨
      (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ u.ref.ended 0 = true) :
    Done (impl M p_preempt h) 0 u := by
  intro l v hstep hactor
  obtain ⟨-, -, hpcfact⟩ := implStep_pm_class hE hf hc hu hstep
  rcases hpcfact with ⟨rfl, h1, -, hend0, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨c, m, rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨x, rfl, -⟩ | ⟨c, pc, n, sc, ds, rfl, -⟩ | ⟨cell, w, rfl, -⟩ | ⟨x, rfl, -⟩
  · exfalso
    rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      rcases hpc with h3 | h3 | h3 | h3 | h3 | h3
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Bool.false_ne_true (hend0.symm.trans h3)
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Bool.false_ne_true (hend0.symm.trans h3)
  · exact pm_visible_sendA
  · exact pm_visible_sendB
  · exact pm_visible_spawn
  · exact pm_visible_preempt
  · exact pm_visible_end0
  · have h01 := Option.some.inj (pm_actor_sendC.symm.trans hactor)
    exact absurd h01 (show ¬ ((2 : Ctx) = 0) by decide)
  · have h01 := Option.some.inj (pm_actor_jump2.symm.trans hactor)
    exact absurd h01 (show ¬ ((2 : Ctx) = 0) by decide)
  · have hcontra := pm_actor_recv.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_crash.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_writeBack.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_spec.symm.trans hactor
    cases hcontra
  · have hcontra := FamB.impl_actor_noise.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_drain.symm.trans hactor
    cases hcontra

/-- Context `2` is done at its send address `11` and when it has ended. -/
theorem pm_done2 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : PmInv u)
    (hpc : (u.ctl 2).pc = 11 ∨ u.ref.ended 2 = true) :
    Done (impl M p_preempt h) 2 u := by
  intro l v hstep hactor
  obtain ⟨-, -, hpcfact⟩ := implStep_pm_class hE hf hc hu hstep
  rcases hpcfact with ⟨rfl, -, -, -, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, -, -, hend2, -⟩ | ⟨rfl, h2pc, -, -, hend2, -⟩ |
    ⟨c, m, rfl, -⟩ | ⟨rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨c, pc, n, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl, -⟩ | ⟨x, rfl, -⟩
  · have h01 := Option.some.inj (FamB.impl_actor_jump.symm.trans hactor)
    exact absurd h01 (show ¬ ((0 : Ctx) = 2) by decide)
  · have h01 := Option.some.inj (pm_actor_sendA.symm.trans hactor)
    exact absurd h01 (show ¬ ((0 : Ctx) = 2) by decide)
  · have h01 := Option.some.inj (pm_actor_sendB.symm.trans hactor)
    exact absurd h01 (show ¬ ((0 : Ctx) = 2) by decide)
  · have h01 := Option.some.inj (pm_actor_spawn.symm.trans hactor)
    exact absurd h01 (show ¬ ((0 : Ctx) = 2) by decide)
  · have h01 := Option.some.inj (pm_actor_preempt.symm.trans hactor)
    exact absurd h01 (show ¬ ((0 : Ctx) = 2) by decide)
  · have h01 := Option.some.inj (pm_actor_end0.symm.trans hactor)
    exact absurd h01 (show ¬ ((0 : Ctx) = 2) by decide)
  · exact pm_visible_sendC
  · exfalso
    rcases hpc with h3 | h3
    · omega
    · exact Bool.false_ne_true (hend2.symm.trans h3)
  · have hcontra := pm_actor_recv.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_crash.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_writeBack.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_spec.symm.trans hactor
    cases hcontra
  · have hcontra := FamB.impl_actor_noise.symm.trans hactor
    cases hcontra
  · have hcontra := pm_actor_drain.symm.trans hactor
    cases hcontra

/-- Context `0` is not done at its two `const`s: the invisible const steps
    stand there. -/
theorem pm_not_done0 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : PmInv u)
    (hpc : (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 8) :
    ¬ Done (impl M p_preempt h) 0 u := by
  intro hdone
  have hst0 : u.ref.started 0 = true := hu.1.1
  have hend0 : u.ref.ended 0 = false := by
    rcases hu.2.2.2.2.2.2.1 with h | h
    · exact h
    · exfalso
      rcases hpc with h1 | h1 <;> omega
  have hfin : ¬ CodeFinal (Decl.ofText p_preempt) u :=
    pm_not_codeFinal hst0 hend0 (pPreempt_declAt.1 0)
  have haj0 := ctl_atJoin_fields (hu.2.2.2.2.2.2.2.2.2.1 0 0).2.2.2.2.2.2.2.2
    (elaborateText p_preempt)
  have hctlLab : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj0.2.2.2.2.2.2, List.foldl_nil]
  have hctl : (u.ctl 0).ctl = [] := (hu.2.2.2.2.2.2.2.2.2.1 0 0).2.2.2.2.2.2.2.2
  have hf' : ({ h with isolated := fun _ => false, wall := fun _ => 0 } : Hw).faults =
      false := hf
  have hc' : ({ h with isolated := fun _ => false, wall := fun _ => 0 } : Hw).cpuFaults =
      false := hc
  have hro : ∀ d cell wt, readsOthers (M.code p_preempt) u
      (.act 0 none false d cell wt false) = false := by
    intro d cell wt
    rcases hpc with h1 | h1
    · have hinstr1 : (M.code p_preempt).instr (u.ctl 0).pc =
          some (.const 0 2) := by
        rw [pPreempt_code_of hE, pPreempt_instr]
        simp only [h1, ↓reduceIte]
      simp only [readsOthers, hinstr1]
    · have hinstr1 : (M.code p_preempt).instr (u.ctl 0).pc =
          some (.const 0 0) := by
        rw [pPreempt_code_of hE, pPreempt_instr]
        simp only [h1, show ¬ ((8 : Nat) = 4) by omega, show ¬ ((8 : Nat) = 5) by omega,
          show ¬ ((8 : Nat) = 6) by omega, show ¬ ((8 : Nat) = 7) by omega, ↓reduceIte]
      simp only [readsOthers, hinstr1]
  obtain ⟨d, cell, wt, v, hcstep, -⟩ : ∃ d cell wt v,
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt)
        ({ h with isolated := fun _ => false, wall := fun _ => 0 } : Hw) u
        (some (.act 0 none false d cell wt false)) v ∧ True := by
    rcases hpc with h1 | h1
    · obtain ⟨d, cell, wt, v, hcstep, -⟩ := pm_const_step h1 hctlLab hst0 hend0 hfin hctl
      exact ⟨d, cell, wt, v, hcstep, True.intro⟩
    · obtain ⟨d, cell, wt, v, hcstep, -⟩ :=
        pm_const0_step h1 hctlLab hst0 hend0 hfin hctl
      exact ⟨d, cell, wt, v, hcstep, True.intro⟩
  have hstepimpl : (impl M p_preempt h).step u (some FamB.f1JumpLabel) v := by
    refine ⟨some (.act 0 none false d cell wt false), fun _ => 0, ?_, ?_⟩
    · rw [pPreempt_code_of hE]
      exact hcstep
    · simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel, hro,
        Option.some.injEq, Prod.mk.injEq]
      rfl
  have hvis := hdone _ v hstepimpl FamB.impl_actor_jump
  rw [FamB.impl_visible_jump] at hvis
  exact Bool.false_ne_true hvis

/-- The jump step of context `2` at address `12` of `p_preempt`. -/
theorem pm_jump2_step {h : Hw} {u : CSys} (hu : PmInv u)
    (hpc : (u.ctl 2).pc = 12) (hst2 : u.ref.started 2 = true)
    (hend2 : u.ref.ended 2 = false) :
    ∃ d cell wt v, CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 2 none false d cell wt false)) v := by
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
  have hfin : ¬ CodeFinal (Decl.ofText p_preempt) u :=
    fun hfin => Bool.false_ne_true
      (hend2.symm.trans (hfin 2 hst2 (pPreempt_declAt.1 2)))
  have hstep0 := CStep.act hfin (pPreempt_declAt.1 2) hst2 hend2 hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  exact ⟨_, _, _, _, hstep0⟩

/-- Context `2` is not done at its jump with the ended flag clear. -/
theorem pm_not_done2 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : PmInv u)
    (hpc : (u.ctl 2).pc = 12) (hst2 : u.ref.started 2 = true)
    (hend2 : u.ref.ended 2 = false) :
    ¬ Done (impl M p_preempt h) 2 u := by
  intro hdone
  have hf0 : ({ h with isolated := fun _ => false, wall := fun _ => 0 } : Hw).faults =
      false := hf
  have hc0 : ({ h with isolated := fun _ => false, wall := fun _ => 0 } : Hw).cpuFaults =
      false := hc
  obtain ⟨d, cell, wt, v, hcstep⟩ := pm_jump2_step (h :=
    { h with isolated := fun _ => false, wall := fun _ => 0 }) hu hpc hst2 hend2
  have hro : readsOthers (M.code p_preempt) u (.act 2 none false d cell wt false) =
      false := by
    have hinstr1 : (M.code p_preempt).instr (u.ctl 2).pc = some (.jump 11) := by
      rw [pPreempt_code_of hE, pPreempt_instr]
      simp only [hpc, show ¬ ((12 : Nat) = 4) by omega, show ¬ ((12 : Nat) = 5) by omega,
        show ¬ ((12 : Nat) = 6) by omega, show ¬ ((12 : Nat) = 7) by omega,
        show ¬ ((12 : Nat) = 8) by omega, show ¬ ((12 : Nat) = 9) by omega,
        show ¬ ((12 : Nat) = 10) by omega, show ¬ ((12 : Nat) = 11) by omega, ↓reduceIte]
    simp only [readsOthers, hinstr1]
  have hstepimpl : (impl M p_preempt h).step u (some pmJump2Label) v := by
    refine ⟨some (.act 2 none false d cell wt false), fun _ => 0, ?_, ?_⟩
    · rw [pPreempt_code_of hE]
      exact hcstep
    · simp only [Option.map_some, CEv.untimed, Option.map_none, pmJump2Label, hro,
        Option.some.injEq, Prod.mk.injEq]
      rfl
  have hvis := hdone _ v hstepimpl pm_actor_jump2
  rw [pm_visible_jump2] at hvis
  exact Bool.false_ne_true hvis

end Gabbro.Core.Goal.M1
