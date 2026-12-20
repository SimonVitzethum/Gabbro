module

public import Core.Trusted.Proofs.K3.Goal.Ac.EndsActA
public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification at `p_ends` from a free start: acting steps by the acting
  classification, outside steps a receive of context `0`, a crash or a write-back
  (no device write is pending), transient and noise steps keep the control.
-/

/-- Step classification at `p_ends` from a free start. -/
theorem ends_class_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    (hstable : hw.stableHw = true)
    {u : CSys} (hu : InvEndsFree u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u e v) :
    InvEndsFree v ∧ EndsEvForm u e ∧ (∀ st ∈ CEv.emit e, AllowedEndsFree st) := by
  have hu' := hu
  obtain ⟨hcore, hother, hendedOther, hbook, q, hreg0, hpcb, hask0, hask1, hendedImpl,
    hpend⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    have hC := CStep.act hfin hout hstarted hended hinstr hexec
    obtain ⟨hinv, hev⟩ := ends_act_free hf hc hu'
      (by omega : (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨
        (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨
        (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13) hC
    exact ⟨hinv, hev, ends_allowed_emit hev⟩
  | env houtStep =>
    rcases ends_outside_free hf hstable hcore hpend houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      have hev : EndsEvForm u (some (.env (.recv 0 m))) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))
      exact ⟨⟨refCore_recv hcore hl hp, hother, hendedOther, hbook, q, hreg0, hpcb, hask0,
        hask1, hendedImpl, hpend⟩, hev, ends_allowed_emit hev⟩
    · have hpc6 : (Ctl.init (elaborateText p_ends) 0).pc = 6 := ends_entry_elab 0
      have hev : EndsEvForm u (some (.env .crash)) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      refine ⟨⟨refCore_crash hcore, fun c _ => ⟨?_, ctlBook_init _ c⟩, fun c _ => rfl,
        ctlBook_init _ 0, ⟨0, rfl, ?_, ?_, ?_, ?_, rfl⟩⟩, hev, ends_allowed_emit hev⟩
      · show (Ctl.init (elaborateText p_ends) c).pc = 6
        exact ends_entry_elab c
      · change (6 ≤ (Ctl.init (elaborateText p_ends) 0).pc ∧
          (Ctl.init (elaborateText p_ends) 0).pc ≤ 13)
        rw [hpc6]
        exact ⟨by omega, by omega⟩
      · intro h
        rfl
      · intro h
        change 7 ≤ (Ctl.init (elaborateText p_ends) 0).pc at h
        rw [hpc6] at h
        omega
      · intro h
        rfl
    · have hev : EndsEvForm u (some (.env (.writeBack l))) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
      exact ⟨⟨refCore_writeBack hcore l, hother, hendedOther, hbook, q, hreg0, hpcb, hask0,
        hask1, hendedImpl, hpend⟩, hev, ends_allowed_emit hev⟩
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    have hev : EndsEvForm u (some (.spec 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS scS dsS)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pcS, nS, hw.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm⟩)))))))
    exact ⟨⟨refCore_spec hcore 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS dsS scS, hother,
      hendedOther, hbook, q, hreg0, hpcb, hask0, hask1, hendedImpl, hpend⟩, hev,
      ends_allowed_emit hev⟩
  | noise htouches =>
    rename_i cellS wS
    have hev : EndsEvForm u (some (.noise cellS wS)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨cellS, wS, rfl⟩)))))))))
    exact ⟨hu', hev, ends_allowed_emit hev⟩
  | glitch hfin hcpu hout hstarted hended =>
    rcases hcpu with h | h
    · rw [hc] at h; cases h
    · rw [hstable] at h; cases h
  | clockJump _ =>
    refine ⟨hu', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, _, rfl⟩)))))))), ?_⟩
    exact ends_allowed_emit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨_, _, rfl⟩))))))))

/-- Reachable-state classification at `p_ends` from a free start. -/
theorem ends_class_reaches {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    (hstable : hw.stableHw = true) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InvEndsFree s →
    ReachesBy (CStep (elaborateText p_ends) (Decl.ofText p_ends) hw) s es u →
    InvEndsFree u ∧ (∀ e ∈ es, ∃ s, EndsEvForm s e) ∧
      (∀ st ∈ emitted CEv.emit es, AllowedEndsFree st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := ends_class_free hf hc hstable hs hstep
    obtain ⟨ihinv, ihevs, ihsteps⟩ := ih hinv
    refine ⟨ihinv, ?_, ?_⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨_, hev⟩
      · exact ihevs e' he'
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihsteps st hst

/-- A per-step predicate proved at every event of a free-start `p_ends` run holds on
    the emitted run. -/
theorem ends_allSteps_reaches {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, InvEndsFree u →
      CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u e v →
      InvEndsFree v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InvEndsFree s →
    ReachesBy (CStep (elaborateText p_ends) (Decl.ofText p_ends) hw) s es u →
    InvEndsFree u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, Gabbro.Core.Goal.M1.Inout.allSteps_nil⟩
  | cons e hstep _ ih =>
    obtain ⟨hinv, hstepP⟩ := hP hs hstep
    obtain ⟨ihinv, ihall⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    have hafter := Gabbro.Core.Goal.M1.Inout.ref_after_emit hstep
    rw [hafter] at ihall
    simp only [emitted, List.flatMap_cons]
    exact Gabbro.Core.Goal.M1.Inout.allSteps_append hstepP ihall

end Gabbro.Core.Goal.M1.Ac
