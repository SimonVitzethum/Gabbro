module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivActLateA
public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification at `p_priv` from a free start: acting steps are dispatched to the
  early, middle and late ranges, outside steps are a receive of context `0`, a crash
  or a write-back, and transient and noise steps keep the control.
-/

/-- Step classification at `p_priv` from a free start. -/
theorem priv_class_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    (hstable : hw.stableHw = true)
    {u : CSys} (hu : InvPrivFree u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u e v) :
    InvPrivFree v ∧ PrivEvForm u e ∧ (∀ st ∈ CEv.emit e, AllowedPrivFree st) := by
  have hu' := hu
  obtain ⟨hcore, hother, hendedOther, hbook, hpcb, hreg7, hreg8, hreg9, hreg0,
    hask0, hask1, hask2, hask3, hendedLt, hpend⟩ := hu
  have hpcL : 10 ≤ (u.ctl 0).pc := hpcb.1
  have hpcH : (u.ctl 0).pc ≤ 35 := hpcb.2
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    have hC := CStep.act hfin hout hstarted hended hinstr hexec
    rcases (show (u.ctl 0).pc ≤ 17 ∨ 17 < (u.ctl 0).pc by omega) with hle | hgt
    · obtain ⟨hinv, hev⟩ := priv_act_early_free hf hc hu'
        (by omega : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨ (u.ctl 0).pc = 12 ∨
          (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨
          (u.ctl 0).pc = 16 ∨ (u.ctl 0).pc = 17) hC
      exact ⟨hinv, hev, priv_allowed_emit hev⟩
    · rcases (show (u.ctl 0).pc ≤ 26 ∨ 26 < (u.ctl 0).pc by omega) with hle2 | hgt2
      · obtain ⟨hinv, hev⟩ := priv_act_mid_free hf hc hu'
          (by omega : (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 ∨ (u.ctl 0).pc = 20 ∨
            (u.ctl 0).pc = 21 ∨ (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨
            (u.ctl 0).pc = 24 ∨ (u.ctl 0).pc = 25 ∨ (u.ctl 0).pc = 26) hC
        exact ⟨hinv, hev, priv_allowed_emit hev⟩
      · obtain ⟨hinv, hev⟩ := priv_act_late_free hf hc hu'
          (by omega : (u.ctl 0).pc = 27 ∨ (u.ctl 0).pc = 28 ∨ (u.ctl 0).pc = 29 ∨
            (u.ctl 0).pc = 30 ∨ (u.ctl 0).pc = 31 ∨ (u.ctl 0).pc = 32 ∨
            (u.ctl 0).pc = 33 ∨ (u.ctl 0).pc = 34 ∨ (u.ctl 0).pc = 35) hC
        exact ⟨hinv, hev, priv_allowed_emit hev⟩
  | env houtStep =>
    rcases priv_outside_free hf hstable hcore hpend houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      have hev : PrivEvForm u (some (.env (.recv 0 m))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m,
        rfl, hl, hp⟩))))))
      exact ⟨⟨refCore_recv hcore hl hp, hother, hendedOther, hbook, hpcb, hreg7, hreg8,
        hreg9, hreg0, hask0, hask1, hask2, hask3, hendedLt, hpend⟩, hev,
        priv_allowed_emit hev⟩
    · have hpc10 : (Ctl.init (elaborateText p_priv) 0).pc = 10 := priv_entry_elab 0
      have hev : PrivEvForm u (some (.env .crash)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))
      refine ⟨⟨refCore_crash hcore, fun c _ => ⟨?_, ctlBook_init _ c⟩, fun c _ => rfl,
        ctlBook_init _ 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · show (Ctl.init (elaborateText p_priv) c).pc = 10
        exact priv_entry_elab c
      · change (10 ≤ (Ctl.init (elaborateText p_priv) 0).pc ∧
          (Ctl.init (elaborateText p_priv) 0).pc ≤ 35)
        rw [hpc10]
        exact ⟨by omega, by omega⟩
      · intro h11; change 11 ≤ (Ctl.init (elaborateText p_priv) 0).pc at h11
        rw [hpc10] at h11
        omega
      · intro h1 h2; change 12 ≤ (Ctl.init (elaborateText p_priv) 0).pc at h1
        rw [hpc10] at h1
        omega
      · intro h1 h2; change 13 ≤ (Ctl.init (elaborateText p_priv) 0).pc at h1
        rw [hpc10] at h1
        omega
      · intro h; change 26 ≤ (Ctl.init (elaborateText p_priv) 0).pc at h
        rw [hpc10] at h
        omega
      · intro h
        rfl
      · intro h1 h2; change 14 ≤ (Ctl.init (elaborateText p_priv) 0).pc at h1
        rw [hpc10] at h1
        omega
      · intro h1 h2; change 17 ≤ (Ctl.init (elaborateText p_priv) 0).pc at h1
        rw [hpc10] at h1
        omega
      · intro h; change 20 ≤ (Ctl.init (elaborateText p_priv) 0).pc at h
        rw [hpc10] at h
        omega
      · intro h
        rfl
      · rfl
      · exact hev
      · exact priv_allowed_emit hev
    · have hev : PrivEvForm u (some (.env (.writeBack l))) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))
      exact ⟨⟨refCore_writeBack hcore l, hother, hendedOther, hbook, hpcb, hreg7, hreg8,
        hreg9, hreg0, hask0, hask1, hask2, hask3, hendedLt, hpend⟩, hev,
        priv_allowed_emit hev⟩
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    have hev : PrivEvForm u (some (.spec 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS scS dsS)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS,
        hw.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm⟩)))))))))
    exact ⟨⟨refCore_spec hcore 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS dsS scS, hother,
      hendedOther, hbook, hpcb, hreg7, hreg8, hreg9, hreg0, hask0, hask1, hask2, hask3,
      hendedLt, hpend⟩, hev, priv_allowed_emit hev⟩
  | noise htouches =>
    rename_i cellS wS
    have hev : PrivEvForm u (some (.noise cellS wS)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨cellS, wS, rfl⟩)))))))))
    exact ⟨hu', hev, priv_allowed_emit hev⟩
  | glitch hfin hcpu hout hstarted hended =>
    rcases hcpu with h | h <;>
      first
        | exact absurd h (fun hh => by rw [hc] at hh; cases hh)
        | exact absurd h (fun hh => by rw [hstable] at hh; cases hh)
  | clockJump _ =>
    refine ⟨hu', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, rfl⟩)))))))))))), ?_⟩
    exact priv_allowed_emit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, _, rfl⟩)))))))))))))

/-- Reachable-state classification at `p_priv` from a free start. -/
theorem priv_class_reaches {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    (hstable : hw.stableHw = true) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InvPrivFree s →
    ReachesBy (CStep (elaborateText p_priv) (Decl.ofText p_priv) hw) s es u →
    InvPrivFree u ∧ (∀ e ∈ es, ∃ s, PrivEvForm s e) ∧
      (∀ st ∈ emitted CEv.emit es, AllowedPrivFree st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := priv_class_free hf hc hstable hs hstep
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

/-- A per-step predicate proved at every event of a free-start `p_priv` run holds on
    the emitted run. -/
theorem priv_allSteps_reaches {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, InvPrivFree u →
      CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u e v →
      InvPrivFree v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InvPrivFree s →
    ReachesBy (CStep (elaborateText p_priv) (Decl.ofText p_priv) hw) s es u →
    InvPrivFree u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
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
