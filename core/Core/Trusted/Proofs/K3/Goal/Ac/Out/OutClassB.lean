module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutClassA
public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutActB
public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutActC
public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Step classification at `p_out` from a free start: acting steps by the acting
  classification at the eighteen addresses, outside steps by the outside
  classification, transient and noise steps keep the control.
-/

/-- Step classification at `p_out` from a free start. -/
theorem out_class_free {hw : Hw} (hpw : hw.pageWords ≠ 0)
    (hconf1 : hw.confined 1 = true) (hdma : hw.dmaCoherent = true)
    (hflush : hw.iommuFlushOnRevoke = true) (hf : hw.faults = false)
    (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvOutFree hw u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_out) (Decl.ofText p_out) hw u e v) :
    InvOutFree hw v ∧ OutEvForm hw u e ∧ (∀ st ∈ CEv.emit e, AllowedOutFree hw st) := by
  have hu' := hu
  obtain ⟨href, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
    hphase⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := out_started_eq_zero hu' hstarted
    subst hc0
    have hC := CStep.act hfin hout hstarted hended hinstr hexec
    rcases hpcrange with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_early hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_mid hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_mid hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_mid hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_mid hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_mid hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_late hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_late hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_late hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_late hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
    · obtain ⟨hinv, hev⟩ := out_act_free_late hpw hu' (by omega) hC
      exact ⟨hinv, hev, out_allowed_emit hev⟩
  | env houtStep =>
    obtain ⟨hinv, hev⟩ := out_env_free hconf1 hdma hflush hf hu' houtStep
    exact ⟨hinv, hev, out_allowed_emit hev⟩
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := out_started_eq_zero hu' hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    have hev : OutEvForm hw u
        (some (.spec 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS scS dsS)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨pcS, nS, hw.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm⟩))))))))))))))))))
          ⟨pcS, nS, hw.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm⟩)))))))))))))
    exact ⟨⟨href, hother, hendedOther, hbook, hpcrange, hreg3f, hreg0f, hreg2f,
      hphase⟩, hev, out_allowed_emit hev⟩
  | noise htouches =>
    rename_i cellS wS
    have hev : OutEvForm hw u (some (.noise cellS wS)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨cellS, wS, rfl⟩))))))))))))))))))
    exact ⟨hu', hev, out_allowed_emit hev⟩
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification at `p_out` from a free start. -/
theorem out_class_reaches {hw : Hw} (hpw : hw.pageWords ≠ 0)
    (hconf1 : hw.confined 1 = true) (hdma : hw.dmaCoherent = true)
    (hflush : hw.iommuFlushOnRevoke = true) (hf : hw.faults = false)
    (hc : hw.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InvOutFree hw s →
    ReachesBy (CStep (elaborateText p_out) (Decl.ofText p_out) hw) s es u →
    InvOutFree hw u ∧ (∀ e ∈ es, ∃ s, OutEvForm hw s e) ∧
      (∀ st ∈ emitted CEv.emit es, AllowedOutFree hw st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := out_class_free hpw hconf1 hdma hflush hf hc hs hstep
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

/-- A per-step predicate proved at every event of a free-start `p_out` run holds on
    the emitted run. -/
theorem out_allSteps_reaches {hw : Hw} (hpw : hw.pageWords ≠ 0)
    (hconf1 : hw.confined 1 = true) (hdma : hw.dmaCoherent = true)
    (hflush : hw.iommuFlushOnRevoke = true) (hf : hw.faults = false)
    (hc : hw.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, InvOutFree hw u →
      CStep (elaborateText p_out) (Decl.ofText p_out) hw u e v →
      InvOutFree hw v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InvOutFree hw s →
    ReachesBy (CStep (elaborateText p_out) (Decl.ofText p_out) hw) s es u →
    InvOutFree hw u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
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
