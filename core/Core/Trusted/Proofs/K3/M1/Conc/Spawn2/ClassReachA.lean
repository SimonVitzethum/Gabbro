module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ClassRunA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Reachable-state classification at `p_preempt` (assignment K3-W6): by induction on the run,
  every reachable state keeps `PmInv`, every event is classified, and every emitted step is
  allowed; plus the model-parametric form.
-/

/-- Reachable-state classification at `p_preempt` by induction on the run. -/
theorem pm_a_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, PmInv s →
    ReachesBy (CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h) s es u →
    PmInv u ∧ (∀ e ∈ es, ∃ s, @PmEvForm s e) ∧
      (∀ st ∈ emitted CEv.emit es, PmAllowedStep st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_pm_class hf hc hs hstep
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

/-- The reachable states and steps of `p_preempt` under a model pinning and rows-holding
    hardware. -/
theorem pm_a_class_of {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_preempt h) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_preempt h) (M.init p_preempt) es u) :
    PmInv u ∧ (∀ e ∈ es, ∃ s, @PmEvForm s e) ∧
      (∀ st ∈ emitted CEv.emit es, PmAllowedStep st) := by
  obtain ⟨hf, hc⟩ := pPreempt_rowsHold_faultfree hE hrows
  have hcode : M.code p_preempt = elaborateText p_preempt := pPreempt_code_of hE
  have hdurable : durableOfText p_preempt = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pPreempt_declAt
    exact hd
  have hinit : M.init p_preempt = codeInit (elaborateText p_preempt)
      (domainsOfText p_preempt) none := by
    show codeInit (M.code p_preempt) (domainsOfText p_preempt)
      (durableOfText p_preempt) = _
    rw [hcode, hdurable]
  have hMstep : M.step p_preempt h =
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h := by
    show CStep (M.code p_preempt) (M.decl p_preempt) h = _
    rw [hcode]
    rfl
  rw [hinit, hMstep] at hr
  exact pm_a_class hf hc pmInv_init hr

/-- The step relation of `p_preempt` under an elaboration pinning is the trusted `CStep`. -/
theorem pm_step_of_class {M : CodeModel} (hE : M.elaborate = elaborateText) (h : Hw) :
    M.step p_preempt h = CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h := by
  show CStep (M.code p_preempt) (M.decl p_preempt) h = _
  rw [pPreempt_code_of hE]
  rfl

/-- The start state of `p_preempt` under an elaboration pinning. -/
theorem pm_init_of_class {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.init p_preempt = codeInit (elaborateText p_preempt)
      (domainsOfText p_preempt) none := by
  have hdurable : durableOfText p_preempt = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pPreempt_declAt
    exact hd
  show codeInit (M.code p_preempt) (domainsOfText p_preempt) (durableOfText p_preempt) = _
  rw [pPreempt_code_of hE, hdurable]

end Gabbro.Core.Goal.M1
