module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreePmClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Reachable-state classification at `p_preempt` from a free start: by induction on the
  run, every reachable state keeps `PmInvFree`, every event is classified, and every
  emitted step is allowed.
-/

/-- Reachable-state classification at `p_preempt` from a free start, by induction on
    the run. -/
theorem pm_a_class_free {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, PmInvFree s →
    ReachesBy (CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h) s es u →
    PmInvFree u ∧ (∀ e ∈ es, ∃ s, @PmEvFormFree s e) ∧
      (∀ st ∈ emitted CEv.emit es, PmAllowedStepFree st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_pm_class_free hf hc hs hstep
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

/-- The step relation of `p_preempt` under an elaboration pinning is the trusted `CStep`. -/
theorem pm_step_of_free {M : CodeModel} (hE : M.elaborate = elaborateText) (h : Hw) :
    M.step p_preempt h = CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h := by
  show CStep (M.code p_preempt) (M.decl p_preempt) h = _
  rw [pPreempt_code_of hE]
  rfl

end Gabbro.Core.Goal.M1
