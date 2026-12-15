module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.ClassRunA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Reachable-state classification at `p_spawnjoin` (assignment K3-W6): by induction on the run,
  every reachable state keeps `SjInv`, every event is classified, and every emitted step is
  allowed; plus the model-parametric form.
-/

/-- Reachable-state classification at `p_spawnjoin` by induction on the run. -/
theorem sj_a_class {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SjInv s →
    ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h) s es u →
    SjInv u ∧ (∀ e ∈ es, ∃ s, @SjEvForm s e) ∧
      (∀ st ∈ emitted CEv.emit es, SjAllowedStep st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_sj_class hf hc hs hstep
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

/-- The reachable states and steps of `p_spawnjoin` under a model pinning and rows-holding
    hardware. -/
theorem sj_a_class_of {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_spawnjoin h) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_spawnjoin h) (M.init p_spawnjoin) es u) :
    SjInv u ∧ (∀ e ∈ es, ∃ s, @SjEvForm s e) ∧
      (∀ st ∈ emitted CEv.emit es, SjAllowedStep st) := by
  obtain ⟨hf, hc⟩ := pSpawnJoin_rowsHold_faultfree hE hrows
  have hcode : M.code p_spawnjoin = elaborateText p_spawnjoin := pSpawnJoin_code_of hE
  have hdurable : durableOfText p_spawnjoin = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pSpawnJoin_declAt
    exact hd
  have hinit : M.init p_spawnjoin = codeInit (elaborateText p_spawnjoin)
      (domainsOfText p_spawnjoin) none := by
    show codeInit (M.code p_spawnjoin) (domainsOfText p_spawnjoin)
      (durableOfText p_spawnjoin) = _
    rw [hcode, hdurable]
  have hMstep : M.step p_spawnjoin h =
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h := by
    show CStep (M.code p_spawnjoin) (M.decl p_spawnjoin) h = _
    rw [hcode]
    rfl
  rw [hinit, hMstep] at hr
  exact sj_a_class hf hc sjInv_init hr

/-- The step relation of `p_spawnjoin` under an elaboration pinning is the trusted `CStep`. -/
theorem sj_step_of {M : CodeModel} (hE : M.elaborate = elaborateText) (h : Hw) :
    M.step p_spawnjoin h = CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h := by
  show CStep (M.code p_spawnjoin) (M.decl p_spawnjoin) h = _
  rw [pSpawnJoin_code_of hE]
  rfl

/-- The start state of `p_spawnjoin` under an elaboration pinning. -/
theorem sj_init_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.init p_spawnjoin = codeInit (elaborateText p_spawnjoin)
      (domainsOfText p_spawnjoin) none := by
  have hdurable : durableOfText p_spawnjoin = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pSpawnJoin_declAt
    exact hd
  show codeInit (M.code p_spawnjoin) (domainsOfText p_spawnjoin) (durableOfText p_spawnjoin) = _
  rw [pSpawnJoin_code_of hE, hdurable]

end Gabbro.Core.Goal.M1
