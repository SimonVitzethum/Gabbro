module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.StepsA
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Reachable-state classification for the session body over machine A (assignment
  K3-W5, the `a_class_inout` pattern of W2b): by induction on the run, from
  `cstep_sess_class`.
-/

/-- Reachable-state classification for the session body over machine A. -/
theorem a_class_sess {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SessInv s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    SessInv base u ∧ (∀ e ∈ es, ∃ s, SessEvForm s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepSess st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_sess_class F hf hc hs hstep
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

/-- Reachable-state classification at `p_sessA` under hardware satisfying its rows,
    for a model elaborating by `elaborateText`. -/
theorem a_class_pSessA {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessA h) {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (M.step p_sessA h) (M.init p_sessA) es u) :
    SessInv base u ∧ (∀ e ∈ es, ∃ s, SessEvForm s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepSess st) := by
  have F := sessFacts_p_sessA hE
  obtain ⟨hf, hc⟩ := pSessA_rowsHold_faultfree hE hr
  exact a_class_sess F hf hc (sessInv_init F) hreach

/-- Reachable-state classification at `p_sessB` under hardware satisfying its rows,
    for a model elaborating by `elaborateText`. -/
theorem a_class_pSessB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessB h) {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (M.step p_sessB h) (M.init p_sessB) es u) :
    SessInv base u ∧ (∀ e ∈ es, ∃ s, SessEvForm s e) ∧
    (∀ st ∈ emitted CEv.emit es, AllowedStepSess st) := by
  have F := sessFacts_p_sessB hE
  obtain ⟨hf, hc⟩ := pSessB_rowsHold_faultfree hE hr
  exact a_class_sess F hf hc (sessInv_init F) hreach

end Gabbro.Core.Goal.M1.Session
