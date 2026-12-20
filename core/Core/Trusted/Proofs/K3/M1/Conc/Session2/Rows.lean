module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Decl
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The catalogue rows of the output-first session program `p_sessC`: rows `[7, 3]`
  (reliable compute, reliable), as for the ask-once pair; the S rows are
  `[7, 3, 18]` by definition.
-/

"/-- The rows of `p_sessC`: rows `7`, `3`, `18`, `20` and the selected rows. -/
theorem pSessC_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_sessC = [7, 3, 18, 20] ++ m1Rows := by
  show rowsOfText p_sessC = [7, 3, 18, 20] ++ m1Rows
  rw [pSessC_text.2.1]
  rfl

/-- The rows of `p_sessC` on S: row `7` twice and row `3`. -/
theorem pSessC_rowsOfS {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOfS p_sessC = [7, 3, 18, 20] ++ m1Rows := by
  simp only [CodeModel.rowsOfS, pSessC_rowsOf hE]

/-- Holding the rows of `p_sessC` forces fault-free hardware. -/
theorem pSessC_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_sessC h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_sessC := by
    rw [pSessC_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_sessC := by
    rw [pSessC_rowsOf hE]; exact List.mem_cons_self
  exact ⟨Session.sess_rowsHold_faults hr h3, Session.sess_rowsHold_cpuFaults hr h7⟩

/-- One fault-free hardware choice holds the selected rows of `p_sessC` and of
    both ask-once session texts. -/
theorem sessC_rowsHold_exists {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_sessC h ∧ M.rowsHold p_sessA h ∧
      M.rowsHold p_sessB h ∧ h.faults = false ∧
      h.cpuFaults = false ∧ h.crashes = false ∧ h.pageWords = 512 ∧ h.specWindow = 0 ∧
      h.storeBypass = false ∧ h.bufferSampling = false ∧ h.specBarrier = true ∧
      h.specFollowsCode = true ∧ h.dur = (fun _ _ _ => 1) ∧ h.touch = (fun _ _ _ => 0) := by
  obtain ⟨h, hrA, hrB, hf, hcf, hcr, hpage, hspec, hbypass, hbsamp, hbar, hsf, hdur,
    htch⟩ := Session.sess_rowsHold_exists hE
  have key : ∀ {txt : String}, M.rowsOf txt = [7, 3, 18, 20] ++ m1Rows → osOfText txt = 0 →
      M.rowsHold txt h := by
    intro txt hrows hos
    refine ⟨fun i hi => ?_, hrA.2.1, ?_⟩
    · rw [hrows] at hi
      exact hrA.1 i (by rw [Session.pSessA_rowsOf hE]; exact hi)
    · have hblind := hrA.2.2
      rw [Session.pSessA_text.2.2.1] at hblind
      rw [hos]
      exact hblind
  exact ⟨h, key (pSessC_rowsOf hE) pSessC_text.2.2.1, hrA, hrB,
    hf, hcf, hcr, hpage, hspec, hbypass, hbsamp, hbar, hsf, hdur, htch⟩

end Gabbro.Core.Goal.M1.Session2
