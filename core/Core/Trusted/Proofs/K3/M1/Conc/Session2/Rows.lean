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

/-- The rows of `p_sessC`: rows `7` and `3`. -/
theorem pSessC_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_sessC = [7, 3, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_sessC).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_sessC).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_sessC).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_sessC).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_sessC).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩) := pSessC_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_sessC).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩) := pSessC_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_sessC)).map fun c => c.io.blind).getD false =
      true := by
    rw [pSessC_text.2.2.1, Session.sess_generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_sessC).faults = none := pSessC_declSess.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pSessC_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_sessC` on S: row `7` twice and row `3`. -/
theorem pSessC_rowsOfS {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOfS p_sessC = [7, 3, 18] := by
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
  obtain ⟨h, hplat, hf, hcf, hcr, hbh, hpage, hspec, hbypass, hbsamp, hbar, hsf, hdur,
    htch, -, -, hholds⟩ := Gabbro.Core.Goal.M1.RefNamed.refHwExists
  have key : ∀ {txt : String}, M.rowsOf txt = [7, 3, 18] → osOfText txt = 0 →
      M.rowsHold txt h := by
    intro txt hrows hos
    refine ⟨fun i hi => ?_, hplat, ?_⟩
    · rw [hrows] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 (List.mem_cons_self)
      · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · rw [hbh, hos]
      exact Session.sess_generic_blind_false.symm
  exact ⟨h, key (pSessC_rowsOf hE) pSessC_text.2.2.1,
    key (Session.pSessA_rowsOf hE) pSessA_text.2.2.1,
    key (Session.pSessB_rowsOf hE) pSessB_text.2.2.1,
    hf, hcf, hcr, hpage, hspec, hbypass, hbsamp, hbar, hsf, hdur, htch⟩

end Gabbro.Core.Goal.M1.Session2
