module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Decl
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The catalogue rows of the session pair and a hardware choice holding them
  (assignment K3-W5): rows `[7, 3]` (reliable compute, reliable), as at `p0`; the hardware
  is the fault-free choice of `RefNamed.Common.refHwExists`, whose rows `3, 5, 7, 10, 12, 15`
  all hold. The S rows are `[7, 3, 18]` by definition.
-/

/-- The generic contract is not blind. -/
theorem sess_generic_blind_false :
    ((S.osCatalogue 0).map fun c => c.io.blind).getD false = false := rfl

/-- Row `7` holding forces no cpu faults. -/
theorem sess_rowsHold_cpuFaults {M : CodeModel} {p : String} {h : Hw}
    (hrows : M.rowsHold p h) (h7 : 7 ∈ M.rowsOf p) : h.cpuFaults = false :=
  hrows.1 7 h7

/-- Row `3` holding forces no memory faults. -/
theorem sess_rowsHold_faults {M : CodeModel} {p : String} {h : Hw}
    (hrows : M.rowsHold p h) (h3 : 3 ∈ M.rowsOf p) : h.faults = false :=
  hrows.1 3 h3

/-- The rows of `p_sessA`: rows `7` and `3`. -/
theorem pSessA_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_sessA = [7, 3, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_sessA).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_sessA).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_sessA).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_sessA).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_sessA).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩) := pSessA_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_sessA).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩) := pSessA_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_sessA)).map fun c => c.io.blind).getD false =
      true := by
    rw [pSessA_text.2.2.1, sess_generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_sessA).faults = none := pSessA_declSess.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pSessA_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_sessB`: rows `7` and `3`. -/
theorem pSessB_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_sessB = [7, 3, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_sessB).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_sessB).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_sessB).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_sessB).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_sessB).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩) := pSessB_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_sessB).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩) := pSessB_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_sessB)).map fun c => c.io.blind).getD false =
      true := by
    rw [pSessB_text.2.2.1, sess_generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_sessB).faults = none := pSessB_declSess.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pSessB_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_sessA` on S: row `7` twice and row `3`. -/
theorem pSessA_rowsOfS {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOfS p_sessA = [7, 3, 18] := by
  simp only [CodeModel.rowsOfS, pSessA_rowsOf hE]

/-- The rows of `p_sessB` on S: row `7` twice and row `3`. -/
theorem pSessB_rowsOfS {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOfS p_sessB = [7, 3, 18] := by
  simp only [CodeModel.rowsOfS, pSessB_rowsOf hE]

/-- Holding the rows of `p_sessA` forces fault-free hardware. -/
theorem pSessA_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_sessA h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_sessA := by
    rw [pSessA_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_sessA := by
    rw [pSessA_rowsOf hE]; exact List.mem_cons_self
  exact ⟨sess_rowsHold_faults hr h3, sess_rowsHold_cpuFaults hr h7⟩

/-- Holding the rows of `p_sessB` forces fault-free hardware. -/
theorem pSessB_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_sessB h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_sessB := by
    rw [pSessB_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_sessB := by
    rw [pSessB_rowsOf hE]; exact List.mem_cons_self
  exact ⟨sess_rowsHold_faults hr h3, sess_rowsHold_cpuFaults hr h7⟩

/-- One fault-free hardware choice holds the selected rows of both session texts. -/
theorem sess_rowsHold_exists {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_sessA h ∧ M.rowsHold p_sessB h ∧ h.faults = false ∧
      h.cpuFaults = false ∧ h.crashes = false ∧ h.pageWords = 512 ∧ h.specWindow = 0 ∧
      h.storeBypass = false ∧ h.bufferSampling = false ∧ h.specBarrier = true ∧
      h.specFollowsCode = true ∧ h.dur = (fun _ _ _ => 1) ∧ h.touch = (fun _ _ _ => 0) := by
  obtain ⟨h, hplat, hf, hcf, hcr, hbh, hpage, hspec, hbypass, hbsamp, hbar, hsf, hdur,
    htch, -, -, hholds⟩ := Gabbro.Core.Goal.M1.RefNamed.refHwExists
  have hA : M.rowsHold p_sessA h := by
    refine ⟨fun i hi => ?_, hplat, ?_⟩
    · rw [pSessA_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 (List.mem_cons_self)
      · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · rw [hbh, pSessA_text.2.2.1]
      exact sess_generic_blind_false.symm
  have hB : M.rowsHold p_sessB h := by
    refine ⟨fun i hi => ?_, hplat, ?_⟩
    · rw [pSessB_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 (List.mem_cons_self)
      · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · rw [hbh, pSessB_text.2.2.1]
      exact sess_generic_blind_false.symm
  exact ⟨h, hA, hB, hf, hcf, hcr, hpage, hspec, hbypass, hbsamp, hbar, hsf, hdur, htch⟩

end Gabbro.Core.Goal.M1.Session
