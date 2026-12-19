module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.Decl

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The catalogue rows of the five family programs and what holding them forces on the
  hardware: row `7` everywhere (`cpuFaults = false`), row `3` except at `p_fault`
  (`faults = false`), and at `p_blind` also the blind rows `5` and `15`. No program holds
  a keyed-operation, comparison or blind row beyond those: the code is a send and a jump,
  and only `p_blind` selects the blind contract.
-/

/-- The generic contract is not blind. -/
theorem generic_blind_false :
    ((S.osCatalogue 0).map fun c => c.io.blind).getD false = false := rfl

/-- The blind contract is blind. -/
theorem blind_blind_true :
    ((S.osCatalogue 1).map fun c => c.io.blind).getD false = true := rfl

/-- Row `7` holding forces no cpu faults. -/
theorem rowsHold_cpuFaults_of_mem {M : CodeModel} {p : String} {h : Hw}
    (hrows : M.rowsHold p h) (h7 : 7 ∈ M.rowsOf p) : h.cpuFaults = false :=
  hrows.1 7 h7

/-- Row `3` holding forces no memory faults. -/
theorem rowsHold_faults_of_mem {M : CodeModel} {p : String} {h : Hw}
    (hrows : M.rowsHold p h) (h3 : 3 ∈ M.rowsOf p) : h.faults = false :=
  hrows.1 3 h3

/-- The rows of `p_det`: rows `7` and `3`. -/
theorem pDet_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_det = [7, 3, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_det).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_det).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_det).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_det).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_det).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pDet_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_det).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pDet_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_det)).map fun c => c.io.blind).getD false = true := by
    rw [pDet_text.2.2.1, generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_det).faults = none := pDet_declF1.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pDet_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_fault`: row `7` alone; its fault envelope drops row `3`. -/
theorem pFault_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_fault = [7, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_fault).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_fault).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_fault).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_fault).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_fault).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pFault_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_fault).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pFault_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_fault)).map fun c => c.io.blind).getD false =
      true := by
    rw [pFault_text.2.2.1, generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_fault).faults = some (1, none) := pFault_declF1.2.2.2.2.2.1
  have hnot : ¬ ((M.decl p_fault).faults = none) := by
    intro hh
    rw [hf'] at hh
    cases hh
  simp only [CodeModel.rowsOf, pFault_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_neg hnot, List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_share`: rows `7` and `3`. -/
theorem pShare_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_share = [7, 3, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_share).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_share).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_share).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_share).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_share).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pShare_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_share).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pShare_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_share)).map fun c => c.io.blind).getD false =
      true := by
    rw [pShare_text.2.2.1, generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_share).faults = none := pShare_declF1.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pShare_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_secret`: rows `7` and `3`. -/
theorem pSecret_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_secret = [7, 3, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_secret).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_secret).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_secret).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_secret).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_secret).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pSecret_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_secret).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pSecret_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_secret)).map fun c => c.io.blind).getD false =
      true := by
    rw [pSecret_text.2.2.1, generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_secret).faults = none := pSecret_declF1.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pSecret_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_blind`: the blind rows `5` and `15`, then `7` and `3`. -/
theorem pBlind_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_blind = [5, 15, 7, 3, 18] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_blind).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_blind).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_blind).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_blind).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_blind).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pBlind_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_blind).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pBlind_instr_cases hE hpc <;> cases hcontra
  have hblind : ((S.osCatalogue (osOfText p_blind)).map fun c => c.io.blind).getD false =
      true := by
    rw [pBlind_text.2.2.1]
    exact blind_blind_true
  have hf' : (M.decl p_blind).faults = none := pBlind_declF1.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pBlind_text.2.1, if_neg hmac, if_neg hct, if_pos hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- Holding the rows of `p_det` forces fault-free hardware. -/
theorem pDet_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_det h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_det := by
    rw [pDet_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_det := by
    rw [pDet_rowsOf hE]; exact List.mem_cons_self
  exact ⟨rowsHold_faults_of_mem hr h3, rowsHold_cpuFaults_of_mem hr h7⟩

/-- Holding the rows of `p_share` forces fault-free hardware. -/
theorem pShare_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_share h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_share := by
    rw [pShare_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_share := by
    rw [pShare_rowsOf hE]; exact List.mem_cons_self
  exact ⟨rowsHold_faults_of_mem hr h3, rowsHold_cpuFaults_of_mem hr h7⟩

/-- Holding the rows of `p_secret` forces fault-free hardware. -/
theorem pSecret_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_secret h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_secret := by
    rw [pSecret_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h7 : 7 ∈ M.rowsOf p_secret := by
    rw [pSecret_rowsOf hE]; exact List.mem_cons_self
  exact ⟨rowsHold_faults_of_mem hr h3, rowsHold_cpuFaults_of_mem hr h7⟩

/-- Holding the rows of `p_blind` forces fault-free hardware. -/
theorem pBlind_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_blind h) : h.faults = false ∧ h.cpuFaults = false := by
  have h3 : 3 ∈ M.rowsOf p_blind := by
    rw [pBlind_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h7 : 7 ∈ M.rowsOf p_blind := by
    rw [pBlind_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨rowsHold_faults_of_mem hr h3, rowsHold_cpuFaults_of_mem hr h7⟩

/-- Holding the rows of `p_fault` forces no cpu faults (its row `3` is gone). -/
theorem pFault_rowsHold_cpuFaults {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hr : M.rowsHold p_fault h) : h.cpuFaults = false := by
  have h7 : 7 ∈ M.rowsOf p_fault := by
    rw [pFault_rowsOf hE]; exact List.mem_cons_self
  exact rowsHold_cpuFaults_of_mem hr h7

end Gabbro.Core.Goal.M1.FamB
