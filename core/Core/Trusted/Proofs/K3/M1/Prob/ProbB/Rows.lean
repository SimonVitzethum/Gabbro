module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Code2
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Code3
public import Core.Trusted.Proofs.K3.M1.F1.FamB.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB

/-!
  The catalogue rows of the four probabilistic programs (assignment K3-W8): rows `7` and
  `3` each for `p_ends` and `p_term` (no keyed or comparison row is selected and the generic
  host contract is not blind), and rows `5`, `15`, `7` and `3` for `p_priv` and `p_guess`
  (their repaired texts select the blind host contract `os 1`), so holding them forces
  `cpuFaults = false` and `faults = false`.
-/

/-- The rows of `p_ends`: rows `7` and `3`. -/
theorem pEnds_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_ends = [7, 3, 18, 17, 19, 24, 25, 26, 27] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_ends).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_ends).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_ends).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_ends).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_ends).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pEnds_instr_cases hE hpc <;>
        cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_ends).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pEnds_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_ends)).map fun c => c.io.blind).getD false = true := by
    rw [pEnds_text.2.2.1, generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_ends).faults = none := pEnds_declB.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pEnds_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_term`: rows `7` and `3`. -/
theorem pTerm_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_term = [7, 3, 18, 17, 19, 24, 25, 26, 27] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_term).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_term).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_term).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_term).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_term).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩) := pTerm_instr_cases hE hpc <;> cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_term).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩) := pTerm_instr_cases hE hpc <;> cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_term)).map fun c => c.io.blind).getD false = true := by
    rw [pTerm_text.2.2.1, generic_blind_false]
    exact Bool.false_ne_true
  have hf' : (M.decl p_term).faults = none := pTerm_declB.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pTerm_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_priv`: the blind rows `5` and `15`, then `7` and `3`. -/
theorem pPriv_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_priv = [5, 15, 7, 3, 18, 17, 19, 24, 25, 26, 27] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_priv).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_priv).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_priv).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_priv).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_priv).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩) := pPriv_instr_cases hE hpc <;>
        cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_priv).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩) := pPriv_instr_cases hE hpc <;>
      cases hcontra
  have hblind : ((S.osCatalogue (osOfText p_priv)).map fun c => c.io.blind).getD false =
      true := by
    rw [pPriv_text.2.2.1]
    exact blind_blind_true
  have hf' : (M.decl p_priv).faults = none := pPriv_declB.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pPriv_text.2.1, if_neg hmac, if_neg hct, if_pos hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- The rows of `p_guess`: the blind rows `5` and `15`, then `7` and `3`. -/
theorem pGuess_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_guess = [5, 15, 7, 3, 18, 17, 19, 24, 25, 26, 27] := by
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_guess).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_guess).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_guess).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_guess).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_guess).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
        ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pGuess_instr_cases hE hpc <;>
        cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_guess).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := pGuess_instr_cases hE hpc <;>
      cases hcontra
  have hblind : ((S.osCatalogue (osOfText p_guess)).map fun c => c.io.blind).getD false =
      true := by
    rw [pGuess_text.2.2.1]
    exact blind_blind_true
  have hf' : (M.decl p_guess).faults = none := pGuess_declB.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pGuess_text.2.1, if_neg hmac, if_neg hct, if_pos hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- Holding the rows of `p_ends` forces no faults and no cpu faults. -/
theorem pEnds_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (7 : Nat) ∈ M.rowsOf p_ends := by
    rw [pEnds_rowsOf hE]
    exact List.mem_cons_self
  have h3 : (3 : Nat) ∈ M.rowsOf p_ends := by
    rw [pEnds_rowsOf hE]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨hrows.1 3 h3, hrows.1 7 h7⟩

/-- Holding the rows of `p_term` forces no faults and no cpu faults. -/
theorem pTerm_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_term h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (7 : Nat) ∈ M.rowsOf p_term := by
    rw [pTerm_rowsOf hE]
    exact List.mem_cons_self
  have h3 : (3 : Nat) ∈ M.rowsOf p_term := by
    rw [pTerm_rowsOf hE]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨hrows.1 3 h3, hrows.1 7 h7⟩

/-- Holding the rows of `p_priv` forces no faults and no cpu faults. -/
theorem pPriv_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_priv h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (7 : Nat) ∈ M.rowsOf p_priv := by
    rw [pPriv_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 : (3 : Nat) ∈ M.rowsOf p_priv := by
    rw [pPriv_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  exact ⟨hrows.1 3 h3, hrows.1 7 h7⟩

/-- Holding the rows of `p_guess` forces no faults and no cpu faults. -/
theorem pGuess_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_guess h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (7 : Nat) ∈ M.rowsOf p_guess := by
    rw [pGuess_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 : (3 : Nat) ∈ M.rowsOf p_guess := by
    rw [pGuess_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  exact ⟨hrows.1 3 h3, hrows.1 7 h7⟩

/-- A platform-conformant, fault-free, non-blind hardware choice holds the rows of
    `p_ends`. -/
theorem pEnds_rowsHold_of {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hp : h.PlatformOk) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hb : h.blindHost = false) (h18 : h.imageIntact = true)
    (h17 : h.freshRandom = true) : M.rowsHold p_ends h := by
  rw [CodeModel.rowsHold, pEnds_rowsOf hE]
  refine ⟨?_, hp, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | hi
    · exact hc
    rcases hi with rfl | hi
    · exact hf
    rcases hi with rfl | rfl
    · exact h18
    · exact h17
  · rw [pEnds_text.2.2.1, generic_blind_false]
    exact hb

/-- A platform-conformant, fault-free, non-blind hardware choice holds the rows of
    `p_term`. -/
theorem pTerm_rowsHold_of {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hp : h.PlatformOk) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hb : h.blindHost = false) (h18 : h.imageIntact = true)
    (h17 : h.freshRandom = true) : M.rowsHold p_term h := by
  rw [CodeModel.rowsHold, pTerm_rowsOf hE]
  refine ⟨?_, hp, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | hi
    · exact hc
    rcases hi with rfl | hi
    · exact hf
    rcases hi with rfl | rfl
    · exact h18
    · exact h17
  · rw [pTerm_text.2.2.1, generic_blind_false]
    exact hb

/-- A platform-conformant, fault-free, blind hardware choice holding the blind
    rows `5` and `15` holds the rows of `p_priv`. -/
theorem pPriv_rowsHold_of {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hp : h.PlatformOk) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hb : h.blindHost = true) (h5 : (catalogue 5).holds h) (h15 : (catalogue 15).holds h)
    (h18 : h.imageIntact = true) (h17 : h.freshRandom = true) :
    M.rowsHold p_priv h := by
  rw [CodeModel.rowsHold, pPriv_rowsOf hE]
  refine ⟨?_, hp, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5
    · exact h15
    · exact hc
    · exact hf
    · exact h18
    · exact h17
  · rw [pPriv_text.2.2.1, blind_blind_true]
    exact hb

/-- A platform-conformant, fault-free, blind hardware choice holding the blind
    rows `5` and `15` holds the rows of `p_guess`. -/
theorem pGuess_rowsHold_of {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hp : h.PlatformOk) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hb : h.blindHost = true) (h5 : (catalogue 5).holds h) (h15 : (catalogue 15).holds h)
    (h18 : h.imageIntact = true) (h17 : h.freshRandom = true) :
    M.rowsHold p_guess h := by
  rw [CodeModel.rowsHold, pGuess_rowsOf hE]
  refine ⟨?_, hp, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5
    · exact h15
    · exact hc
    · exact hf
    · exact h18
    · exact h17
  · rw [pGuess_text.2.2.1, blind_blind_true]
    exact hb

end Gabbro.Core.Goal.M1.ProbB
